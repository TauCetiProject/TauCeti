/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.AdjointAction.GradingAut
public import TauCeti.Algebra.Lie.Derivation.Gauge.Basic
public import TauCeti.Algebra.Lie.Filtration.Eigenvalue
public import TauCeti.RingTheory.Derivation.LogDeriv
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.RestrictScalars
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Rescaled pullback of connections along a change of coordinate

Let `𝔤` be a Lie algebra over `K` and let `ρ ∈ 𝔤` be an element for which `𝔤` is the direct sum of
the eigenspaces `𝔤_j` of `ad ρ` at the integers `j`. Let `(B, δ)` and `(B', δ')` be commutative
`K`-algebras with derivations, and let `σ : B → B'` be an algebra homomorphism that satisfies the
chain rule `δ' (σ b) = v σ(δ b)` for a unit `v` of `B'`. The basic example is the substitution
`b ↦ b(φ)` of a change of coordinate `φ`, with `v = φ'`.

A connection `δ + a` with `a ∈ B ⊗ 𝔤` pulls back along `σ` to the connection `δ' + v σ(a)`. If `ρ`
is the differential of a cocharacter `λ`, this may be followed by the gauge transformation of
`λ(v)`, whose adjoint action multiplies `𝔤_j` by `v ^ j` and whose right logarithmic derivative is
`(δ' v / v) ρ`. The result is the connection `δ' + a^σ` with

`a^σ = v v^ρ(σ(a)) - (δ' v / v) ρ`,

where `v^ρ` is the grading automorphism `TauCeti.gradingAut` of `B' ⊗ 𝔤`. This file defines `a^σ`
by this formula, `TauCeti.connectionPullback`, without reference to a group. If `f ∈ 𝔤` satisfies
`[ρ, f] = -f`, then the factors `v` and `v ^ (-1)` cancel, so the connections of the form
`δ + f + ⋯` that describe opers are carried to connections of the same form. This is why the
pullback of an oper is rescaled in this way.

The rescaled pullbacks compose like the changes of coordinate
(`TauCeti.connectionPullback_connectionPullback`), and they are compatible with gauge
transformations: `(exp x · a)^σ = exp (v^ρ σ(x)) · a^σ` (`TauCeti.connectionPullback_expGauge`).

## Main definitions

* `TauCeti.gradedPullback hρ σ v`: the homomorphism `z ↦ v^ρ(σ(z))` of Lie algebras from `B ⊗ 𝔤` to
  `B' ⊗ 𝔤`.
* `TauCeti.connectionPullback hρ σ v δ'`: the map `a ↦ a^σ`.

## Main results

* `TauCeti.gradedPullback_gradedPullback` and `TauCeti.connectionPullback_connectionPullback`:
  the composition laws.
* `TauCeti.map_gradedPullback` and `TauCeti.map_connectionPullback`: naturality in the
  coefficients.
* `TauCeti.ofDerivation_gradedPullback`: the chain rule for `TauCeti.gradedPullback`.
* `TauCeti.connectionPullback_expGauge`: compatibility with exponential gauge transformations.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3, equation (4.2-3).
-/

public section

open LieAlgebra
open scoped TensorProduct

namespace TauCeti

variable {K 𝔤 B B' B'' : Type*} [CommRing K] [LieRing 𝔤] [LieAlgebra K 𝔤] [CommRing B]
  [Algebra K B] [CommRing B'] [Algebra K B'] [Module.Flat K B'] [CommRing B''] [Algebra K B'']
  [Module.Flat K B''] {ρ : 𝔤}
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ρ).eigenspace (j : K))

/-! ### The linear part -/

/-- **The graded pullback.** For a homomorphism `σ : B → B'` of `K`-algebras and a unit `v` of `B'`,
this is the homomorphism of Lie algebras `B ⊗ 𝔤 → B' ⊗ 𝔤` that sends `b ⊗ x` to `v ^ j σ(b) ⊗ x`
for `x` in the `j`-eigenspace of `ad ρ` (`TauCeti.gradedPullback_tmul_of_mem`). -/
noncomputable def gradedPullback (σ : B →ₐ[K] B') (v : B'ˣ) : B ⊗[K] 𝔤 →ₗ⁅K⁆ B' ⊗[K] 𝔤 :=
  ((gradingAut (isInternal_eigenspace_ad_one_tmul B' hρ) v).toLieHom.restrictScalars K).comp
    (ExtendScalars.map σ LieHom.id)

theorem gradedPullback_apply (σ : B →ₐ[K] B') (v : B'ˣ) (z : B ⊗[K] 𝔤) :
    gradedPullback hρ σ v z = gradingAut (isInternal_eigenspace_ad_one_tmul B' hρ) v
      (ExtendScalars.map σ LieHom.id z) := by
  rw [gradedPullback, LieHom.comp_apply, LieHom.restrictScalars_apply, LieEquiv.coe_toLieHom]

/-- On `B ⊗ 𝔤_j` the graded pullback is `b ⊗ x ↦ v ^ j σ(b) ⊗ x`. -/
theorem gradedPullback_tmul_of_mem (σ : B →ₐ[K] B') (v : B'ˣ) {j : ℤ} {x : 𝔤}
    (hx : x ∈ (ad K 𝔤 ρ).eigenspace (j : K)) (b : B) :
    gradedPullback hρ σ v (b ⊗ₜ x) = (((v ^ j : B'ˣ) : B') * σ b) ⊗ₜ x := by
  rw [gradedPullback_apply, ExtendScalars.map_apply_tmul, LieHom.id_apply,
    gradingAut_tmul_of_mem hρ v hx]

/-- The graded pullback is semilinear over `σ`. -/
@[simp]
theorem gradedPullback_smul (σ : B →ₐ[K] B') (v : B'ˣ) (b : B) (z : B ⊗[K] 𝔤) :
    gradedPullback hρ σ v (b • z) = σ b • gradedPullback hρ σ v z := by
  rw [gradedPullback_apply, ExtendScalars.map_smulₛₗ, map_smul, ← gradedPullback_apply]

/-- The graded pullback fixes `ρ`. -/
@[simp]
theorem gradedPullback_one_tmul_self (σ : B →ₐ[K] B') (v : B'ˣ) :
    gradedPullback hρ σ v (1 ⊗ₜ ρ) = 1 ⊗ₜ ρ := by
  simp [gradedPullback_apply]

/-- For `v = 1` the graded pullback is the extension of `σ`. -/
@[simp]
theorem gradedPullback_one_right (σ : B →ₐ[K] B') :
    gradedPullback hρ σ 1 = ExtendScalars.map σ LieHom.id :=
  LieHom.ext fun z ↦ by rw [gradedPullback_apply, gradingAut_one_apply]

/-- **The composition law of the graded pullbacks**: pulling back along `(σ, v)` and then along
`(τ, w)` is pulling back along `(τ ∘ σ, τ(v) w)`. -/
theorem gradedPullback_gradedPullback (σ : B →ₐ[K] B') (v : B'ˣ) (τ : B' →ₐ[K] B'') (w : B''ˣ)
    (z : B ⊗[K] 𝔤) : gradedPullback hρ τ w (gradedPullback hρ σ v z) =
      gradedPullback hρ (τ.comp σ) (Units.map (τ : B' →* B'') v * w) z := by
  induction z using TensorProduct.inductionOn_iSup hρ.submodule_iSup_eq_top with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul j b x hx =>
    simp only [gradedPullback_tmul_of_mem hρ _ _ hx, mul_zpow, ← map_zpow, map_mul, Units.val_mul,
      Units.coe_map, MonoidHom.coe_ofClass, AlgHom.comp_apply]
    congr 1
    ring

/-- **Naturality of the graded pullback in the coefficients.** -/
theorem map_gradedPullback {C C' : Type*} [CommRing C] [Algebra K C] [CommRing C'] [Algebra K C']
    [Module.Flat K C'] {σ : B →ₐ[K] B'} {τ : C →ₐ[K] C'} {g : B →ₐ[K] C} {g' : B' →ₐ[K] C'}
    (hg : g'.comp σ = τ.comp g) (v : B'ˣ) (z : B ⊗[K] 𝔤) :
    ExtendScalars.map g' LieHom.id (gradedPullback hρ σ v z) =
      gradedPullback hρ τ (Units.map (g' : B' →* C') v) (ExtendScalars.map g LieHom.id z) := by
  rw [gradedPullback_apply, gradedPullback_apply, ExtendScalars.map_gradingAut hρ]
  congr 1
  induction z with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul b x => simpa using congr($hg b ⊗ₜ x)

/-- The graded pullback preserves the extensions of scalars of a submodule that is stable under
`ad ρ`, if the base ring contains `ℚ`. -/
theorem gradedPullback_mem_baseChange [Algebra ℚ K] (σ : B →ₐ[K] B') (v : B'ˣ)
    {p : Submodule K 𝔤} (hp : ∀ x ∈ p, ⁅ρ, x⁆ ∈ p) {z : B ⊗[K] 𝔤} (hz : z ∈ p.baseChange B) :
    gradedPullback hρ σ v z ∈ p.baseChange B' := by
  have hgraded : p = ⨆ j : ℤ, p ⊓ (ad K 𝔤 ρ).eigenspace (j : K) := by
    -- The eigenvalues are rational, so this may be checked over the field `ℚ`.
    let := Module.compHom 𝔤 (algebraMap ℚ K)
    have : IsScalarTower ℚ K 𝔤 := .of_algebraMap_smul fun _ _ ↦ rfl
    have heig (j : ℤ) : Module.End.eigenspace ((ad K 𝔤 ρ).restrictScalars ℚ) (j : ℚ) =
        ((ad K 𝔤 ρ).eigenspace (j : K)).restrictScalars ℚ := by
      ext x
      simp [Int.cast_smul_eq_zsmul]
    apply Submodule.restrictScalars_injective ℚ K 𝔤
    simpa [heig, ← Submodule.restrictScalars_iSup, ← Submodule.restrictScalars_inf,
      hρ.submodule_iSup_eq_top] using (p.restrictScalars ℚ).inf_iSup_iInf_eigenspace
        (f := fun _ : Unit ↦ (ad K 𝔤 ρ).restrictScalars ℚ) (fun _ ↦ hp) fun (j : ℤ) _ ↦ (j : ℚ)
  rw [Submodule.baseChange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | zero => simp only [map_zero, zero_mem]
  | add y z _ _ hy hz => simpa only [map_add] using add_mem hy hz
  | smul b z _ hz => simpa only [gradedPullback_smul] using Submodule.smul_mem _ _ hz
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    rw [SetLike.mem_coe, hgraded] at hx
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [TensorProduct.mk_apply, TensorProduct.tmul_add, map_add] using add_mem hx hy
    | mem j x hx =>
      rw [TensorProduct.mk_apply, gradedPullback_tmul_of_mem hρ σ v hx.2]
      exact Submodule.tmul_mem_baseChange_of_mem _ hx.1

/-- For `ρ = h / 2`, the graded pullback preserves the filtration by the eigenvalues of `ad h`. -/
theorem gradedPullback_mem_baseChange_layer {K 𝔤 B B' : Type*} [Field K] [LieRing 𝔤]
    [LieAlgebra K 𝔤] [CommRing B] [Algebra K B] [CommRing B'] [Algebra K B'] {h : 𝔤}
    (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
    (σ : B →ₐ[K] B') (v : B'ˣ)
    {i : ℤ} {z : B ⊗[K] 𝔤}
    (hz : z ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    gradedPullback hρ σ v z ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B' := by
  obtain _ | _ := subsingleton_or_nontrivial 𝔤
  · rw [Subsingleton.elim z 0, map_zero]
    exact zero_mem _
  have := charZero_of_isInternal_eigenspace hρ
  refine gradedPullback_mem_baseChange hρ σ v (fun x hx ↦ ?_) hz
  have hh : h ∈ (LieFiltration.ofEigenspaceAd K h).layer 0 :=
    LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer h le_rfl (by simp)
  rw [smul_lie]
  simpa using Submodule.smul_mem _ (2 : K)⁻¹ ((LieFiltration.ofEigenspaceAd K h).lie_mem hh hx)

/-- The graded pullback carries `ad`-nilpotent elements to `ad`-nilpotent elements. -/
theorem isNilpotent_ad_gradedPullback (σ : B →ₐ[K] B') (v : B'ˣ) {x : B ⊗[K] 𝔤}
    (hx : IsNilpotent (ad K (B ⊗[K] 𝔤) x)) :
    IsNilpotent (ad K (B' ⊗[K] 𝔤) (gradedPullback hρ σ v x)) := by
  obtain ⟨N, hN⟩ := hx
  refine ⟨N, LinearMap.ext fun z ↦ ?_⟩
  -- `z` is a `B'`-linear combination of elements `1 ⊗ y`, multiples of values of the pullback.
  induction z using TensorProduct.inductionOn_iSup hρ.submodule_iSup_eq_top with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul j b y hy =>
    have hb : b ⊗ₜ[K] y = (b * ((v ^ (-j) : B'ˣ) : B')) • gradedPullback hρ σ v (1 ⊗ₜ y) := by
      rw [gradedPullback_tmul_of_mem hρ σ v hy, TensorProduct.smul_tmul']
      congr 1
      simp [mul_assoc]
    -- The powers of `ad` are linear over `B'`.
    rw [hb, ad_pow_apply_eq_ad_pow_apply K B', map_smul, ad_pow_apply_eq_ad_pow_apply B' K,
      ← LieHom.map_ad_pow, hN, LinearMap.zero_apply, map_zero, smul_zero, LinearMap.zero_apply]

/-- **The chain rule for the graded pullback.** If `δ' (σ b) = v σ(δ b)`, then
`δ' (T z) = v T(δ z) + (δ' v / v) ⁅ρ, T z⁆` for the graded pullback `T` along `(σ, v)`. -/
theorem ofDerivation_gradedPullback {δ : Derivation K B B} {δ' : Derivation K B' B'}
    {σ : B →ₐ[K] B'} {v : B'ˣ} (hσ : ∀ b, δ' (σ b) = v * σ (δ b)) (z : B ⊗[K] 𝔤) :
    Lie.Derivation.ofDerivation 𝔤 δ' (gradedPullback hρ σ v z) =
      (v : B') • gradedPullback hρ σ v (Lie.Derivation.ofDerivation 𝔤 δ z) +
        δ'.logDeriv (.ofMul v) • ⁅(1 : B') ⊗ₜ[K] ρ, gradedPullback hρ σ v z⁆ := by
  induction z using TensorProduct.inductionOn_iSup hρ.submodule_iSup_eq_top with
  | zero => simp only [map_zero, lie_zero, smul_zero, add_zero]
  | add y z hy hz => simp only [map_add, lie_add, smul_add, hy, hz]; abel
  | tmul j b x hx =>
    have hv : δ' ((v ^ j : B'ˣ) : B') = j * δ'.logDeriv (.ofMul v) * ((v ^ j : B'ˣ) : B') := by
      rw [← δ'.val_smul_logDeriv (v ^ j), ofMul_zpow, map_zsmul, smul_eq_mul, zsmul_eq_mul,
        mul_comm]
    have hlie : ⁅ρ, x⁆ = (j : K) • x := by simpa using hx
    simp only [Lie.Derivation.ofDerivation_apply, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
      gradedPullback_tmul_of_mem hρ _ _ hx, ExtendScalars.bracket_tmul, hlie,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul, Derivation.leibniz, hv, hσ, smul_eq_mul,
      ← TensorProduct.smul_tmul, Algebra.smul_def, map_intCast]
    congr 1
    ring

/-! ### The pullback of connections -/

/-- **The rescaled pullback of a connection.** Let `σ : B → B'` satisfy the chain rule
`δ' (σ b) = v σ(δ b)`. The connection `δ + a` is carried to `δ' + a^σ`, where
`a^σ = v v^ρ(σ(a)) - (δ' v / v) ρ`: the pullback `δ' + v σ(a)` of `δ + a` along `σ`, followed by the
gauge transformation of the value at `v` of the cocharacter with differential `ρ`. -/
noncomputable def connectionPullback (σ : B →ₐ[K] B') (v : B'ˣ) (δ' : Derivation K B' B')
    (a : B ⊗[K] 𝔤) : B' ⊗[K] 𝔤 :=
  (v : B') • gradedPullback hρ σ v a - δ'.logDeriv (.ofMul v) • 1 ⊗ₜ ρ

theorem connectionPullback_def (σ : B →ₐ[K] B') (v : B'ˣ) (δ' : Derivation K B' B')
    (a : B ⊗[K] 𝔤) : connectionPullback hρ σ v δ' a =
      (v : B') • gradedPullback hρ σ v a - δ'.logDeriv (.ofMul v) • 1 ⊗ₜ ρ :=
  (rfl)

/-- For `v = 1`, the case of a homomorphism of differential algebras, the rescaled pullback is the
extension of `σ`. -/
@[simp]
theorem connectionPullback_one_right (σ : B →ₐ[K] B') (δ' : Derivation K B' B') (a : B ⊗[K] 𝔤) :
    connectionPullback hρ σ 1 δ' a = ExtendScalars.map σ LieHom.id a := by
  simp [connectionPullback_def]

/-- **Naturality of the rescaled pullback of connections in the coefficients.** Let `g : B → C` and
`g' : B' → C'` be homomorphisms with `g' ∘ σ = τ ∘ g`, and let `g'` commute with the derivations.
Then `g'` carries the pullback along `(σ, v)` to the pullback along `(τ, g'(v))`. -/
theorem map_connectionPullback {C C' : Type*} [CommRing C] [Algebra K C] [CommRing C']
    [Algebra K C'] [Module.Flat K C'] {σ : B →ₐ[K] B'} {τ : C →ₐ[K] C'} {g : B →ₐ[K] C}
    {g' : B' →ₐ[K] C'} (hg : g'.comp σ = τ.comp g) (v : B'ˣ) {δ' : Derivation K B' B'}
    {ε : Derivation K C' C'} (hg' : ∀ b, ε (g' b) = g' (δ' b)) (a : B ⊗[K] 𝔤) :
    ExtendScalars.map g' LieHom.id (connectionPullback hρ σ v δ' a) =
      connectionPullback hρ τ (Units.map (g' : B' →* C') v) ε
        (ExtendScalars.map g LieHom.id a) := by
  have hv : ε.logDeriv (.ofMul (Units.map (g' : B' →* C') v)) = g' (δ'.logDeriv (.ofMul v)) := by
    simpa using δ'.logDeriv_map ε (σ := (g' : B' →+* C'))
      (T := (g' : B' →+* C').toSemilinearMap) (u := v) (by simpa using hg' v)
  simp only [connectionPullback_def, map_sub, ExtendScalars.map_smulₛₗ, map_gradedPullback hρ hg,
    ExtendScalars.map_apply_tmul, map_one, LieHom.id_apply, hv, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- **The composition law of the rescaled pullbacks of connections**: if `τ : B' → B''` satisfies
the chain rule for the unit `w`, then pulling back along `(σ, v)` and then along `(τ, w)` is pulling
back along `(τ ∘ σ, τ(v) w)`. -/
theorem connectionPullback_connectionPullback {δ' : Derivation K B' B'}
    {δ'' : Derivation K B'' B''} (σ : B →ₐ[K] B') (v : B'ˣ) {τ : B' →ₐ[K] B''} {w : B''ˣ}
    (hτ : ∀ b, δ'' (τ b) = w * τ (δ' b)) (a : B ⊗[K] 𝔤) :
    connectionPullback hρ τ w δ'' (connectionPullback hρ σ v δ' a) =
      connectionPullback hρ (τ.comp σ) (Units.map (τ : B' →* B'') v * w) δ'' a := by
  have hv : δ''.logDeriv (.ofMul (Units.map (τ : B' →* B'') v)) =
      w * τ (δ'.logDeriv (.ofMul v)) := by
    simpa using δ'.logDeriv_map δ'' (σ := (τ : B' →+* B''))
      (T := (w : B'') • (τ : B' →+* B'').toSemilinearMap) (u := v) (by simpa using hτ v)
  simp only [connectionPullback_def, map_sub, gradedPullback_smul, gradedPullback_gradedPullback,
    gradedPullback_one_tmul_self, ofMul_mul, map_add, hv, Units.val_mul, Units.coe_map,
    MonoidHom.coe_ofClass]
  module

/-- **The rescaled pullback is compatible with gauge transformations.** The pullback of the gauge
transform of `δ + a` by `exp x` is the gauge transform of the pullback of `δ + a` by the exponential
of the graded pullback of `x`. -/
theorem connectionPullback_expGauge [Algebra ℚ K] {δ : Derivation K B B} {δ' : Derivation K B' B'}
    {σ : B →ₐ[K] B'} {v : B'ˣ} (hσ : ∀ b, δ' (σ b) = v * σ (δ b)) {x : B ⊗[K] 𝔤}
    (hx : IsNilpotent (ad K (B ⊗[K] 𝔤) x)) (a : B ⊗[K] 𝔤) :
    connectionPullback hρ σ v δ' ((Lie.Derivation.ofDerivation 𝔤 δ).expGauge x a) =
      (Lie.Derivation.ofDerivation 𝔤 δ').expGauge (gradedPullback hρ σ v x)
        (connectionPullback hρ σ v δ' a) := by
  simpa [connectionPullback_def, sub_eq_add_neg] using LinearMap.map_expGauge_add
    ((v : B') • (gradedPullback hρ σ v : B ⊗[K] 𝔤 →ₗ[K] B' ⊗[K] 𝔤))
    (z := -(δ'.logDeriv (.ofMul v) • (1 : B') ⊗ₜ[K] ρ)) (by simp)
    (by rw [ofDerivation_gradedPullback hρ hσ, lie_neg, lie_smul, ← lie_skew, smul_neg,
          LinearMap.smul_apply, LieHom.coe_toLinearMap])
    hx (isNilpotent_ad_gradedPullback hρ σ v hx) a

end TauCeti
