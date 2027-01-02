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
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Lie.RestrictScalars
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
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
* `TauCeti.gradedLieDeriv ρ δ a`: the first-order part of `z ↦ v v^ρ(σ(z))` along the derivation
  `a δ`.

## Main results

* `TauCeti.gradedPullback_gradedPullback` and `TauCeti.connectionPullback_connectionPullback`:
  the composition laws.
* `TauCeti.map_gradedPullback` and `TauCeti.map_connectionPullback`: naturality in the
  coefficients.
* `TauCeti.ofDerivation_gradedPullback`: the chain rule for `TauCeti.gradedPullback`.
* `TauCeti.connectionPullback_expGauge`: compatibility with exponential gauge transformations.
* `TauCeti.ofDerivation_gradedPullback_add_connectionPullback_lie`: compatibility with covariant
  derivatives.
* `LinearMap.BilinForm.lieInvariant.baseChange_gradedPullback`: the graded pullback preserves
  invariant bilinear forms.
* `TauCeti.smul_gradedPullback_eq_add_smul_gradedLieDeriv`: the first-order part of the linear part
  of the pullback, and `TauCeti.gradedLieDeriv_commutator`, that these maps represent the
  derivations `a δ`.
* `TauCeti.smul_gradedPullback_gradedLieDeriv`: the linear part of the pullback intertwines the
  graded Lie derivatives along a vector field and its pullback.
* `TauCeti.gradedLieDeriv_one_tmul_add_of_mem`: constants of degree `-1` do not contribute to the
  graded Lie derivative.
* `TauCeti.gradedLieDeriv_mem_baseChange`: graded Lie derivatives preserve the extensions of scalars
  of submodules that are stable under `ad ρ`.
* `LinearMap.BilinForm.lieInvariant.baseChange_one_tmul_gradedLieDeriv`: the pairing of a
  homogeneous element with a graded Lie derivative, for an invariant form.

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
  ((gradingAut (isInternal_eigenspace_ad_one_tmul_intCast B' hρ) v).toLieHom.restrictScalars K).comp
    (ExtendScalars.map σ LieHom.id)

theorem gradedPullback_apply (σ : B →ₐ[K] B') (v : B'ˣ) (z : B ⊗[K] 𝔤) :
    gradedPullback hρ σ v z = gradingAut (isInternal_eigenspace_ad_one_tmul_intCast B' hρ) v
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

/-- On `B ⊗ 𝔤_j` the graded pullback is `v ^ j` times the extension of `σ`. -/
theorem gradedPullback_of_mem_baseChange_eigenspace (σ : B →ₐ[K] B') (v : B'ˣ) {j : ℤ}
    {z : B ⊗[K] 𝔤} (hz : z ∈ ((ad K 𝔤 ρ).eigenspace (j : K)).baseChange B) :
    gradedPullback hρ σ v z = ((v ^ j : B'ˣ) : B') • ExtendScalars.map σ LieHom.id z := by
  rw [Submodule.baseChange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    simpa [TensorProduct.smul_tmul'] using gradedPullback_tmul_of_mem hρ σ v hx 1
  | zero => simp only [map_zero, smul_zero]
  | add y z _ _ hy hz => simp only [map_add, hy, hz, smul_add]
  | smul b z _ hz => rw [gradedPullback_smul, hz, ExtendScalars.map_smulₛₗ, smul_comm]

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
  rw [gradedPullback_apply, gradedPullback_apply, gradedPullback_apply,
    ExtendScalars.map_gradingAut hρ, ← gradingAut_mul_apply, mul_comm, ExtendScalars.map_map,
    LieHom.comp_id]

/-- **Naturality of the graded pullback in the coefficients.** -/
theorem map_gradedPullback {C C' : Type*} [CommRing C] [Algebra K C] [CommRing C'] [Algebra K C']
    [Module.Flat K C'] {σ : B →ₐ[K] B'} {τ : C →ₐ[K] C'} {g : B →ₐ[K] C} {g' : B' →ₐ[K] C'}
    (hg : g'.comp σ = τ.comp g) (v : B'ˣ) (z : B ⊗[K] 𝔤) :
    ExtendScalars.map g' LieHom.id (gradedPullback hρ σ v z) =
      gradedPullback hρ τ (Units.map (g' : B' →* C') v) (ExtendScalars.map g LieHom.id z) := by
  rw [gradedPullback_apply, gradedPullback_apply, ExtendScalars.map_gradingAut hρ,
    ExtendScalars.map_map, ExtendScalars.map_map, hg]

/-- The graded pullback preserves the extensions of scalars of a submodule that is stable under
`ad ρ`, if the base ring contains `ℚ`. -/
theorem gradedPullback_mem_baseChange [Algebra ℚ K] (σ : B →ₐ[K] B') (v : B'ˣ)
    {p : Submodule K 𝔤} (hp : ∀ x ∈ p, ⁅ρ, x⁆ ∈ p) {z : B ⊗[K] 𝔤} (hz : z ∈ p.baseChange B) :
    gradedPullback hρ σ v z ∈ p.baseChange B' := by
  have hgraded : p = ⨆ j : ℤ, p ⊓ (ad K 𝔤 ρ).eigenspace (j : K) := by
    -- The eigenvalues lie in the field `ℚ`.
    simpa only [map_intCast, hρ.submodule_iSup_eq_top, inf_top_eq] using
      p.inf_iSup_eigenspace_algebraMap (f := ad K 𝔤 ρ) hp fun j : ℤ ↦ (j : ℚ)
  rw [gradedPullback_apply]
  refine (Submodule.baseChange_le_iff_le_comap (q := (p.baseChange B').comap
    ((gradingAut (isInternal_eigenspace_ad_one_tmul_intCast B' hρ) v).toLinearEquiv :
      B' ⊗[K] 𝔤 →ₗ[B'] B' ⊗[K] 𝔤))).2 (hgraded.le.trans (iSup_le fun j x hx ↦ ?_))
    (ExtendScalars.map_mem_baseChange σ (f := LieHom.id) (fun _ h ↦ h) hz)
  simpa [gradingAut_tmul_of_mem hρ v hx.2] using Submodule.tmul_mem_baseChange_of_mem _ hx.1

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
  have := Module.End.charZero_of_isInternal_eigenspace_intCast hρ
  refine gradedPullback_mem_baseChange hρ σ v (fun x hx ↦ ?_) hz
  have hh : h ∈ (LieFiltration.ofEigenspaceAd K h).layer 0 :=
    LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer h le_rfl (by simp)
  rw [smul_lie]
  simpa using Submodule.smul_mem _ (2 : K)⁻¹ ((LieFiltration.ofEigenspaceAd K h).lie_mem hh hx)

/-- The graded pullback carries `ad`-nilpotent elements to `ad`-nilpotent elements. -/
theorem isNilpotent_ad_gradedPullback (σ : B →ₐ[K] B') (v : B'ˣ) {x : B ⊗[K] 𝔤}
    (hx : IsNilpotent (ad K (B ⊗[K] 𝔤) x)) :
    IsNilpotent (ad K (B' ⊗[K] 𝔤) (gradedPullback hρ σ v x)) := by
  let e := gradingAut (isInternal_eigenspace_ad_one_tmul_intCast B' hρ) v
  have he (z : B' ⊗[K] 𝔤) : e.toLieHom.restrictScalars K z = e z := by
    rw [LieHom.restrictScalars_apply, LieEquiv.coe_toLieHom]
  rw [gradedPullback_apply, ← he]
  exact LieHom.isNilpotent_ad_of_surjective _
    (fun z ↦ ⟨e.symm z, by rw [he, LieEquiv.apply_symm_apply]⟩)
    (by simpa using ExtendScalars.isNilpotent_ad_smul_map σ hx 1)

/-- **The graded pullback preserves invariant forms.** Let `κ` be an invariant bilinear form on `𝔤`.
Its extensions of scalars satisfy `κ(T y, T z) = σ(κ(y, z))` for the graded pullback `T` along
`(σ, v)`, because `κ` pairs `𝔤_i` with `𝔤_j` to zero unless `i + j = 0`. Here `K` is torsion-free as
an abelian group. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.baseChange_gradedPullback [HasUniqueDiv K]
    {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (σ : B →ₐ[K] B') (v : B'ˣ)
    (y z : B ⊗[K] 𝔤) :
    LinearMap.BilinForm.baseChange B' κ (gradedPullback hρ σ v y) (gradedPullback hρ σ v z) =
      σ (LinearMap.BilinForm.baseChange B κ y z) := by
  induction y using TensorProduct.inductionOn_iSup hρ.submodule_iSup_eq_top with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
  | tmul i b x hx =>
  induction z using TensorProduct.inductionOn_iSup hρ.submodule_iSup_eq_top with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul j c w hw =>
  simp only [gradedPullback_tmul_of_mem hρ σ v hx, gradedPullback_tmul_of_mem hρ σ v hw,
    LinearMap.BilinForm.baseChange_tmul, map_smul, map_mul]
  by_cases hij : i + j = 0
  · rw [mul_mul_mul_comm, ← Units.val_mul, ← zpow_add, hij, zpow_zero, Units.val_one, one_mul]
  · have hreg : IsSMulRegular K ((i : K) + (j : K)) := fun a b hab ↦
      zsmul_right_injective hij (by simpa [← Int.cast_add, ← zsmul_eq_mul] using hab)
    rw [(hκ.isSkewAdjoint_toEnd ρ).apply_eq_zero_of_mem_genEigenspace hreg
      (Module.End.mem_genEigenspace_one.2 (Module.End.mem_eigenspace_iff.1 hx))
      (Module.End.mem_genEigenspace_one.2 (Module.End.mem_eigenspace_iff.1 hw)), zero_smul,
      zero_smul]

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

/-- **The graded pullback intertwines covariant derivatives.** If `δ' (σ b) = v σ(δ b)`, then the
covariant derivative `δ' + [a^σ, ·]` of the pullback of a connection `δ + a`, applied to the graded
pullback of `z`, is `v` times the graded pullback of the covariant derivative `δ z + [a, z]`. -/
theorem ofDerivation_gradedPullback_add_connectionPullback_lie {δ : Derivation K B B}
    {δ' : Derivation K B' B'} {σ : B →ₐ[K] B'} {v : B'ˣ} (hσ : ∀ b, δ' (σ b) = v * σ (δ b))
    (a z : B ⊗[K] 𝔤) :
    Lie.Derivation.ofDerivation 𝔤 δ' (gradedPullback hρ σ v z) +
        ⁅connectionPullback hρ σ v δ' a, gradedPullback hρ σ v z⁆ =
      (v : B') • gradedPullback hρ σ v (Lie.Derivation.ofDerivation 𝔤 δ z + ⁅a, z⁆) := by
  rw [ofDerivation_gradedPullback hρ hσ, connectionPullback_def, sub_lie, smul_lie, smul_lie,
    map_add, LieHom.map_lie, smul_add]
  abel

/-! ### The infinitesimal pullback -/

/-- **The graded Lie derivative** along the derivation `a δ` of `B`, for `a ∈ B`: the linear map
`z ↦ a δ(z) + δ(a) (z + [ρ, z])`. It is the first-order part of the linear part `z ↦ v v^ρ(σ(z))` of
the rescaled pullback of connections (`TauCeti.smul_gradedPullback_eq_add_smul_gradedLieDeriv`). -/
noncomputable def gradedLieDeriv (ρ : 𝔤) (δ : Derivation K B B) (a : B) :
    B ⊗[K] 𝔤 →ₗ[K] B ⊗[K] 𝔤 :=
  a • (Lie.Derivation.ofDerivation 𝔤 δ : B ⊗[K] 𝔤 →ₗ[K] B ⊗[K] 𝔤) +
    δ a • (LinearMap.id + ad K (B ⊗[K] 𝔤) (1 ⊗ₜ ρ))

theorem gradedLieDeriv_apply (ρ : 𝔤) (δ : Derivation K B B) (a : B) (z : B ⊗[K] 𝔤) :
    gradedLieDeriv ρ δ a z =
      a • Lie.Derivation.ofDerivation 𝔤 δ z + δ a • (z + ⁅(1 : B) ⊗ₜ[K] ρ, z⁆) := by
  simp [gradedLieDeriv]

/-- The graded Lie derivative preserves the extension of scalars of a submodule that is stable under
`ad ρ`. -/
theorem gradedLieDeriv_mem_baseChange {p : Submodule K 𝔤} (hp : ∀ x ∈ p, ⁅ρ, x⁆ ∈ p)
    (δ : Derivation K B B) (a : B) {z : B ⊗[K] 𝔤} (hz : z ∈ p.baseChange B) :
    gradedLieDeriv ρ δ a z ∈ p.baseChange B := by
  have hlie : ⁅(1 : B) ⊗ₜ[K] ρ, z⁆ ∈ p.baseChange B := by
    refine Submodule.lie_mem_baseChange (p := K ∙ ρ) (fun hx hm ↦ ?_)
      (Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.mem_span_singleton_self ρ)) hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [smul_lie]
    exact p.smul_mem c (hp _ hm)
  rw [gradedLieDeriv_apply]
  exact add_mem (Submodule.smul_mem _ _ (Lie.Derivation.ofDerivation_mem_baseChange δ hz))
    (Submodule.smul_mem _ _ (add_mem hz hlie))

/-- On `B ⊗ 𝔤_j` the graded Lie derivative is
`u ⊗ x ↦ (a δ(u) + (j + 1) δ(a) u) ⊗ x`, the Lie derivative of a form of degree `j + 1`. -/
theorem gradedLieDeriv_tmul_of_mem {j : ℤ} {x : 𝔤} (hx : x ∈ (ad K 𝔤 ρ).eigenspace (j : K))
    (δ : Derivation K B B) (a u : B) :
    gradedLieDeriv ρ δ a (u ⊗ₜ x) = (a * δ u + ((j + 1 : ℤ) : B) * (δ a * u)) ⊗ₜ x := by
  have hlie : ⁅ρ, x⁆ = (j : K) • x := by simpa using hx
  have hj : (u : B) ⊗ₜ[K] ((j : K) • x) = ((j : B) * u) ⊗ₜ x := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, map_intCast]
  simp only [gradedLieDeriv_apply, ExtendScalars.bracket_tmul, one_mul, hlie, hj,
    Lie.Derivation.ofDerivation_apply, LinearMap.rTensor_tmul, Derivation.coeFn_coe,
    TensorProduct.smul_tmul', ← TensorProduct.add_tmul, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- Constants of degree `-1` do not contribute to the graded Lie derivative. -/
theorem gradedLieDeriv_one_tmul_add_of_mem {x : 𝔤} (hx : x ∈ (ad K 𝔤 ρ).eigenspace ((-1 : ℤ) : K))
    (δ : Derivation K B B) (a : B) (z : B ⊗[K] 𝔤) :
    gradedLieDeriv ρ δ a (1 ⊗ₜ x + z) = gradedLieDeriv ρ δ a z := by
  rw [map_add, gradedLieDeriv_tmul_of_mem hx]
  simp

/-- **Pairings with homogeneous elements.** If `κ` is an invariant form and `[ρ, x] = j x`, then
`κ(x, ·)` maps the graded Lie derivative along `a δ` to the Lie derivative
`c ↦ a δ(c) + (1 - j) δ(a) c` of forms of degree `1 - j`. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.baseChange_one_tmul_gradedLieDeriv
    {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) {j : ℤ} {x : 𝔤}
    (hx : x ∈ (ad K 𝔤 ρ).eigenspace (j : K)) (δ : Derivation K B B) (a : B) (z : B ⊗[K] 𝔤) :
    κ.baseChange B (1 ⊗ₜ x) (gradedLieDeriv ρ δ a z) =
      a * δ (κ.baseChange B (1 ⊗ₜ x) z) +
        ((1 - j : ℤ) : B) * (δ a * κ.baseChange B (1 ⊗ₜ x) z) := by
  have hlie : κ.baseChange B (1 ⊗ₜ x) ⁅(1 : B) ⊗ₜ[K] ρ, z⁆ =
      -((j : B) * κ.baseChange B (1 ⊗ₜ x) z) := by
    have hx' : ⁅(1 : B) ⊗ₜ[K] ρ, (1 : B) ⊗ₜ[K] x⁆ = (j : B) • 1 ⊗ₜ x :=
      Module.End.mem_eigenspace_iff.1 (tmul_mem_eigenspace_ad_one_tmul_intCast hx 1)
    have h := hκ.baseChange B (1 ⊗ₜ ρ) (1 ⊗ₜ x) z
    rw [hx', map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [h, neg_neg]
  have hδ : κ.baseChange B (1 ⊗ₜ x) (Lie.Derivation.ofDerivation 𝔤 δ z) =
      δ (κ.baseChange B (1 ⊗ₜ x) z) := by
    simp [κ.derivation_baseChange_apply, Lie.Derivation.ofDerivation_apply]
  simp only [gradedLieDeriv_apply, map_add, map_smul, hlie, hδ, smul_eq_mul]
  push_cast
  ring

/-- **The graded Lie derivatives represent the derivations `a δ`**, whose commutators are
`[a δ, b δ] = (a δ(b) - b δ(a)) δ`. -/
theorem gradedLieDeriv_commutator (ρ : 𝔤) (δ : Derivation K B B) (a b : B) (z : B ⊗[K] 𝔤) :
    gradedLieDeriv ρ δ a (gradedLieDeriv ρ δ b z) -
        gradedLieDeriv ρ δ b (gradedLieDeriv ρ δ a z) =
      gradedLieDeriv ρ δ (a * δ b - b * δ a) z := by
  have hρ' : Lie.Derivation.ofDerivation 𝔤 δ ((1 : B) ⊗ₜ[K] ρ) = 0 := by simp
  simp only [gradedLieDeriv_apply, map_sub, map_add, Lie.Derivation.ofDerivation_leibniz,
    LieDerivation.apply_lie_eq_add, hρ', zero_lie, add_zero, lie_add, lie_smul, Derivation.leibniz,
    smul_eq_mul]
  module

/-- **The linear part of the pullback intertwines graded Lie derivatives.** If `σ` satisfies the
chain rule `δ' (σ b) = v σ(δ b)`, then the vector field `a δ` pulls back to `v⁻¹ σ(a) δ'`, and
`z ↦ v v^ρ(σ(z))` carries the graded Lie derivative along `a δ` to that along `v⁻¹ σ(a) δ'`. -/
theorem smul_gradedPullback_gradedLieDeriv {δ : Derivation K B B} {δ' : Derivation K B' B'}
    {σ : B →ₐ[K] B'} {v : B'ˣ} (hσ : ∀ b, δ' (σ b) = v * σ (δ b)) (a : B) (z : B ⊗[K] 𝔤) :
    (v : B') • gradedPullback hρ σ v (gradedLieDeriv ρ δ a z) =
      gradedLieDeriv ρ δ' (↑v⁻¹ * σ a) ((v : B') • gradedPullback hρ σ v z) := by
  have hv : δ' v = v * δ'.logDeriv (.ofMul v) := by simp
  have hi : δ' (↑v⁻¹ : B') = -(↑v⁻¹ * δ'.logDeriv (.ofMul v)) := by
    rw [← δ'.val_smul_logDeriv v⁻¹, ofMul_inv, map_neg, smul_neg, smul_eq_mul]
  simp only [gradedLieDeriv_apply, map_add, gradedPullback_smul, LieHom.map_lie,
    gradedPullback_one_tmul_self, Lie.Derivation.ofDerivation_leibniz,
    ofDerivation_gradedPullback hρ hσ, lie_smul, Derivation.leibniz, hv, hi, hσ, smul_eq_mul]
  simp only [smul_add, smul_smul]
  have h1 := v.inv_mul
  match_scalars
  · linear_combination (-(v : B') * σ a) * h1
  · linear_combination (-(v : B') * σ (δ a)) * h1
  · linear_combination (-(v : B') * σ (δ a)) * h1

/-- **The first-order part of the linear part of the pullback.** Let `ε ∈ B` satisfy `ε² = 0`. For
`σ b = b + ε a δ(b)` and `v = 1 + ε δ(a)`, the map `z ↦ v v^ρ(σ(z))` is `z ↦ z + ε L z`, where `L`
is the graded Lie derivative along `a δ`. -/
theorem smul_gradedPullback_eq_add_smul_gradedLieDeriv [Module.Flat K B] {δ : Derivation K B B}
    {σ : B →ₐ[K] B} {v : Bˣ} {ε a : B} (hε : ε ^ 2 = 0) (hσ : ∀ b, σ b = b + ε * (a * δ b))
    (hv : (v : B) = 1 + ε * δ a) (z : B ⊗[K] 𝔤) :
    (v : B) • gradedPullback hρ σ v z = z + ε • gradedLieDeriv ρ δ a z := by
  have hx : (ε * δ a) ^ 2 = 0 := by rw [mul_pow, hε, zero_mul]
  induction z using TensorProduct.inductionOn_iSup hρ.submodule_iSup_eq_top with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]; abel
  | tmul j u x hx' =>
    have hz : (v : B) * ((v ^ j : Bˣ) : B) = 1 + ((1 + j : ℤ) : B) * (ε * δ a) := by
      rw [← Units.val_mul, ← zpow_one_add, val_zpow_of_val_eq_one_add_of_sq_eq_zero hv hx,
        zsmul_eq_mul]
    simp only [gradedPullback_tmul_of_mem hρ σ v hx', gradedLieDeriv_tmul_of_mem hx',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul, smul_eq_mul, ← mul_assoc (v : B), hz,
      hσ]
    congr 1
    push_cast
    linear_combination ((1 + j) * δ a * a * δ u) * hε

end TauCeti
