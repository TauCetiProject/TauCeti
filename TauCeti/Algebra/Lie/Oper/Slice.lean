/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Gauge.Pullback
public import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
public import TauCeti.RingTheory.Derivation.Schwarzian
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Algebra.Ring.SquareZero

/-!
# The pullback of oper normal forms along a change of coordinate

Let `(h, e, f)` be an `sl₂` triple in a Lie algebra `𝔤` over a field `K`, and suppose that `𝔤` is
the direct sum of the eigenspaces of `ad ρ`, for `ρ = h / 2`, at the integers. This forces `K` to
have characteristic zero. For the principal triple of a split semisimple Lie algebra the hypothesis
holds, with `ρ = ρ^∨` (`IsSl2Triple.isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip`). For
the comparison with normal forms `𝔤` is assumed to be finite-dimensional. Over a commutative
differential `K`-algebra `(B, δ)`, the connections `δ + f + q` with `q ∈ B ⊗ ker (ad e)` are the
Drinfeld–Sokolov normal forms (`IsSl2Triple.normalForm`); for the principal triple they are the
canonical representatives of opers of the adjoint group.

Let `σ : B → B'` satisfy the chain rule `δ' (σ b) = v σ(δ b)` for a unit `v`, as the substitution of
a change of coordinate `φ` does with `v = φ'`. This file computes the normal form of the rescaled
pullback `TauCeti.connectionPullback` of `δ + f + q`. It is `δ' + f + q^σ`, where

`q^σ = v v^ρ(σ(q)) - (1/2) {v} e`

and `{v} = δ' (δ' v / v) - (1/2) (δ' v / v)²` is the Schwarzian. Indeed the pullback is
`δ' + f + v v^ρ(σ(q)) - c ρ` with `c = δ' v / v`, and the gauge transformation by `exp ((c / 2) e)`
removes the term `c ρ` and adds `-(1/2) {v} e`
(`IsSl2Triple.expGauge_connectionPullback_one_tmul_f_add`).

If `p i` are eigenvectors of `ad ρ` with eigenvalues `d i`, then the coordinates of `∑ u i ⊗ p i`
transform by `u i ↦ σ(u i) v ^ (d i + 1)`, except that `(1/2) {v}` is subtracted from the coordinate
of `e` (`IsSl2Triple.operPullback_sum_tmul`). The composition law of the Schwarzian makes these
transformations compatible with composition (`IsSl2Triple.operPullback_operPullback`).

The case of Laurent series and formal coordinates is in `TauCeti.Algebra.Lie.Oper.Coordinate`.

## Main definitions

* `IsSl2Triple.operPullback hρ σ v δ'`: the map `q ↦ q^σ`.
* `IsSl2Triple.operDeriv δ a`: its first-order part along the derivation `a δ`.

## Main results

* `IsSl2Triple.normalForm_connectionPullback_one_tmul_f_add`: the normal form of the pullback of
  `δ + f + q` is `δ' + f + q^σ`.
* `IsSl2Triple.expGauge_expGauge_connectionPullback`: the pullback of an arbitrary connection
  `δ + a`, with `a - f` of nonnegative weight, is carried to `δ' + f + q^σ` by two exponential gauge
  transformations, where `δ + f + q` is the normal form of `δ + a`.
* `IsSl2Triple.operPullback_operPullback` and `IsSl2Triple.map_operPullback`: the composition law
  and naturality.
* `IsSl2Triple.operPullback_sum_tmul`: the formula in homogeneous coordinates.
* `IsSl2Triple.operPullback_eq_add_smul_operDeriv`: the first-order part.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3, equation (4.2-3), and §4.2.4.
* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
-/

public section

open LieAlgebra TauCeti
open scoped TensorProduct

namespace IsSl2Triple

variable {K 𝔤 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] {h e f : 𝔤}

omit [LieRing 𝔤] [LieAlgebra K 𝔤] in
/-- Homomorphisms of algebras preserve `1/2`. -/
private theorem map_invOf_two {B C : Type*} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [Invertible (2 : B)] [Invertible (2 : C)] (g : B →ₐ[K] C) : g ⅟(2 : B) = ⅟(2 : C) :=
  (invOf_eq_right_inv (two_mul_map_invOf_two g)).symm

omit [LieRing 𝔤] [LieAlgebra K 𝔤] in
/-- The image of `1/2` in a `K`-algebra. -/
private theorem algebraMap_inv_two [CharZero K] {B : Type*} [CommRing B] [Algebra K B]
    [Invertible (2 : B)] : algebraMap K B (2 : K)⁻¹ = ⅟(2 : B) :=
  (invOf_eq_right_inv (by rw [← map_ofNat (algebraMap K B) 2, ← map_mul,
    mul_inv_cancel₀ two_ne_zero, map_one])).symm

variable (t : IsSl2Triple h e f)
  (hρ : DirectSum.IsInternal fun j : ℤ ↦ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K))
  {B B' B'' : Type*} [CommRing B] [Algebra K B] [CommRing B'] [Algebra K B'] [CommRing B'']
  [Algebra K B'']

include t

include hρ in
/-- The grading by the eigenvalues of `ad (h / 2)` forces `K` to have characteristic zero. -/
theorem charZero_of_isInternal_eigenspace_ad_inv_two_smul : CharZero K :=
  have : Nontrivial 𝔤 := ⟨h, 0, t.h_ne_zero⟩
  charZero_of_isInternal_eigenspace hρ

/-- The nilpositive element is an eigenvector of `ad (h / 2)` with eigenvalue `1`. -/
theorem e_mem_eigenspace_ad_inv_two_smul [NeZero (2 : K)] :
    e ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace ((1 : ℤ) : K) := by
  simp [t.lie_h_e_smul K, smul_smul, inv_mul_cancel₀ (two_ne_zero' K)]

/-- The nilnegative element is an eigenvector of `ad (h / 2)` with eigenvalue `-1`. -/
theorem f_mem_eigenspace_ad_inv_two_smul [NeZero (2 : K)] :
    f ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace ((-1 : ℤ) : K) := by
  simp [t.lie_lie_smul_f K, smul_smul, inv_mul_cancel₀ (two_ne_zero' K)]

/-- The graded pullback multiplies `1 ⊗ e` by `v`. -/
theorem gradedPullback_one_tmul_e (σ : B →ₐ[K] B') (v : B'ˣ) :
    gradedPullback hρ σ v (1 ⊗ₜ e) = (v : B') • 1 ⊗ₜ e := by
  have := t.charZero_of_isInternal_eigenspace_ad_inv_two_smul hρ
  simp [gradedPullback_tmul_of_mem hρ σ v t.e_mem_eigenspace_ad_inv_two_smul,
    TensorProduct.smul_tmul']

/-- The graded pullback divides `1 ⊗ f` by `v`. -/
theorem gradedPullback_one_tmul_f (σ : B →ₐ[K] B') (v : B'ˣ) :
    gradedPullback hρ σ v (1 ⊗ₜ f) = ((v⁻¹ : B'ˣ) : B') • 1 ⊗ₜ f := by
  have := t.charZero_of_isInternal_eigenspace_ad_inv_two_smul hρ
  simp [gradedPullback_tmul_of_mem hρ σ v t.f_mem_eigenspace_ad_inv_two_smul,
    TensorProduct.smul_tmul']

/-- The graded pullback preserves the centralizer of `e`. -/
theorem gradedPullback_mem_ker_ad_e (σ : B →ₐ[K] B') (v : B'ˣ) {q : B ⊗[K] 𝔤}
    (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    gradedPullback hρ σ v q ∈ (ad K 𝔤 e).ker.baseChange B' := by
  have := t.charZero_of_isInternal_eigenspace_ad_inv_two_smul hρ
  refine gradedPullback_mem_baseChange hρ σ v (fun x hx ↦ ?_) hq
  rw [LinearMap.mem_ker, ad_apply] at hx ⊢
  rw [leibniz_lie, hx, lie_zero, add_zero, lie_smul, ← lie_skew e h, t.lie_h_e_smul K, smul_neg,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, neg_lie, hx, neg_zero]

omit t in
/-- The graded pullback preserves the filtration by the eigenvalues of `ad h`. -/
theorem _root_.TauCeti.gradedPullback_mem_baseChange_layer (σ : B →ₐ[K] B') (v : B'ˣ)
    {i : ℤ} {z : B ⊗[K] 𝔤}
    (hz : z ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B) :
    gradedPullback hρ σ v z ∈ ((LieFiltration.ofEigenspaceAd K h).layer i).baseChange B' := by
  refine gradedPullback_mem_baseChange hρ σ v (fun x hx ↦ ?_) hz
  have hh : h ∈ (LieFiltration.ofEigenspaceAd K h).layer 0 :=
    LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer h le_rfl (by simp)
  rw [smul_lie]
  simpa using Submodule.smul_mem _ (2 : K)⁻¹ ((LieFiltration.ofEigenspaceAd K h).lie_mem hh hx)

/-! ### The pullback -/

variable [Invertible (2 : B')] [Invertible (2 : B'')]

omit t in
/-- **The pullback of a canonical representative.** This is `q ↦ v v^ρ(σ(q)) - (1/2) {v} e`, where
`ρ = h / 2` and `{v}` is the Schwarzian of `v` along `δ'`. If `σ` satisfies the chain rule
`δ' (σ b) = v σ(δ b)` and `q ∈ B ⊗ ker (ad e)`, then `δ' + f + q^σ` is the normal form of the
rescaled pullback of `δ + f + q`
(`IsSl2Triple.normalForm_connectionPullback_one_tmul_f_add`). -/
noncomputable def operPullback (_t : IsSl2Triple h e f) (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') (q : B ⊗[K] 𝔤) : B' ⊗[K] 𝔤 :=
  (v : B') • gradedPullback hρ σ v q - (⅟(2 : B') * δ'.schwarzian v) • 1 ⊗ₜ e

theorem operPullback_def (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') (q : B ⊗[K] 𝔤) : t.operPullback hρ σ v δ' q =
      (v : B') • gradedPullback hρ σ v q - (⅟(2 : B') * δ'.schwarzian v) • 1 ⊗ₜ e :=
  (rfl)

/-- The pullback of a canonical representative is a canonical representative. -/
theorem operPullback_mem_ker_ad_e (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') {q : B ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.operPullback hρ σ v δ' q ∈ (ad K 𝔤 e).ker.baseChange B' :=
  sub_mem (Submodule.smul_mem _ _ (t.gradedPullback_mem_ker_ad_e hρ σ v hq))
    (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 (by simp)))

/-- For `v = 1`, the case of a homomorphism of differential algebras, the pullback is the extension
of `σ`. -/
@[simp]
theorem operPullback_one_right (σ : B →ₐ[K] B') (δ' : Derivation K B' B') (q : B ⊗[K] 𝔤) :
    t.operPullback hρ σ 1 δ' q = ExtendScalars.map σ LieHom.id q := by
  simp [operPullback_def]

/-- **The composition law of the pullbacks**: if `τ : B' → B''` satisfies the chain rule for the
unit `w`, then pulling back along `(σ, v)` and then along `(τ, w)` is pulling back along
`(τ ∘ σ, τ(v) w)`. -/
theorem operPullback_operPullback {δ' : Derivation K B' B'} {δ'' : Derivation K B'' B''}
    (σ : B →ₐ[K] B') (v : B'ˣ) {τ : B' →ₐ[K] B''} {w : B''ˣ}
    (hτ : ∀ b, δ'' (τ b) = w * τ (δ' b)) (q : B ⊗[K] 𝔤) :
    t.operPullback hρ τ w δ'' (t.operPullback hρ σ v δ' q) =
      t.operPullback hρ (τ.comp σ) (Units.map (τ : B' →* B'') v * w) δ'' q := by
  have hS : δ''.schwarzian (Units.map (τ : B' →* B'') v * w) =
      (w : B'') ^ 2 * τ (δ'.schwarzian v) + δ''.schwarzian w :=
    δ'.schwarzian_map_mul δ'' (σ := (τ : B' →+* B'')) hτ v
  simp only [operPullback_def, map_sub, gradedPullback_smul, gradedPullback_gradedPullback,
    t.gradedPullback_one_tmul_e, hS, map_mul, map_invOf_two, Units.val_mul, Units.coe_map,
    MonoidHom.coe_ofClass]
  module

omit [Invertible (2 : B'')] in
/-- **Naturality of the pullback in the coefficients.** Let `g : B → C` and `g' : B' → C'` be
homomorphisms with `g' ∘ σ = τ ∘ g`, and let `g'` commute with the derivations. Then `g'` carries
the pullback along `(σ, v)` to the pullback along `(τ, g'(v))`. -/
theorem map_operPullback {C C' : Type*} [CommRing C] [Algebra K C] [CommRing C'] [Algebra K C']
    [Invertible (2 : C')] {σ : B →ₐ[K] B'} {τ : C →ₐ[K] C'} {g : B →ₐ[K] C} {g' : B' →ₐ[K] C'}
    (hg : g'.comp σ = τ.comp g) (v : B'ˣ) {δ' : Derivation K B' B'} {ε : Derivation K C' C'}
    (hg' : ∀ b, ε (g' b) = g' (δ' b)) (q : B ⊗[K] 𝔤) :
    ExtendScalars.map g' LieHom.id (t.operPullback hρ σ v δ' q) =
      t.operPullback hρ τ (Units.map (g' : B' →* C') v) ε (ExtendScalars.map g LieHom.id q) := by
  have hS : g' (δ'.schwarzian v) = ε.schwarzian (Units.map (g' : B' →* C') v) :=
    δ'.map_schwarzian ε (σ := (g' : B' →+* C')) (fun b ↦ (hg' b).symm) v
  rw [operPullback_def, map_sub, ExtendScalars.map_smulₛₗ, ExtendScalars.map_smulₛₗ,
    map_gradedPullback hρ hg, ExtendScalars.map_apply_tmul, map_mul, map_invOf_two, hS, map_one,
    LieHom.id_apply, operPullback_def, Units.coe_map, MonoidHom.coe_ofClass]

omit [Invertible (2 : B')] in
/-- The rescaled pullback of the connection `δ + f + q`, before it is brought to its normal form.
The coefficient of `f` is again `1`. -/
theorem connectionPullback_one_tmul_f_add (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') (q : B ⊗[K] 𝔤) :
    connectionPullback hρ σ v δ' (1 ⊗ₜ f + q) =
      1 ⊗ₜ f + (v : B') • gradedPullback hρ σ v q -
        δ'.logDeriv (.ofMul v) • 1 ⊗ₜ ((2 : K)⁻¹ • h) := by
  rw [connectionPullback_def, map_add, t.gradedPullback_one_tmul_f, smul_add, smul_smul,
    Units.mul_inv, one_smul]

section Gauge

variable [CharZero K] [FiniteDimensional K 𝔤]

omit [Invertible (2 : B')] [Invertible (2 : B'')] in
/-- **Removing a multiple of `h` by a gauge transformation.** If `w` commutes with `1 ⊗ e`, then the
exponential of `s e` carries the connection `δ + f + w - s h` to `δ + f + w - (δ s - s ^ 2) e`. -/
theorem expGauge_smul_one_tmul_e (δ : Derivation K B B) (s : B) {w : B ⊗[K] 𝔤}
    (hw : w ∈ (ad K 𝔤 e).ker.baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (s • 1 ⊗ₜ e) (1 ⊗ₜ f + w - s • 1 ⊗ₜ h) =
      1 ⊗ₜ f + w - (δ s - s ^ 2) • 1 ⊗ₜ e := by
  have hew : ⁅(1 : B) ⊗ₜ[K] e, w⁆ = 0 := ExtendScalars.mem_baseChange_ker_ad_iff.1 hw
  have hnil : IsNilpotent (ad K (B ⊗[K] 𝔤) (s • 1 ⊗ₜ e)) :=
    t.isNilpotent_ad_of_mem_baseChange_layer_two (Submodule.smul_mem _ _
      (Submodule.tmul_mem_baseChange_of_mem 1 t.e_mem_ofEigenspaceAd_layer_two))
  have hef : ⁅(1 : B) ⊗ₜ[K] e, (1 : B) ⊗ₜ[K] f⁆ = 1 ⊗ₜ h := by
    rw [ExtendScalars.bracket_tmul, one_mul, t.lie_e_f]
  have heh : ⁅(1 : B) ⊗ₜ[K] e, (1 : B) ⊗ₜ[K] h⁆ = -((2 : B) • 1 ⊗ₜ e) := by
    rw [ExtendScalars.bracket_tmul, one_mul, ← lie_skew, t.lie_h_e_nsmul, TensorProduct.tmul_neg,
      TensorProduct.tmul_smul, two_smul, two_smul]
  have hD : Lie.Derivation.ofDerivation 𝔤 δ (s • 1 ⊗ₜ e) = δ s • 1 ⊗ₜ e := by
    simp [TensorProduct.smul_tmul']
  -- The first two terms of the series; the others vanish.
  have hu : ⁅s • (1 : B) ⊗ₜ[K] e, 1 ⊗ₜ f + w - s • 1 ⊗ₜ h⁆ -
      Lie.Derivation.ofDerivation 𝔤 δ (s • 1 ⊗ₜ e) =
        s • 1 ⊗ₜ h + (2 * s ^ 2 - δ s) • 1 ⊗ₜ e := by
    simp only [hD, smul_lie, lie_sub, lie_add, lie_smul, hef, hew, heh]
    module
  have hu' : ⁅s • (1 : B) ⊗ₜ[K] e, s • 1 ⊗ₜ h + (2 * s ^ 2 - δ s) • (1 : B) ⊗ₜ[K] e⁆ =
      (2 : K) • (-s ^ 2) • 1 ⊗ₜ e := by
    simp only [smul_lie, lie_add, lie_smul, heh, lie_self, two_smul K]
    module
  have h2 : algebraMap ℚ K ((1 + 1).factorial : ℚ)⁻¹ = (2 : K)⁻¹ := by simp
  rw [LieDerivation.expGauge_eq_sum_of_pow_apply_eq_zero _ (N := 2) hnil
    (by rw [hu, pow_two, mul_apply_eq_comp, ad_apply, ad_apply, hu']; simp), hu,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, ad_apply, hu', h2,
    inv_smul_smul₀ two_ne_zero]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul,
    one_apply_eq_self]
  module

/-- **The gauge transformation of the pullback of a canonical representative.** For
`q ∈ B ⊗ ker (ad e)` and `c = δ' v / v`, the exponential of `(c / 2) e` carries the rescaled
pullback `δ' + f + v v^ρ(σ(q)) - c ρ` of `δ + f + q` to `δ' + f + q^σ`. -/
theorem expGauge_connectionPullback_one_tmul_f_add (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') {q : B ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ').expGauge
        ((⅟(2 : B') * δ'.logDeriv (.ofMul v)) • 1 ⊗ₜ e)
        (connectionPullback hρ σ v δ' (1 ⊗ₜ f + q)) =
      1 ⊗ₜ f + t.operPullback hρ σ v δ' q := by
  have hmem := Submodule.smul_mem _ (v : B') (t.gradedPullback_mem_ker_ad_e hρ σ v hq)
  have hhalf : δ'.logDeriv (.ofMul v) • (1 : B') ⊗ₜ[K] ((2 : K)⁻¹ • h) =
      (⅟(2 : B') * δ'.logDeriv (.ofMul v)) • 1 ⊗ₜ h := by
    rw [TensorProduct.tmul_smul, ← algebraMap_smul B' (2 : K)⁻¹, algebraMap_inv_two, smul_smul,
      mul_comm]
  have h2 : δ' ⅟(2 : B') = 0 := by
    rw [← algebraMap_inv_two (K := K), Derivation.map_algebraMap]
  rw [t.connectionPullback_one_tmul_f_add, hhalf, t.expGauge_smul_one_tmul_e δ' _ hmem,
    operPullback_def, Derivation.schwarzian_def, Derivation.leibniz, h2, smul_zero, add_zero,
    smul_eq_mul, add_sub_assoc]
  ring_nf

/-- **The normal form of the pullback of a canonical representative.** For `q ∈ B ⊗ ker (ad e)`, the
rescaled pullback of `δ + f + q` has the Drinfeld–Sokolov normal form `δ' + f + q^σ`. -/
theorem normalForm_connectionPullback_one_tmul_f_add (σ : B →ₐ[K] B') (v : B'ˣ)
    (δ' : Derivation K B' B') {q : B ⊗[K] 𝔤} (hq : q ∈ (ad K 𝔤 e).ker.baseChange B) :
    t.normalForm δ' (connectionPullback hρ σ v δ' (1 ⊗ₜ f + q)) =
      1 ⊗ₜ f + t.operPullback hρ σ v δ' q := by
  have h := t.expGauge_connectionPullback_one_tmul_f_add hρ σ v δ' hq
  rw [normalForm_def, ← t.eq_normalFormGauge δ' (Submodule.smul_mem _ _
    (Submodule.tmul_mem_baseChange_of_mem 1 t.e_mem_ofEigenspaceAd_layer_two)) ?_, h]
  rw [h, add_sub_cancel_left]
  exact t.operPullback_mem_ker_ad_e hρ σ v δ' hq

/-- **The pullback of an arbitrary connection.** Let `σ` satisfy the chain rule
`δ' (σ b) = v σ(δ b)`, and let `δ + f + q` be the normal form of `δ + a`, where `a - f` has
nonnegative weight. The rescaled pullback of `δ + a` is carried to `δ' + f + q^σ` by two successive
gauge transformations: the exponential of the graded pullback of the gauge element of `a`, and then
that of `(c / 2) e`, with `c = δ' v / v`. -/
theorem expGauge_expGauge_connectionPullback {σ : B →ₐ[K] B'} {v : B'ˣ}
    {δ : Derivation K B B} {δ' : Derivation K B' B'} (hσ : ∀ b, δ' (σ b) = v * σ (δ b))
    {a : B ⊗[K] 𝔤}
    (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B) :
    (Lie.Derivation.ofDerivation 𝔤 δ').expGauge
        ((⅟(2 : B') * δ'.logDeriv (.ofMul v)) • 1 ⊗ₜ e)
        ((Lie.Derivation.ofDerivation 𝔤 δ').expGauge
          (gradedPullback hρ σ v (t.normalFormGauge δ a)) (connectionPullback hρ σ v δ' a)) =
      1 ⊗ₜ f + t.operPullback hρ σ v δ' (t.normalForm δ a - 1 ⊗ₜ f) := by
  rw [← connectionPullback_expGauge hρ hσ (t.isNilpotent_ad_of_mem_baseChange_layer_two
    (t.normalFormGauge_mem_layer_two δ a)), ← normalForm_def,
    ← t.expGauge_connectionPullback_one_tmul_f_add hρ σ v δ' (t.normalForm_sub_mem_ker_ad_e δ ha),
    add_sub_cancel]

end Gauge

/-- **The pullback in homogeneous coordinates.** Let `p i` be eigenvectors of `ad (h / 2)` with
eigenvalues `d i`. The coordinate `u i` of `p i` is carried to `σ(u i) v ^ (d i + 1)`, and
`(1/2) {v}` is subtracted from the coordinate of `e`. -/
theorem operPullback_sum_tmul (σ : B →ₐ[K] B') (v : B'ˣ) (δ' : Derivation K B' B') {ι : Type*}
    (s : Finset ι) {d : ι → ℤ} {p : ι → 𝔤}
    (hp : ∀ i ∈ s, p i ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d i : K)) (u : ι → B) :
    t.operPullback hρ σ v δ' (∑ i ∈ s, u i ⊗ₜ p i) =
      ∑ i ∈ s, (σ (u i) * ((v ^ (d i + 1) : B'ˣ) : B')) ⊗ₜ p i -
        (⅟(2 : B') * δ'.schwarzian v) • 1 ⊗ₜ e := by
  rw [operPullback_def, map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [gradedPullback_tmul_of_mem hρ σ v (hp i hi), TensorProduct.smul_tmul', smul_eq_mul,
    zpow_add_one, Units.val_mul]
  ring_nf

/-! ### The infinitesimal pullback -/

section Deriv

variable [Invertible (2 : B)] (δ : Derivation K B B)

/-- **The infinitesimal pullback of a canonical representative**, along the derivation `a δ` for
`a ∈ B`: `q ↦ a δ(q) + δ(a) (q + [ρ, q]) - (1/2) δ³(a) e`, where `ρ = h / 2`. It is the first-order
part of `IsSl2Triple.operPullback`
(`IsSl2Triple.operPullback_eq_add_smul_operDeriv`). -/
noncomputable def operDeriv (_t : IsSl2Triple h e f) (a : B) (q : B ⊗[K] 𝔤) : B ⊗[K] 𝔤 :=
  a • Lie.Derivation.ofDerivation 𝔤 δ q +
    δ a • (q + ⁅(1 : B) ⊗ₜ[K] ((2 : K)⁻¹ • h), q⁆) - (⅟(2 : B) * δ (δ (δ a))) • 1 ⊗ₜ e

theorem operDeriv_def (a : B) (q : B ⊗[K] 𝔤) : t.operDeriv δ a q =
    a • Lie.Derivation.ofDerivation 𝔤 δ q +
      δ a • (q + ⁅(1 : B) ⊗ₜ[K] ((2 : K)⁻¹ • h), q⁆) - (⅟(2 : B) * δ (δ (δ a))) • 1 ⊗ₜ e :=
  (rfl)

omit [Invertible (2 : B)] t in
/-- The linear part of the infinitesimal pullback on `B ⊗ 𝔤_j`. -/
private theorem smul_ofDerivation_add_tmul {j : ℤ} {x : 𝔤}
    (hx : x ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (j : K)) (a u : B) :
    a • Lie.Derivation.ofDerivation 𝔤 δ (u ⊗ₜ x) +
        δ a • (u ⊗ₜ x + ⁅(1 : B) ⊗ₜ[K] ((2 : K)⁻¹ • h), u ⊗ₜ[K] x⁆) =
      (a * δ u + ((j + 1 : ℤ) : B) * (δ a * u)) ⊗ₜ x := by
  have hlie : ⁅(2 : K)⁻¹ • h, x⁆ = (j : K) • x := by simpa using hx
  have hj : (u : B) ⊗ₜ[K] ((j : K) • x) = ((j : B) * u) ⊗ₜ x := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, map_intCast]
  rw [ExtendScalars.bracket_tmul, one_mul, hlie, hj, Lie.Derivation.ofDerivation_apply,
    LinearMap.rTensor_tmul, ← TensorProduct.add_tmul, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul', ← TensorProduct.add_tmul, Derivation.coeFn_coe, smul_eq_mul,
    smul_eq_mul]
  push_cast
  ring_nf

/-- **The infinitesimal pullback in homogeneous coordinates.** The coordinate `u i` of an
eigenvector `p i` of `ad (h / 2)` with eigenvalue `d i` is carried to
`a δ(u i) + (d i + 1) δ(a) (u i)`, and `(1/2) δ³(a)` is subtracted from the coordinate of `e`. -/
theorem operDeriv_sum_tmul (a : B) {ι : Type*} (s : Finset ι) {d : ι → ℤ} {p : ι → 𝔤}
    (hp : ∀ i ∈ s, p i ∈ (ad K 𝔤 ((2 : K)⁻¹ • h)).eigenspace (d i : K)) (u : ι → B) :
    t.operDeriv δ a (∑ i ∈ s, u i ⊗ₜ p i) =
      ∑ i ∈ s, (a * δ (u i) + ((d i + 1 : ℤ) : B) * (δ a * u i)) ⊗ₜ p i -
        (⅟(2 : B) * δ (δ (δ a))) • 1 ⊗ₜ e := by
  rw [operDeriv_def, map_sum, lie_sum, ← Finset.sum_add_distrib, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ smul_ofDerivation_add_tmul δ (hp i hi) a (u i)

/-- **The first-order part of the pullback.** Let `ε ∈ B` be a constant with `ε² = 0`. The pullback
along `σ b = b + ε a δ(b)` and `v = 1 + ε δ(a)` is `q ↦ q + ε δ_a q`, where `δ_a` is
`IsSl2Triple.operDeriv`. -/
theorem operPullback_eq_add_smul_operDeriv {δ : Derivation K B B} {σ : B →ₐ[K] B} {v : Bˣ}
    {ε a : B} (hε : ε ^ 2 = 0) (hδ : δ ε = 0) (hσ : ∀ b, σ b = b + ε * (a * δ b))
    (hv : (v : B) = 1 + ε * δ a) (q : B ⊗[K] 𝔤) :
    t.operPullback hρ σ v δ q = q + ε • t.operDeriv δ a q := by
  have hx : (ε * δ a) ^ 2 = 0 := by rw [mul_pow, hε, zero_mul]
  rw [operPullback_def, operDeriv_def, δ.schwarzian_of_val_eq_one_add hε hδ hv, smul_sub,
    ← add_sub_assoc, smul_smul, mul_left_comm]
  congr 1
  -- Both sides are additive in `q`; compare them on eigenvectors of `ad (h / 2)`.
  induction q using TensorProduct.inductionOn_iSup hρ.submodule_iSup_eq_top with
  | zero => simp only [map_zero, smul_zero, lie_zero, add_zero]
  | add y z hy hz => simp only [map_add, lie_add, smul_add, hy, hz]; abel
  | tmul j u x hx' =>
    rw [gradedPullback_tmul_of_mem hρ σ v hx', smul_ofDerivation_add_tmul δ hx',
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_one_add,
      val_zpow_of_val_eq_one_add_of_sq_eq_zero hv hx, hσ, zsmul_eq_mul]
    congr 1
    push_cast
    linear_combination ((1 + j) * δ a * a * δ u) * hε

end Deriv

end IsSl2Triple
