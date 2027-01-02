/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.CompletedDerivation
public import TauCeti.Algebra.Lie.Current.MaurerCartan.Action
public import TauCeti.Algebra.Lie.Derivation.InnerCorrection

import TauCeti.Algebra.Lie.Current.PairingTopology
import TauCeti.Algebra.Lie.Derivation.Action

/-!
# Conjugating vector fields by a Maurer–Cartan action

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
let `Û` be the completed enveloping algebra of the residue central extension of the currents
`L((t))` at the central value `a`, and let `(φ, θ)` be a Maurer–Cartan action of a group `Γ`
(`TauCeti.CurrentAlgebra.MaurerCartanAction`), for instance `φ = Ad` and `θ = dlog` for a group of
loops. It acts on `Û` by `g · ι(u) = ι(φ g u) - a B(θ g, φ g u)`, where
`B(f ⊗ x, h ⊗ y) = Res(f h dt) Φ(x, y)`.

A Laurent series `h` defines the derivation `D_h` of `Û` which extends the vector field `h d/dt` on
currents. The derivative `d/dt` need not commute with `φ g`, but satisfies
`φ g (u') = (φ g u)' - ⁅θ g, φ g u⁆`. So `g` need not preserve `D_h`. This file computes the
difference: if `φ g` commutes with multiplication by `h`, then

`g ∘ D_h ∘ g⁻¹ = D_h + ad (b g)`, where `b g = r B(θ g, h θ g) - ι(h θ g)`.

The scalar `r B(θ g, h θ g)` does not change the inner derivation `ad (b g)`. If every `φ g`
commutes with multiplication by `h` and `2 r Φ = a Φ`, for instance for `r = a / 2` if `2` is
invertible, it makes `b` a cocycle, `b (g g') = b g + g · b g'`: the action of `g` on `-ι(h θ g')`
creates the scalar `a B(θ g, φ g (h θ g'))`, which is the mixed term of the quadratic form
`r B(θ, h θ)` at `θ (g g') = θ g + φ g (θ g')`.

The same holds on the residue central extension `ĝ = L((t)) ⊕ R K` itself. Let `δ_h` be the
derivation of `ĝ` defined by `h d/dt`. If `φ g` commutes with multiplication by `h`, then
`g ∘ δ_h ∘ g⁻¹ = δ_h + ad (w g)` for `w g = -h θ g + r B(θ g, h θ g) K`. If every `φ g` commutes
with multiplication by `h` and `2 r Φ = Φ`, then `w` is a cocycle, `w (g g') = w g + g · w g'`.
Since `K` acts as `a` on `Û`, the image of `w g` in `Û` is the element `b g` with `a r` in place of
`r`.

## Main definitions

* `TauCeti.CurrentAlgebra.MaurerCartanAction.extensionVectorFieldCorrection`: the element
  `-h θ g + r B(θ g, h θ g) K` of `ĝ`.
* `TauCeti.CurrentAlgebra.MaurerCartanAction.vectorFieldCorrection`: the element
  `r B(θ g, h θ g) - ι(h θ g)` of `Û`.

## Main results

In the namespace `TauCeti.CurrentAlgebra.MaurerCartanAction`:

* `lift_vectorFieldExtensionDerivation` and `extensionVectorFieldCorrection_mul`: the conjugation
  formula and the product law on `ĝ`.
* `tendsto_extensionVectorFieldCorrection_single` and
  `extensionVectorFieldCorrection_of_logDeriv_eq_smul`: the analogues on `ĝ` of the limit and of the
  first-order value below.
* `toCompletedEnveloping_ι_extensionVectorFieldCorrection`: the correction in `ĝ` with scalar `r`
  has image the correction in `Û` with scalar `a r`.
* `completedEnvelopingAut_vectorFieldCompletedEnvelopingDerivation`: the conjugation formula.
* `vectorFieldCorrection_mul`: the product law.
* `tendsto_vectorFieldCorrection_single`: the corrections of `tᵐ d/dt` tend to zero as `m → ∞`.
* `vectorFieldCorrection_of_logDeriv_eq_smul`: the value `-e D_h (ι x)` at an element with `θ g`
  equal to `e x′`, for `e` of square zero.
* `isInnerCorrection_vectorFieldCompletedEnvelopingDerivation`: the conjugation formula and the
  product law together, for a monoid acting through `Γ`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Chapter 7, for the derivations
  `h d/dt` of the affine algebra.
-/

public section

noncomputable section

open scoped LaurentSeries
open Filter LieAlgebra TauCeti.UniversalEnvelopingAlgebra Topology
open LieAlgebra.ofTwoCocycle (envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra.MaurerCartanAction

variable {R L Γ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Group Γ]
  {Φ : LinearMap.BilinForm R L} (ρ : MaurerCartanAction Γ Φ)
  (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "C" => currentAlgebra R L
local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "i" => toCompletedEnveloping Φ hΦ hΦs a
local notation "D[" h "]" =>
  (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h : Module.End R Û)

/-! ### The quadratic form of the logarithmic derivative -/

section Quadratic

variable {ρ} {h : R⸨X⸩} {g : Γ}

include hΦs in
/-- **The quadratic form of the logarithmic derivative on a product.** If
`φ g (h θ g') = h φ g (θ g')`, then `q g = B(θ g, h θ g)` satisfies
`q (g g') = q g + q g' + 2 B(θ g, φ g (h θ g'))`. -/
theorem residueProductPairing_logDeriv_mul_smul {g' : Γ}
    (hh : ρ.toMonoidHom g (h • ρ.logDeriv g') = h • ρ.toMonoidHom g (ρ.logDeriv g')) :
    residueProductPairing R L Φ (ρ.logDeriv (g * g')) (h • ρ.logDeriv (g * g')) =
      residueProductPairing R L Φ (ρ.logDeriv g) (h • ρ.logDeriv g) +
        residueProductPairing R L Φ (ρ.logDeriv g') (h • ρ.logDeriv g') +
          2 * residueProductPairing R L Φ (ρ.logDeriv g)
            (ρ.toMonoidHom g (h • ρ.logDeriv g')) := by
  rw [ρ.logDeriv_mul, residueProductPairing_add_smul_add R L hΦs, ← hh,
    (ρ.isMaurerCartanPair g).residueProductPairing_map_map]

variable (ρ g) in
/-- The residue product pairing with the logarithmic derivative vanishes near zero. -/
private theorem residueProductPairing_eventually_eq_zero :
    ∀ᶠ u in 𝓝 (0 : C), residueProductPairing R L Φ (ρ.logDeriv g) u = 0 := by
  simpa using (isLocallyConstant_residueProductPairing R L Φ (ρ.logDeriv g)).eventually_eq 0

end Quadratic

/-! ### The correction in the residue central extension -/

section Extension

local notation "E" => ofTwoCocycle c

/-- **The correction of the vector field `h d/dt` in the residue central extension** under a
Maurer–Cartan action `(φ, θ)`: the element `-h θ g + r B(θ g, h θ g) K` of `ĝ`. -/
def extensionVectorFieldCorrection (r : R) (h : R⸨X⸩) (g : Γ) : E :=
  ofProd c (-(h • ρ.logDeriv g), (TrivialLieModule.equiv R C R).symm
    (r * residueProductPairing R L Φ (ρ.logDeriv g) (h • ρ.logDeriv g)))

/-- The formula for the correction of a vector field in the residue central extension. -/
theorem extensionVectorFieldCorrection_def (r : R) (h : R⸨X⸩) (g : Γ) :
    ρ.extensionVectorFieldCorrection hΦ hΦs r h g =
      ofProd c (-(h • ρ.logDeriv g), (TrivialLieModule.equiv R C R).symm
        (r * residueProductPairing R L Φ (ρ.logDeriv g) (h • ρ.logDeriv g))) :=
  (rfl)

/-- The correction in the residue central extension vanishes at the identity. -/
@[simp]
theorem extensionVectorFieldCorrection_one (r : R) (h : R⸨X⸩) :
    ρ.extensionVectorFieldCorrection hΦ hΦs r h 1 = 0 :=
  (ofProd c).symm.injective (by simp [extensionVectorFieldCorrection_def])

/-- The correction of the zero vector field in the residue central extension vanishes. -/
@[simp]
theorem extensionVectorFieldCorrection_zero (r : R) (g : Γ) :
    ρ.extensionVectorFieldCorrection hΦ hΦs r 0 g = 0 :=
  (ofProd c).symm.injective (by simp [extensionVectorFieldCorrection_def])

/-- The correction in the residue central extension is additive in the vector field. -/
theorem extensionVectorFieldCorrection_add (r : R) (h h' : R⸨X⸩) (g : Γ) :
    ρ.extensionVectorFieldCorrection hΦ hΦs r (h + h') g =
      ρ.extensionVectorFieldCorrection hΦ hΦs r h g +
        ρ.extensionVectorFieldCorrection hΦ hΦs r h' g :=
  (ofProd c).symm.injective <| by
    simp [extensionVectorFieldCorrection_def, add_smul, mul_add, add_comm]

/-- The correction in the residue central extension is homogeneous in the vector field. -/
theorem extensionVectorFieldCorrection_smul (r s : R) (h : R⸨X⸩) (g : Γ) :
    ρ.extensionVectorFieldCorrection hΦ hΦs r (s • h) g =
      s • ρ.extensionVectorFieldCorrection hΦ hΦs r h g := by
  refine (ofProd c).symm.injective (Prod.ext ?_ ?_)
  · simp [extensionVectorFieldCorrection_def]
  · apply (TrivialLieModule.equiv R C R).injective
    simp [extensionVectorFieldCorrection_def, mul_left_comm]

/-- **The corrections of the vector fields `tᵐ d/dt` in the residue central extension tend to zero**
as `m → ∞`. -/
theorem tendsto_extensionVectorFieldCorrection_single (r : R) (g : Γ) :
    Tendsto (fun m : ℤ ↦ ρ.extensionVectorFieldCorrection hΦ hΦs r (HahnSeries.single m 1) g) atTop
      (𝓝 0) := by
  have h := tendsto_single_smul_zero (ρ.logDeriv g)
  have h' := ((ofTwoCocycle.inl c).continuous.tendsto 0).comp (by simpa using h.neg)
  rw [map_zero] at h'
  refine h'.congr' ?_
  filter_upwards [h.eventually (residueProductPairing_eventually_eq_zero ρ g)] with m hm
  rw [extensionVectorFieldCorrection_def, hm, mul_zero, map_zero, Function.comp_apply,
    ofTwoCocycle.inl_apply]

/-- **The correction in the residue central extension at a first-order element.** If the logarithmic
derivative of `g` is `e x′`, for a scalar `e` of square zero and a current `x`, then the correction
at `g` is `-e δ_h x`. -/
theorem extensionVectorFieldCorrection_of_logDeriv_eq_smul {e : R} (he : e * e = 0) (r : R)
    (h : R⸨X⸩) {g : Γ} {x : C} (hg : ρ.logDeriv g = e • vectorFieldDerivation R L 1 x) :
    ρ.extensionVectorFieldCorrection hΦ hΦs r h g =
      -(e • vectorFieldExtensionDerivation Φ hΦ hΦs h (ofProd c (x, 0))) := by
  rw [extensionVectorFieldCorrection_def, hg, smul_comm h e, ← vectorFieldDerivation_mul, mul_one]
  have he' (b : R) : r * (e * (e * b)) = 0 := by rw [← mul_assoc e, he, zero_mul, mul_zero]
  rw [eq_neg_iff_add_eq_zero, vectorFieldExtensionDerivation_ofProd, ← of_smul, ← of_add]
  exact (congrArg (ofProd c) (by simp [he'])).trans (of_zero c)

variable {ρ hΦ hΦs}

/-- **Conjugating a vector field on the residue central extension by a Maurer–Cartan action.** If
`φ g` commutes with multiplication by `h`, then `g ∘ δ_h ∘ g⁻¹ = δ_h + ad (w g)` for the derivation
`δ_h` of `ĝ` defined by `h d/dt` and `w g = -h θ g + r B(θ g, h θ g) K`, for every scalar `r`. -/
theorem lift_vectorFieldExtensionDerivation {h : R⸨X⸩} {g : Γ}
    (hh : ∀ u, ρ.toMonoidHom g (h • u) = h • ρ.toMonoidHom g u) (r : R) (x : E) :
    ρ.lift hΦ hΦs g (vectorFieldExtensionDerivation Φ hΦ hΦs h x) =
      vectorFieldExtensionDerivation Φ hΦ hΦs h (ρ.lift hΦ hΦs g x) +
        ⁅ρ.extensionVectorFieldCorrection hΦ hΦs r h g, ρ.lift hΦ hΦs g x⁆ := by
  rw [lift_apply, extensionVectorFieldCorrection_def]
  exact maurerCartanLiftEquiv_vectorFieldExtensionDerivation hΦ hΦs _ hh _ x

/-- **The product law for the correction in the residue central extension.** Suppose that
`2 r Φ = Φ`, for instance `r = 1 / 2` if `2` is invertible, and that `φ g (h θ g') = h φ g (θ g')`,
for instance because `φ g` commutes with multiplication by `h`. Then the elements
`w g = -h θ g + r B(θ g, h θ g) K` satisfy `w (g g') = w g + g · w g'`. -/
theorem extensionVectorFieldCorrection_mul {r : R} (hr : (2 * r) • Φ = Φ) {h : R⸨X⸩} {g g' : Γ}
    (hh : ρ.toMonoidHom g (h • ρ.logDeriv g') = h • ρ.toMonoidHom g (ρ.logDeriv g')) :
    ρ.extensionVectorFieldCorrection hΦ hΦs r h (g * g') =
      ρ.extensionVectorFieldCorrection hΦ hΦs r h g +
        ρ.lift hΦ hΦs g (ρ.extensionVectorFieldCorrection hΦ hΦs r h g') := by
  have hB (u v : C) : residueProductPairing R L Φ u v =
      2 * r * residueProductPairing R L Φ u v := by
    simpa using congrArg (fun Ψ ↦ residueProductPairing R L Ψ u v) hr.symm
  rw [extensionVectorFieldCorrection_def, extensionVectorFieldCorrection_def,
    extensionVectorFieldCorrection_def, lift_ofProd, ← of_add,
    residueProductPairing_logDeriv_mul_smul hΦs hh]
  congr 1
  ext
  · simp [ρ.logDeriv_mul, hh, add_comm]
  · apply (TrivialLieModule.equiv R C R).injective
    simp only [Prod.snd_add, map_neg, map_add, neg_neg, LinearEquiv.apply_symm_apply]
    linear_combination -hB (ρ.logDeriv g) (ρ.toMonoidHom g (h • ρ.logDeriv g'))

end Extension

/-! ### The correction in the completed enveloping algebra -/

/-- **The correction of the vector field `h d/dt`** under a Maurer–Cartan action `(φ, θ)`: the
element `r B(θ g, h θ g) - ι(h θ g)` of the completed enveloping algebra. -/
def vectorFieldCorrection (r : R) (h : R⸨X⸩) (g : Γ) : Û :=
  algebraMap R _ (r * residueProductPairing R L Φ (ρ.logDeriv g) (h • ρ.logDeriv g)) -
    i (envelopingι c a (h • ρ.logDeriv g))

/-- The formula for the correction of a vector field. -/
theorem vectorFieldCorrection_def (r : R) (h : R⸨X⸩) (g : Γ) :
    ρ.vectorFieldCorrection hΦ hΦs a r h g =
      algebraMap R _ (r * residueProductPairing R L Φ (ρ.logDeriv g) (h • ρ.logDeriv g)) -
        i (envelopingι c a (h • ρ.logDeriv g)) :=
  (rfl)

/-- The correction `-h θ g + s B(θ g, h θ g) K` of a vector field in the residue central extension
has image the correction `a s B(θ g, h θ g) - ι(h θ g)` in the completed enveloping algebra, since
`K` has image `a`. -/
theorem toCompletedEnveloping_ι_extensionVectorFieldCorrection (s : R) (h : R⸨X⸩) (g : Γ) :
    toCompletedEnveloping Φ hΦ hΦs a
        (CentralQuotient.ι _ a (ρ.extensionVectorFieldCorrection hΦ hΦs s h g)) =
      ρ.vectorFieldCorrection hΦ hΦs a (a * s) h g := by
  rw [extensionVectorFieldCorrection_def, ofTwoCocycle.ι_ofProd, vectorFieldCorrection_def,
    map_add, AlgHom.commutes, map_neg, map_neg, LinearEquiv.apply_symm_apply, mul_assoc]
  abel

/-- The correction vanishes at the identity. -/
@[simp]
theorem vectorFieldCorrection_one (r : R) (h : R⸨X⸩) :
    ρ.vectorFieldCorrection hΦ hΦs a r h 1 = 0 := by
  simp [vectorFieldCorrection_def]

/-- The correction of the zero vector field vanishes. -/
@[simp]
theorem vectorFieldCorrection_zero (r : R) (g : Γ) :
    ρ.vectorFieldCorrection hΦ hΦs a r 0 g = 0 := by
  simp [vectorFieldCorrection_def]

/-- The correction is additive in the vector field. -/
theorem vectorFieldCorrection_add (r : R) (h h' : R⸨X⸩) (g : Γ) :
    ρ.vectorFieldCorrection hΦ hΦs a r (h + h') g =
      ρ.vectorFieldCorrection hΦ hΦs a r h g + ρ.vectorFieldCorrection hΦ hΦs a r h' g := by
  simp only [vectorFieldCorrection_def, add_smul, map_add, mul_add]
  abel

/-- The correction is homogeneous in the vector field. -/
theorem vectorFieldCorrection_smul (r s : R) (h : R⸨X⸩) (g : Γ) :
    ρ.vectorFieldCorrection hΦ hΦs a r (s • h) g = s • ρ.vectorFieldCorrection hΦ hΦs a r h g := by
  rw [vectorFieldCorrection_def, vectorFieldCorrection_def, smul_assoc,
    map_smul _ s, map_smul _ s, map_smul _ s, smul_eq_mul, mul_left_comm, map_mul,
    ← Algebra.smul_def, smul_sub]

/-- **The corrections of the vector fields `tᵐ d/dt` tend to zero** as `m → ∞`. -/
theorem tendsto_vectorFieldCorrection_single (r : R) (g : Γ) :
    Tendsto (fun m : ℤ ↦ ρ.vectorFieldCorrection hΦ hΦs a r (HahnSeries.single m 1) g) atTop
      (𝓝 0) := by
  have h := tendsto_single_smul_zero (ρ.logDeriv g)
  refine (hasBasis_nhds_zero_completedOrderLeftIdeal Φ hΦ hΦs a).tendsto_right_iff.2 fun n _ ↦ ?_
  filter_upwards [h.eventually (residueProductPairing_eventually_eq_zero ρ g),
    h.eventually (orderSubmodule_mem_nhds_zero R L n)] with m hm hn
  rw [vectorFieldCorrection_def, hm, mul_zero, map_zero, zero_sub, SetLike.mem_coe, neg_mem_iff,
    toCompletedEnveloping_mem_completedOrderLeftIdeal_iff]
  exact envelopingι_mem_orderLeftIdeal hn

/-- **The correction of a vector field at a first-order element.** If the logarithmic derivative of
`g` is `e x′`, for a scalar `e` of square zero and a current `x`, then the correction at `g` is
`-e D_h (ι x)`. -/
theorem vectorFieldCorrection_of_logDeriv_eq_smul {e : R} (he : e * e = 0) (r : R) (h : R⸨X⸩)
    {g : Γ} {x : C} (hg : ρ.logDeriv g = e • vectorFieldDerivation R L 1 x) :
    ρ.vectorFieldCorrection hΦ hΦs a r h g = -(e • D[h] (i (envelopingι c a x))) := by
  rw [vectorFieldCorrection_def, hg, smul_comm h e, ← vectorFieldDerivation_mul, mul_one,
    vectorFieldCompletedEnvelopingDerivation_envelopingι]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, he, zero_smul, mul_zero, map_zero, zero_sub]

variable {ρ hΦ hΦs a}

/-- The conjugation formula on the image of a current. -/
private theorem completedEnvelopingAut_vectorFieldCompletedEnvelopingDerivation_envelopingι
    {h : R⸨X⸩} {g : Γ} (hh : ∀ u, ρ.toMonoidHom g (h • u) = h • ρ.toMonoidHom g u) (r : R) (u : C) :
    ρ.completedEnvelopingAut hΦ hΦs a g (D[h] (i (envelopingι c a u))) =
      D[h] (ρ.completedEnvelopingAut hΦ hΦs a g (i (envelopingι c a u))) +
        ⁅ρ.vectorFieldCorrection hΦ hΦs a r h g,
          ρ.completedEnvelopingAut hΦ hΦs a g (i (envelopingι c a u))⁆ := by
  -- This is the image of the conjugation formula on `ĝ` under the map `ĝ → U → Û`.
  have hg (x : ofTwoCocycle c) :
      ρ.completedEnvelopingAut hΦ hΦs a g (i (CentralQuotient.ι _ a x)) =
        i (CentralQuotient.ι _ a (ρ.lift hΦ hΦs g x)) := by
    rw [completedEnvelopingAut_toCompletedEnveloping, envelopingAut_ι]
  have hb (x y : ofTwoCocycle c) : i (CentralQuotient.ι _ a ⁅x, y⁆) =
      ⁅i (CentralQuotient.ι _ a x), i (CentralQuotient.ι _ a y)⁆ := by
    simp only [LieHom.map_lie, Ring.lie_def, map_sub, map_mul]
  -- The scalar parts of the corrections do not change the bracket.
  have hs (s : R) (x : Û) : ⁅algebraMap R Û s, x⁆ = 0 := by
    rw [← lie_skew, IsDerivationAction.lie_algebraMap, neg_zero]
  have hr (y : Û) : ⁅ρ.vectorFieldCorrection hΦ hΦs a r h g, y⁆ =
      ⁅i (CentralQuotient.ι _ a (ρ.extensionVectorFieldCorrection hΦ hΦs 0 h g)), y⁆ := by
    simp only [toCompletedEnveloping_ι_extensionVectorFieldCorrection, vectorFieldCorrection_def,
      sub_lie, hs]
  simp only [ofTwoCocycle.envelopingι_apply, vectorFieldCompletedEnvelopingDerivation_ι, hg, hr]
  rw [lift_vectorFieldExtensionDerivation hh 0, map_add, map_add, hb]

/-- **Conjugating a vector field by a Maurer–Cartan action.** If `φ g` commutes with multiplication
by the Laurent series `h`, then `g ∘ D_h ∘ g⁻¹ = D_h + ad (b g)` for the derivation `D_h` of `Û`
defined by `h d/dt` and `b g = r B(θ g, h θ g) - ι(h θ g)`, for every scalar `r`. -/
theorem completedEnvelopingAut_vectorFieldCompletedEnvelopingDerivation {h : R⸨X⸩} {g : Γ}
    (hh : ∀ u, ρ.toMonoidHom g (h • u) = h • ρ.toMonoidHom g u) (r : R) (x : Û) :
    ρ.completedEnvelopingAut hΦ hΦs a g (D[h] x) =
      D[h] (ρ.completedEnvelopingAut hΦ hΦs a g x) +
        ⁅ρ.vectorFieldCorrection hΦ hΦs a r h g, ρ.completedEnvelopingAut hΦ hΦs a g x⁆ := by
  have hD := continuous_vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h
  -- Both sides are `g` applied to a continuous derivation, so it suffices to treat currents.
  have key : vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h =
      (derivationLieAlgebraCongr (ρ.completedEnvelopingAut hΦ hΦs a g).toLinearEquiv
        (fun x y ↦ by simp)).symm (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h +
          innerDerivation R (ρ.vectorFieldCorrection hΦ hΦs a r h g)) := by
    refine derivationLieAlgebra_ext_single Φ hΦ hΦs a hD ?_ fun m y ↦ ?_
    · refine ((ρ.continuous_completedEnvelopingAut_symm hΦ hΦs a g).comp ((hD.add
        (f := D[h]) (g := fun z ↦ ⁅ρ.vectorFieldCorrection hΦ hΦs a r h g, z⁆) ?_).comp
          (ρ.continuous_completedEnvelopingAut hΦ hΦs a g))).congr fun z ↦ by simp
      simp only [Ring.lie_def]
      fun_prop
    · rw [derivationLieAlgebraCongr_symm_apply]
      refine (AlgEquiv.symm_apply_eq _).2 ?_ |>.symm
      simpa only [AlgEquiv.coe_toLinearEquiv, AddMemClass.coe_add, LinearMap.add_apply,
        coe_innerDerivation, LieAlgebra.ad_apply] using
          (completedEnvelopingAut_vectorFieldCompletedEnvelopingDerivation_envelopingι hh r _).symm
  have := congrArg (fun E : derivationLieAlgebra R Û ↦
    ρ.completedEnvelopingAut hΦ hΦs a g ((E : Module.End R Û) x)) key
  simpa using this

/-- **The product law for the correction of a vector field.** Suppose that `2 r Φ = a Φ`, for
instance `r = a / 2` if `2` is invertible, and that `φ g (h θ g') = h φ g (θ g')`, for instance
because `φ g` commutes with multiplication by `h`. Then the elements
`b g = r B(θ g, h θ g) - ι(h θ g)` satisfy `b (g g') = b g + g · b g'`. -/
theorem vectorFieldCorrection_mul {r : R} (hr : (2 * r) • Φ = a • Φ) {h : R⸨X⸩} {g g' : Γ}
    (hh : ρ.toMonoidHom g (h • ρ.logDeriv g') = h • ρ.toMonoidHom g (ρ.logDeriv g')) :
    ρ.vectorFieldCorrection hΦ hΦs a r h (g * g') =
      ρ.vectorFieldCorrection hΦ hΦs a r h g +
        ρ.completedEnvelopingAut hΦ hΦs a g (ρ.vectorFieldCorrection hΦ hΦs a r h g') := by
  have hB (u v : C) : a * residueProductPairing R L Φ u v =
      2 * r * residueProductPairing R L Φ u v := by
    simpa using congrArg (fun Ψ ↦ residueProductPairing R L Ψ u v) hr.symm
  have hq := residueProductPairing_logDeriv_mul_smul hΦs hh
  rw [vectorFieldCorrection_def, hq]
  simp only [vectorFieldCorrection_def, ρ.logDeriv_mul, smul_add, map_add, map_sub,
    completedEnvelopingAut_envelopingι, hh, AlgEquiv.commutes, hB, mul_add, ← mul_assoc,
    mul_comm r 2]
  abel

/-- **The explicit inner correction of a vector field.** Let a monoid `M` act through `Γ`, by
automorphisms `φ g` of the currents which commute with multiplication by `h`, and let
`2 r Φ = a Φ`. Then the elements `b g = r B(θ g, h θ g) - ι(h θ g)` satisfy
`g ∘ D_h ∘ g⁻¹ = D_h + ad (b g)` and `b (g g') = b g + g · b g'`. -/
theorem isInnerCorrection_vectorFieldCompletedEnvelopingDerivation {r : R}
    (hr : (2 * r) • Φ = a • Φ) {M : Type*} [Monoid M] (f : M →* Γ) {h : R⸨X⸩}
    (hh : ∀ g u, ρ.toMonoidHom (f g) (h • u) = h • ρ.toMonoidHom (f g) u) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
        ((ρ.completedEnvelopingAut hΦ hΦs a).comp f))
      (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h)
      fun g ↦ ρ.vectorFieldCorrection hΦ hΦs a r h (f g) :=
  .of_apply_mul
    (fun g x ↦ by
      simpa using completedEnvelopingAut_vectorFieldCompletedEnvelopingDerivation (hh g) r x)
    fun g g' ↦ by simpa using vectorFieldCorrection_mul hr (hh g _)

end TauCeti.CurrentAlgebra.MaurerCartanAction
