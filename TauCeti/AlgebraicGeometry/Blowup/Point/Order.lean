/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Blowup.Colon
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.RingTheory.Ideal.AffineBlowup.StrictTransform
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Exceptional multiplicities of total transforms under point blowups

Let `p` be a closed point of a scheme `X` whose local ring is regular of positive dimension,
let `π : Bl_p X ⟶ X` be the blowup of the reduced point `p`, and let `E` be its exceptional
divisor. For every ideal sheaf `J` on `X`, the total transform `J 𝒪_{Bl_p X}` is contained in
`E ^ n` exactly when `J` has order at least `n` at `p`
(`IdealSheafData.comap_blowupToBase_le_exceptional_pow_iff`). Consequently, when the order `m`
of `J` at `p` is finite, the total transform factors as `E ^ m` times the transform
`IdealSheafData.blowupTransform`, and this transform is not contained in `E`.

The containment `J 𝒪 ⊆ E ^ n` is detected on the blowup of the local spectrum of `p`, on the
affine chart of an element of the maximal ideal outside its square. There an element is
divisible by the `n`th power of the exceptional parameter exactly when it lies in the `n`th
power of the maximal ideal, because the associated graded ring of a regular local ring is a
domain.

This controls the exceptional part of a total transform by the order at the center, as needed
when ideals on regular surfaces are made invertible by successively blowing up closed points.

## Main results

* `IdealSheafData.ideal_le_pow_of_comap_blowupToBase_le_pow`: on an affine open with an order-one
  nonzerodivisor of the center, containment of a total transform in an exceptional power
  forces containment in the corresponding power of the center.
* `IdealSheafData.comap_blowupToBase_le_exceptional_pow_iff`: the largest exceptional power
  containing a total transform is the order at the center.
* `IdealSheafData.blowupTransform_stalkOrder_not_le_exceptional`: for finite order, the transform
  of order equal to the order at the point is not contained in the exceptional divisor.

## References

* P. Hacking, *583C Lecture notes*, Proposition 7.3.

This adapts
[QPainleve, Blowup/Order](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Order.lean)
and the first theorem of
[QPainleve, Blowup/Exceptional/Multiplicity](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Exceptional/Multiplicity.lean)
(Apache-2.0), replacing the dimension-two regular-pair argument by the blowup of the local
spectrum, which removes the dimension and integrality hypotheses.
-/

public section

open CategoryTheory TopologicalSpace IsLocalRing
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- On an affine open `U` carrying an order-one nonzerodivisor `a` of the center `I` whose
associated graded ring has no zero divisors, if the total transform of `J` is contained in the
`n`th power of the exceptional divisor, then `J(U) ⊆ I(U) ^ n`. -/
theorem ideal_le_pow_of_comap_blowupToBase_le_pow {I J : X.IdealSheafData} {U : X.Opens}
    (hU : IsAffineOpen U) {a : Γ(X, U)} [NoZeroDivisors (I.ideal ⟨U, hU⟩).AssociatedGraded]
    (ha : a ∈ I.ideal ⟨U, hU⟩) (ha₂ : a ∉ I.ideal ⟨U, hU⟩ ^ 2) (haReg : IsLeftRegular a)
    {n : ℕ} (h : J.comap I.blowupToBase ≤ (I.comap I.blowupToBase) ^ n) :
    J.ideal ⟨U, hU⟩ ≤ I.ideal ⟨U, hU⟩ ^ n := by
  let B := (I.ideal ⟨U, hU⟩).affineBlowup a (Localization.Away a)
  let e := (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv
  -- Restrict to the chart and read the containment on its global sections.
  have hchart := comap_mono (affineBlowupι (Localization.Away a) ha ≫ I.blowupChart hU) h
  simp only [comap_pow, comap_affineBlowupι_blowupChart hU _ ha,
    ← equivOfIsAffine_symm_apply, ← map_pow, map_le_map_iff] at hchart
  -- Transport the two ideals from the global sections to the chart ring `B`.
  have hle : (J.ideal ⟨U, hU⟩).map (algebraMap Γ(X, U) B) ≤
      ((I.ideal ⟨U, hU⟩).map (algebraMap Γ(X, U) B)) ^ n := by
    apply e.idealComapOrderIso.symm.le_iff_le.mp
    have he : (e : B →+* Γ(Spec (.of B), ⊤)) = (Scheme.ΓSpecIso (.of B)).inv.hom :=
      Iso.commRingCatIsoToRingEquiv_toRingHom _
    simpa only [RingEquiv.idealComapOrderIso_symm_apply, he,
      Ideal.map_pow] using hchart
  rw [Ideal.map_algebraMap_affineBlowup (S := Localization.Away a) ha,
    Ideal.span_singleton_pow] at hle
  intro f hf
  exact (Ideal.pow_dvd_algebraMap_affineBlowup_iff ha ha₂ haReg n f).mp
    (Ideal.mem_span_singleton.mp (hle (Ideal.mem_map_of_mem _ hf)))

/-- Let `I` be an ideal sheaf whose stalk at `p` is the maximal ideal of a regular local ring of
positive dimension. If the total transform of `J` in the blowup of `I` is contained in the `n`th
power of the exceptional divisor, then `J` has order at least `n` at `p`. -/
theorem natCast_le_stalkOrder_of_comap_blowupToBase_le_pow {I J : X.IdealSheafData} {p : X}
    [IsRegularLocalRing (X.presheaf.stalk p)] (hp₀ : maximalIdeal (X.presheaf.stalk p) ≠ ⊥)
    (hI : I.stalkIdeal p = maximalIdeal (X.presheaf.stalk p)) {n : ℕ}
    (h : J.comap I.blowupToBase ≤ (I.comap I.blowupToBase) ^ n) :
    (n : ℕ∞) ≤ J.stalkOrder p := by
  let ψ := X.fromSpecStalk p
  let e := (Scheme.ΓSpecIso (X.presheaf.stalk p)).symm.commRingCatIsoToRingEquiv
  let A := Γ(Spec (X.presheaf.stalk p), ⊤)
  let V : (Spec (X.presheaf.stalk p)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hψ (K : X.IdealSheafData) : (K.comap ψ).ideal V = (K.stalkIdeal p).map e :=
    K.ideal_comap_fromSpecStalk_top p
  have : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv e
  have hI' : (I.comap ψ).ideal V = maximalIdeal A := by
    rw [hψ, hI, map_ringEquiv_maximalIdeal]
  -- Pull the containment back to the blowup of the local spectrum `Spec 𝒪_{X,p}`.
  have h' : (J.comap ψ).comap (I.comap ψ).blowupToBase ≤
      ((I.comap ψ).comap (I.comap ψ).blowupToBase) ^ n := by
    have := comap_mono (I.blowupMap ψ) h
    dsimp only at this
    rwa [comap_pow, comap_comap_blowupMap, comap_comap_blowupMap] at this
  -- An element of the maximal ideal outside its square has order one.
  have hfield : ¬ IsField A := by
    rw [isField_iff_maximalIdeal_eq, ← map_ringEquiv_maximalIdeal e,
      Ideal.map_eq_bot_iff_of_injective (f := RingHomClass.toRingHom e) e.injective]
    exact hp₀
  obtain ⟨a, ha, ha₂⟩ := exists_mem_notMem_of_lt ((maximalIdeal_sq_lt_maximalIdeal A).mpr hfield)
  have haReg : IsLeftRegular a := (IsRegular.of_ne_zero (a := a) fun h ↦ ha₂ (by
    rw [h]
    exact Ideal.zero_mem _)).left
  have : NoZeroDivisors ((I.comap ψ).ideal V).AssociatedGraded :=
    hI'.symm ▸ (inferInstance : NoZeroDivisors (maximalIdeal A).AssociatedGraded)
  have hle := ideal_le_pow_of_comap_blowupToBase_le_pow V.property (hI' ▸ ha) (hI' ▸ ha₂) haReg h'
  rwa [hI', ← Ideal.natCast_le_localOrder_iff, hψ, Ideal.localOrder_map_equiv,
    ← stalkOrder_def] at hle

variable (p : X)

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)

/-- At a closed point `p`, an ideal sheaf of order at least `n` at `p` lies in the `n`th power of
the ideal sheaf of `p`. -/
theorem le_ker_fromSpecResidueField_pow_of_natCast_le_stalkOrder
    (hp : IsClosed ({p} : Set X)) {J : X.IdealSheafData} {n : ℕ}
    (h : (n : ℕ∞) ≤ J.stalkOrder p) : J ≤ (Iₚ) ^ n := by
  rwa [ker_fromSpecResidueField_eq_vanishingIdeal, le_vanishingIdeal_closure_singleton_pow_iff hp,
    ← natCast_le_stalkOrder_iff]

/-- **Exceptional multiplicity of a total transform.** On the blowup of a closed point `p` whose
local ring is regular of positive dimension, the total transform of an ideal sheaf `J` is
contained in the `n`th power of the exceptional divisor exactly when `J` has order at least `n`
at `p`. -/
theorem comap_blowupToBase_le_exceptional_pow_iff [IsRegularLocalRing (X.presheaf.stalk p)]
    (hp : IsClosed ({p} : Set X)) (hp₀ : maximalIdeal (X.presheaf.stalk p) ≠ ⊥)
    (J : X.IdealSheafData) (n : ℕ) :
    J.comap (Iₚ).blowupToBase ≤ ((Iₚ).comap (Iₚ).blowupToBase) ^ n ↔
      (n : ℕ∞) ≤ J.stalkOrder p := by
  refine ⟨natCast_le_stalkOrder_of_comap_blowupToBase_le_pow hp₀
    (X.stalkIdeal_ker_fromSpecResidueField p), fun h ↦ ?_⟩
  rw [← comap_pow]
  exact comap_mono _ (le_ker_fromSpecResidueField_pow_of_natCast_le_stalkOrder p hp h)

/-- On the blowup of a closed point `p` whose local ring is regular of positive dimension, let
`J` be an ideal sheaf of finite order `m` at `p`. The total transform of `J` is the `m`th power of
the exceptional divisor times the transform of order `m` of `J`
(`comap_blowupToBase_eq_pow_mul_blowupTransform`), and this transform is not contained in the
exceptional divisor. -/
theorem blowupTransform_stalkOrder_not_le_exceptional
    [IsRegularLocalRing (X.presheaf.stalk p)] (hp : IsClosed ({p} : Set X))
    (hp₀ : maximalIdeal (X.presheaf.stalk p) ≠ ⊥) {J : X.IdealSheafData}
    (hJ : J.stalkOrder p ≠ ⊤) :
    ¬ (Iₚ).blowupTransform J (J.stalkOrder p).toNat ≤ (Iₚ).comap (Iₚ).blowupToBase := by
  intro hle
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hJ
  rw [← hm, ENat.toNat_natCast] at hle
  have hsucc : J.comap (Iₚ).blowupToBase ≤ ((Iₚ).comap (Iₚ).blowupToBase) ^ (m + 1) := by
    rw [comap_blowupToBase_eq_pow_mul_blowupTransform
      (le_ker_fromSpecResidueField_pow_of_natCast_le_stalkOrder p hp hm.le), mul_comm, pow_succ']
    exact (gc_mul_colon _).monotone_l hle
  have h := (comap_blowupToBase_le_exceptional_pow_iff p hp hp₀ J _).mp hsucc
  rw [← hm, Nat.cast_le] at h
  omega

end AlgebraicGeometry.Scheme.IdealSheafData
