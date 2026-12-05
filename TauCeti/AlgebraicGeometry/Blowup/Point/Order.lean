/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ReesAlgebra
import TauCeti.RingTheory.Ideal.AffineBlowup.StrictTransform
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

/-!
# Exceptional multiplicities of total transforms under point blowups

Let `p` be a closed point of a scheme `X` whose local ring is regular of positive dimension,
let `π : Bl_p X ⟶ X` be the blowup of the reduced point `p`, and let `E` be its exceptional
divisor. For every ideal sheaf `J` on `X`, the total transform `J 𝒪_{Bl_p X}` is contained in
`E ^ n` exactly when `J` has order at least `n` at `p`
(`IdealSheafData.comap_blowupToBase_le_exceptional_pow_iff`). Consequently the total transform
factors as `E ^ m` times a residual ideal, where `m` is the order of `J` at `p`, and when `m` is
finite the residual ideal is not contained in `E`.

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
* `IdealSheafData.comap_blowupToBase_eq_colon_mul_exceptional_pow`: the total transform is the
  residual ideal times the exceptional power of the order.
* `IdealSheafData.colon_exceptional_pow_stalkOrder_not_le_exceptional`: for finite order, the
  residual ideal is not contained in the exceptional divisor.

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
  let c := affineBlowupι (Localization.Away a) ha ≫ I.blowupChart hU
  let ψ := CommRingCat.ofHom (algebraMap Γ(X, U) B)
  have hc : c ≫ I.blowupToBase = Spec.map ψ ≫ hU.fromSpec := by
    dsimp only [c, ψ]
    rw [Category.assoc, blowupChart_blowupToBase, toSpecCoeff_reesAlgebra]
    simp only [Category.assoc]
    exact affineBlowupι_toSpecZero_assoc (Localization.Away a) ha hU.fromSpec
  have hh := comap_mono c h
  dsimp only at hh
  rw [← comap_pow, ← comap_comp, ← comap_comp, hc] at hh
  have hmap := (comap_SpecMap_fromSpec_le_iff hU ψ).mp hh
  rw [ideal_pow, Pi.pow_apply, CommRingCat.hom_ofHom, Ideal.map_pow,
    Ideal.map_algebraMap_affineBlowup ha, Ideal.span_singleton_pow] at hmap
  intro f hf
  exact (Ideal.pow_dvd_algebraMap_affineBlowup_iff ha ha₂ haReg n f).mp
    (Ideal.mem_span_singleton.mp (hmap (Ideal.mem_map_of_mem _ hf)))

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
  have hψ (K : X.IdealSheafData) : (K.comap ψ).ideal V = (K.stalkIdeal p).map e.toRingHom := by
    rw [RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom, Iso.symm_hom]
    exact K.ideal_comap_fromSpecStalk_top p
  have : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv e
  have hm : maximalIdeal (X.presheaf.stalk p) = (maximalIdeal A).comap e := by
    rw [← map_ringEquiv_maximalIdeal e, Ideal.comap_map_of_bijective _ e.bijective]
  have hI' : (I.comap ψ).ideal V = maximalIdeal A :=
    (hψ I).trans (hI.symm ▸ map_ringEquiv_maximalIdeal e)
  -- Pull the containment back to the blowup of the local spectrum `Spec 𝒪_{X,p}`.
  have h' : (J.comap ψ).comap (I.comap ψ).blowupToBase ≤
      ((I.comap ψ).comap (I.comap ψ).blowupToBase) ^ n := by
    have := comap_mono (I.blowupMap ψ) h
    dsimp only at this
    rwa [comap_pow, comap_comap_blowupMap, ← comap_comp, blowupMap_blowupToBase,
      comap_comp] at this
  -- An element of a minimal generating set of the maximal ideal has order one.
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal A).fg_of_isNoetherianRing
  obtain ⟨a, has⟩ : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    apply hp₀
    rw [hm, ← hspan, Finset.coe_empty, Submodule.span_empty, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp e.injective
  have ha : a ∈ maximalIdeal A := hspan ▸ Ideal.subset_span has
  have ha₂ : a ∉ maximalIdeal A ^ 2 :=
    TauCeti.IsLocalRing.notMem_sq_of_mem_of_span_eq_maximalIdeal hspan hcard has
  have haReg : IsLeftRegular a := (IsRegular.of_ne_zero (a := a) fun h ↦ ha₂ (by
    rw [h]
    exact Ideal.zero_mem _)).left
  have : NoZeroDivisors ((I.comap ψ).ideal V).AssociatedGraded :=
    hI'.symm ▸ (inferInstance : NoZeroDivisors (maximalIdeal A).AssociatedGraded)
  have hle := ideal_le_pow_of_comap_blowupToBase_le_pow V.property (hI' ▸ ha) (hI' ▸ ha₂) haReg h'
  rw [hψ, hI'] at hle
  rw [natCast_le_stalkOrder_iff, hm, ← Ideal.comap_pow_of_ringEquiv]
  exact Ideal.map_le_iff_le_comap.mp hle

variable (p : X)

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)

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
  refine comap_mono _ ?_
  rwa [ker_fromSpecResidueField_eq_vanishingIdeal, le_vanishingIdeal_closure_singleton_pow_iff hp,
    ← natCast_le_stalkOrder_iff]

/-- On the blowup of a closed point `p`, the total transform of an ideal sheaf `J` is the
residual ideal times the power of the exceptional divisor given by the order of `J` at `p`.
When this order is infinite, the exponent is zero. -/
theorem comap_blowupToBase_eq_colon_mul_exceptional_pow (hp : IsClosed ({p} : Set X))
    (J : X.IdealSheafData) :
    J.comap (Iₚ).blowupToBase =
      (J.comap (Iₚ).blowupToBase).colon (((Iₚ).comap (Iₚ).blowupToBase) ^ (J.stalkOrder p).toNat) *
        ((Iₚ).comap (Iₚ).blowupToBase) ^ (J.stalkOrder p).toNat := by
  apply eq_colon_mul _ _
    (TauCeti.isEffectiveCartier_pow (isEffectiveCartier_comap_blowupToBase _) _).locallyPrincipal
  rw [← comap_pow]
  refine comap_mono _ ?_
  rw [ker_fromSpecResidueField_eq_vanishingIdeal, le_vanishingIdeal_closure_singleton_pow_iff hp,
    ← natCast_le_stalkOrder_iff]
  exact ENat.natCast_toNat_le_self _

/-- On the blowup of a closed point `p` whose local ring is regular of positive dimension, if an
ideal sheaf `J` has finite order at `p`, then after removing the exceptional power of that order
from the total transform of `J`, the residual ideal is not contained in the exceptional
divisor. -/
theorem colon_exceptional_pow_stalkOrder_not_le_exceptional
    [IsRegularLocalRing (X.presheaf.stalk p)] (hp : IsClosed ({p} : Set X))
    (hp₀ : maximalIdeal (X.presheaf.stalk p) ≠ ⊥) {J : X.IdealSheafData}
    (hJ : J.stalkOrder p ≠ ⊤) :
    ¬ (J.comap (Iₚ).blowupToBase).colon
        (((Iₚ).comap (Iₚ).blowupToBase) ^ (J.stalkOrder p).toNat) ≤
      (Iₚ).comap (Iₚ).blowupToBase := by
  intro hle
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hJ
  rw [← hm, ENat.toNat_natCast] at hle
  have hsucc : J.comap (Iₚ).blowupToBase ≤ ((Iₚ).comap (Iₚ).blowupToBase) ^ (m + 1) := by
    have hfac := comap_blowupToBase_eq_colon_mul_exceptional_pow p hp J
    rw [← hm, ENat.toNat_natCast] at hfac
    rw [hfac, pow_succ']
    intro U
    simpa only [ideal_mul, Pi.mul_apply] using Ideal.mul_mono (hle U) le_rfl
  have h := (comap_blowupToBase_le_exceptional_pow_iff p hp hp₀ J _).mp hsucc
  rw [← hm, Nat.cast_le] at h
  omega

end AlgebraicGeometry.Scheme.IdealSheafData
