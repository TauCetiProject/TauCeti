/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Local
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Units
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.RingTheory.Localization.Away.FractionRing

/-!
# Local fppf cohomology of the multiplicative group in dimension one

Let `R` be a local ring of Krull dimension at most one whose maximal ideal `𝔪` contains a
non-zero-divisor, and let `K` be its total ring of fractions. The punctured spectrum of `R` is
`Spec K`, and every line bundle on `Spec R` is trivial, so the long exact sequence of local
cohomology gives

`H¹_𝔪(R, 𝔾_m) ≃ Kˣ / Rˣ`.

The ring `R` need be neither Noetherian, reduced nor normal. The hypotheses hold for every
one-dimensional Cohen–Macaulay local ring, such as the local ring of a node. They also hold for
every local domain of dimension one, by
`TauCeti.IsLocalRing.exists_mem_maximalIdeal_mem_nonZeroDivisors`; then `K` is the fraction field.

## Main declarations

* `TauCeti.localFppfCohomology.isFractionRing_specRestrict` and
  `TauCeti.localFppfCohomology.fractionRingEquiv`: the functions on the complement of the closed
  point form the total ring of fractions `K`;
* `TauCeti.localFppfCohomology.fractionUnitsδ`: the class in `H¹_𝔪(R, 𝔾_m)` of a unit of
  `K`;
* `TauCeti.localFppfCohomology.fractionUnitsδ_eq_zero_iff` and
  `TauCeti.localFppfCohomology.fractionUnitsδ_surjective`: its kernel is `Rˣ`, and it is surjective;
* `TauCeti.localFppfCohomology.quotientUnitsEquiv`: the isomorphism `Kˣ / Rˣ ≃ H¹_𝔪(R, 𝔾_m)`.
-/

public section

universe u v

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory

namespace TauCeti.localFppfCohomology

noncomputable section

variable {R : Type u} [CommRing R] [IsLocalRing R] (hR : ringKrullDim R ≤ 1)
  (h : ∃ t ∈ IsLocalRing.maximalIdeal R, t ∈ nonZeroDivisors R)

include hR h in
/-- The functions on the complement of the closed point of a local ring of dimension at most one,
whose maximal ideal contains a non-zero-divisor, form its total ring of fractions. -/
theorem isFractionRing_specRestrict :
    letI := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
      (IsLocalRing.closedPointCloseds R)).toAlgebra
    IsFractionRing R Γ((overOpens (Over.mk (𝟙 (Spec (.of R))))
      (IsLocalRing.closedPointCloseds R).compl).left, ⊤) := by
  let := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R)).toAlgebra
  obtain ⟨t, htm, ht⟩ := h
  have hU := IsLocalRing.puncturedSpectrum_eq_basicOpen R
    (radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one hR htm ht)
  have := fppfCohomologyWithSupport.isLocalization_away_specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R) ((IsLocalRing.compl_closedPointCloseds R).trans hU)
  exact IsLocalization.Away.isFractionRing_of_forall_dvd_pow ht fun _ ha ↦
    IsLocalRing.exists_dvd_pow_of_ringKrullDim_le_one hR ha htm

variable (K : Type v) [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The total ring of fractions `K` of `R` is the ring of functions on the complement of the closed
point. -/
def fractionRingEquiv :
    K ≃+* Γ((overOpens (Over.mk (𝟙 (Spec (.of R))))
      (IsLocalRing.closedPointCloseds R).compl).left, ⊤) :=
  letI := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R)).toAlgebra
  haveI := isFractionRing_specRestrict hR h
  (IsLocalization.algEquiv (nonZeroDivisors R) K _).toRingEquiv

/-- `fractionRingEquiv` sends an element of `R` to its restriction to the complement of the closed
point. -/
theorem fractionRingEquiv_algebraMap (r : R) :
    fractionRingEquiv hR h K (algebraMap R K r) =
      fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
        (IsLocalRing.closedPointCloseds R) r := by
  let := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R)).toAlgebra
  have := isFractionRing_specRestrict hR h
  rw [fractionRingEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, RingHom.algebraMap_toAlgebra]

/-- The class in `H¹_𝔪(R, 𝔾_m)` of a unit of the total ring of fractions `K` of `R`: the image under
the connecting map of the corresponding unit on the complement `Spec K` of the closed point. -/
def fractionUnitsδ :
    Additive Kˣ →+ localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 :=
  (fppfCohomologyWithSupport.unitsδ _ _).comp
    (Units.map (fractionRingEquiv hR h K : K →* _)).toAdditive

/-- `fractionUnitsδ` is the connecting map `fppfCohomologyWithSupport.unitsδ` applied to the unit
corresponding to an element of `Kˣ` under `fractionRingEquiv`. -/
theorem fractionUnitsδ_apply (x : Additive Kˣ) :
    fractionUnitsδ hR h K x = fppfCohomologyWithSupport.unitsδ _ _
      (Additive.ofMul (Units.map (fractionRingEquiv hR h K : K →* _) x.toMul)) :=
  (rfl)

variable {K}

/-- An element of `Kˣ` has trivial class in `H¹_𝔪(R, 𝔾_m)` exactly when it is a unit of `R`. -/
theorem fractionUnitsδ_eq_zero_iff {x : Kˣ} :
    fractionUnitsδ hR h K (Additive.ofMul x) = 0 ↔
      ∃ r : Rˣ, Units.map (algebraMap R K : R →* K) r = x := by
  rw [fractionUnitsδ_apply, toMul_ofMul, fppfCohomologyWithSupport.unitsδ_spec_eq_zero_iff]
  refine exists_congr fun r ↦ ?_
  have hinj := (fractionRingEquiv hR h K).injective.eq_iff (a := algebraMap R K r) (b := x)
  rw [fractionRingEquiv_algebraMap] at hinj
  rw [Units.ext_iff, Units.ext_iff]
  -- the underlying element of `Units.map φ r` is `φ r` by definition
  exact hinj

variable (K)

/-- Every class in `H¹_𝔪(R, 𝔾_m)` is the class of an element of `Kˣ`, since every line bundle on
`Spec R` is trivial. -/
theorem fractionUnitsδ_surjective : Function.Surjective (fractionUnitsδ hR h K) := by
  have : Subsingleton (TauCeti.AlgebraicGeometry.LineBundleClass
      (Over.mk (𝟙 (Spec (.of R)))).left) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isLocalRing R
  have := (subsingleton_fppfCohomology_Gm_one_iff (Over.mk (𝟙 (Spec (.of R))))).2 this
  exact fppfCohomologyWithSupport.unitsδ_surjective.comp fun u ↦
    ⟨Additive.ofMul (Units.map ((fractionRingEquiv hR h K).symm : _ →* K) u.toMul),
      Additive.toMul.injective (Units.ext (by simp))⟩

/-- The kernel of `fractionUnitsδ` is the image of `Rˣ`. -/
theorem ker_fractionUnitsδ :
    (fractionUnitsδ hR h K).ker = (Units.map (algebraMap R K : R →* K)).toAdditive.range := by
  ext x
  rw [AddMonoidHom.mem_ker, MonoidHom.coe_toAdditive_range, Additive.mem_toAddSubgroup,
    MonoidHom.mem_range, ← fractionUnitsδ_eq_zero_iff hR h, ofMul_toMul]

/-- **`Kˣ / Rˣ ≃ H¹_𝔪(R, 𝔾_m)`** for a local ring `R` of dimension at most one whose maximal ideal
contains a non-zero-divisor, with total ring of fractions `K`, sending the class of `x` to
`fractionUnitsδ hR h K x`. -/
def quotientUnitsEquiv :
    Additive Kˣ ⧸ (Units.map (algebraMap R K : R →* K)).toAdditive.range ≃+
      localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 :=
  QuotientAddGroup.liftEquiv _ (fractionUnitsδ_surjective hR h K) (ker_fractionUnitsδ hR h K).symm

/-- `quotientUnitsEquiv` sends the class of `x` to `fractionUnitsδ hR h K x`. -/
theorem quotientUnitsEquiv_mk (x : Additive Kˣ) :
    quotientUnitsEquiv hR h K (QuotientAddGroup.mk x) = fractionUnitsδ hR h K x :=
  QuotientAddGroup.liftEquiv_mk _ _ _ x

end

end TauCeti.localFppfCohomology
