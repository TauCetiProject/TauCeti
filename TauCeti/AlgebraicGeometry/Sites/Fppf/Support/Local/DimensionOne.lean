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
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Local fppf cohomology of the multiplicative group in dimension one

Let `R` be a local domain of Krull dimension one, with fraction field `K` and maximal ideal `𝔪`. The
punctured spectrum of `R` is `Spec K`, and every line bundle on `Spec R` is trivial, so the long
exact sequence of local cohomology gives

`H¹_𝔪(R, 𝔾_m) ≃ Kˣ / Rˣ`.

The ring `R` need be neither Noetherian nor normal.

## Main declarations

* `TauCeti.localFppfCohomology.isFractionRing_specRestrict` and
  `TauCeti.localFppfCohomology.fractionFieldEquiv`: the functions on the complement of the closed
  point form the fraction field `K`;
* `TauCeti.localFppfCohomology.fractionUnitsδ`: the class in `H¹_𝔪(R, 𝔾_m)` of a nonzero element
  of `K`;
* `TauCeti.localFppfCohomology.fractionUnitsδ_eq_zero_iff` and
  `TauCeti.localFppfCohomology.fractionUnitsδ_surjective`: its kernel is `Rˣ`, and it is surjective;
* `TauCeti.localFppfCohomology.quotientUnitsEquiv`: the isomorphism `Kˣ / Rˣ ≃ H¹_𝔪(R, 𝔾_m)`.
-/

public section

universe u v

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory

namespace TauCeti.localFppfCohomology

noncomputable section

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (hR : ringKrullDim R = 1)

include hR in
/-- The functions on the complement of the closed point of a local domain of dimension one form its
fraction field. -/
theorem isFractionRing_specRestrict :
    letI := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
      (IsLocalRing.closedPointCloseds R)).toAlgebra
    IsFractionRing R Γ((overOpens (Over.mk (𝟙 (Spec (.of R))))
      (IsLocalRing.closedPointCloseds R).compl).left, ⊤) := by
  let := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R)).toAlgebra
  obtain ⟨t, -, ht, hdvd⟩ := IsLocalRing.exists_puncturedSpectrum_eq_basicOpen R hR.le
  have ht0 : t ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := (IsLocalRing.nonempty_puncturedSpectrum_iff R).2 (hR ▸ zero_lt_one)
    rw [ht, PrimeSpectrum.basicOpen_zero] at hx
    exact hx
  have := fppfCohomologyWithSupport.isLocalization_away_specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R) ((IsLocalRing.compl_closedPointCloseds R).trans ht)
  refine IsLocalization.of_le_of_exists_dvd (.powers t) (nonZeroDivisors R)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ht0) fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := hdvd a (nonZeroDivisors.ne_zero ha)
  exact ⟨t ^ n, ⟨n, rfl⟩, hn⟩

variable (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The fraction field of a local domain of dimension one is the ring of functions on the complement
of the closed point. -/
def fractionFieldEquiv :
    K ≃+* Γ((overOpens (Over.mk (𝟙 (Spec (.of R))))
      (IsLocalRing.closedPointCloseds R).compl).left, ⊤) :=
  letI := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R)).toAlgebra
  haveI := isFractionRing_specRestrict hR
  (IsLocalization.algEquiv (nonZeroDivisors R) K _).toRingEquiv

/-- `fractionFieldEquiv` sends an element of `R` to its restriction to the complement of the closed
point. -/
theorem fractionFieldEquiv_algebraMap (r : R) :
    fractionFieldEquiv hR K (algebraMap R K r) =
      fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
        (IsLocalRing.closedPointCloseds R) r :=
  letI := (fppfCohomologyWithSupport.specRestrict (𝟙 (Spec (.of R)))
    (IsLocalRing.closedPointCloseds R)).toAlgebra
  haveI := isFractionRing_specRestrict hR
  (IsLocalization.algEquiv (nonZeroDivisors R) K _).commutes r

/-- The class in `H¹_𝔪(R, 𝔾_m)` of a nonzero element of the fraction field `K` of a local domain `R`
of dimension one: the image under the connecting map of the corresponding unit on the complement
`Spec K` of the closed point. -/
def fractionUnitsδ :
    Additive Kˣ →+ localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 :=
  (fppfCohomologyWithSupport.unitsδ _ _).comp
    (Units.map (fractionFieldEquiv hR K : K →* _)).toAdditive

/-- `fractionUnitsδ` is the connecting map `fppfCohomologyWithSupport.unitsδ` applied to the unit
corresponding to an element of `Kˣ` under `fractionFieldEquiv`. -/
theorem fractionUnitsδ_apply (x : Additive Kˣ) :
    fractionUnitsδ hR K x = fppfCohomologyWithSupport.unitsδ _ _
      (Additive.ofMul (Units.map (fractionFieldEquiv hR K : K →* _) x.toMul)) :=
  (rfl)

variable {K}

/-- An element of `Kˣ` has trivial class in `H¹_𝔪(R, 𝔾_m)` exactly when it is a unit of `R`. -/
theorem fractionUnitsδ_eq_zero_iff {x : Kˣ} :
    fractionUnitsδ hR K (Additive.ofMul x) = 0 ↔
      ∃ r : Rˣ, Units.map (algebraMap R K : R →* K) r = x := by
  rw [fractionUnitsδ_apply, toMul_ofMul, fppfCohomologyWithSupport.unitsδ_spec_eq_zero_iff]
  refine exists_congr fun r ↦ ?_
  have h := (fractionFieldEquiv hR K).injective.eq_iff (a := algebraMap R K r) (b := x)
  rw [fractionFieldEquiv_algebraMap] at h
  rw [Units.ext_iff, Units.ext_iff]
  -- the underlying element of `Units.map φ r` is `φ r` by definition
  exact h

variable (K)

/-- Every class in `H¹_𝔪(R, 𝔾_m)` is the class of an element of `Kˣ`, since every line bundle on
`Spec R` is trivial. -/
theorem fractionUnitsδ_surjective : Function.Surjective (fractionUnitsδ hR K) := by
  have : Subsingleton (TauCeti.AlgebraicGeometry.LineBundleClass
      (Over.mk (𝟙 (Spec (.of R)))).left) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isLocalRing R
  have := (subsingleton_fppfCohomology_Gm_one_iff (Over.mk (𝟙 (Spec (.of R))))).2 this
  exact fppfCohomologyWithSupport.unitsδ_surjective.comp fun u ↦
    ⟨Additive.ofMul (Units.map ((fractionFieldEquiv hR K).symm : _ →* K) u.toMul),
      Additive.toMul.injective (Units.ext (by simp))⟩

/-- The kernel of `fractionUnitsδ` is the image of `Rˣ`. -/
theorem ker_fractionUnitsδ :
    (fractionUnitsδ hR K).ker = (Units.map (algebraMap R K : R →* K)).toAdditive.range := by
  ext x
  rw [AddMonoidHom.mem_ker, MonoidHom.coe_toAdditive_range, Additive.mem_toAddSubgroup,
    MonoidHom.mem_range, ← fractionUnitsδ_eq_zero_iff hR, ofMul_toMul]

/-- **`Kˣ / Rˣ ≃ H¹_𝔪(R, 𝔾_m)`** for a local domain `R` of dimension one with fraction field `K`,
sending the class of `x` to `fractionUnitsδ hR K x`. -/
def quotientUnitsEquiv :
    Additive Kˣ ⧸ (Units.map (algebraMap R K : R →* K)).toAdditive.range ≃+
      localFppfCohomology R ((fppfSheafLift _).obj (Gm _)) 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_fractionUnitsδ hR K).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (fractionUnitsδ_surjective hR K))

/-- `quotientUnitsEquiv` sends the class of `x` to `fractionUnitsδ hR K x`. -/
theorem quotientUnitsEquiv_mk (x : Additive Kˣ) :
    quotientUnitsEquiv hR K (QuotientAddGroup.mk x) = fractionUnitsδ hR K x := by
  rw [quotientUnitsEquiv, AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk,
    TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk]

end

end TauCeti.localFppfCohomology
