/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion

import Mathlib.RingTheory.Valuation.Integral
import TauCeti.Algebra.CharP.Quotient
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Huber.ValuedField

/-!
# The valuation ring of the completed residue field

Let `(A, A⁺)` be a Huber pair and `x` a point of `Spa (A, A⁺)`. This file introduces the valuation
ring `TauCeti.ValuationSpectrum.ResidueFieldIntegers` of the completed residue field of `x` as a
type of its own, together with its structure of an algebra over `A⁺`. It is identified with the plus
ring of the completed residue pair `TauCeti.ValuationSpectrum.residueFieldCompletionPair`.

Divisibility in this ring is comparison of values. The ring is adically complete for every
topologically nilpotent element of `A⁺`. If there is one which does not vanish at `x`, for example
if `A` is a Tate ring, fractions of elements of `A⁺` are dense in it.

If `A⁺` is an algebra over `O` and `π ∈ O` is a pseudouniformiser of `A`, recorded as a `Fact`, then
completeness along `π`, the characteristic modulo `π` and `π ≠ 0` are available as instances.

The algebra structure is an instance in the scope `TauCeti.ValuationSpectrum.ResidueFieldIntegers`:
an algebra over `ℤ` has a canonical structure already.

## Main definitions

* `TauCeti.ValuationSpectrum.ResidueFieldIntegers`: the valuation ring of the completed residue
  field at a point of the adic spectrum.
* `TauCeti.ValuationSpectrum.ResidueFieldIntegers.ringEquivPlus`: its identification with the plus
  ring of the completed residue pair.

## Main results

* `TauCeti.ValuationSpectrum.ResidueFieldIntegers.algebraMap_dvd_algebraMap_iff`: divisibility of
  elements of `A⁺` is comparison of their values.
* `TauCeti.ValuationSpectrum.ResidueFieldIntegers.isAdicComplete`: completeness.
* `TauCeti.ValuationSpectrum.ResidueFieldIntegers.exists_algebraMap_pow_mul_dvd`: density of
  fractions.
-/

public section

namespace TauCeti.ValuationSpectrum

open Filter Huber Topology

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

section Huber

variable [IsHuberRing A] (S : Pair A) (x : spa S.plus)

/-- The valuation ring of the completed residue field at a point of `Spa (A, A⁺)`. -/
def ResidueFieldIntegers : Type _ :=
  (Valued.v (R := (residueFieldValuation x.val).Completion)).valuationSubring

namespace ResidueFieldIntegers

@[no_expose] noncomputable instance : CommRing (ResidueFieldIntegers S x) :=
  inferInstanceAs (CommRing (Valued.v.valuationSubring : ValuationSubring _))

instance : IsDomain (ResidueFieldIntegers S x) :=
  inferInstanceAs (IsDomain (Valued.v.valuationSubring : ValuationSubring _))

instance : ValuationRing (ResidueFieldIntegers S x) :=
  inferInstanceAs (ValuationRing (Valued.v.valuationSubring : ValuationSubring _))

@[no_expose] noncomputable instance :
    Algebra (ResidueFieldIntegers S x) (residueFieldValuation x.val).Completion :=
  inferInstanceAs (Algebra (Valued.v.valuationSubring : ValuationSubring _) _)

/-- `ResidueFieldIntegers` is the ring of integers of the completed residue field. -/
theorem integers : (Valued.v (R := (residueFieldValuation x.val).Completion)).Integers
    (ResidueFieldIntegers S x) :=
  Valuation.valuationSubring.integers _

/-- The completed residue field is the fraction field of its valuation ring. -/
instance : IsFractionRing (ResidueFieldIntegers S x) (residueFieldValuation x.val).Completion :=
  (integers S x).isFractionRing

/-- The valuation ring of the completed residue field is integrally closed in it. -/
instance : IsIntegrallyClosedIn (ResidueFieldIntegers S x)
    (residueFieldValuation x.val).Completion :=
  (isIntegrallyClosed_iff_isIntegrallyClosedIn _).1 (integers S x).isIntegrallyClosed

variable {S x} in
/-- `ResidueFieldIntegers` as a subring of the completed residue field. -/
private noncomputable def equivSubring : ResidueFieldIntegers S x ≃+*
    (Valued.v (R := (residueFieldValuation x.val).Completion)).valuationSubring.toSubring :=
  .refl _

/-- `equivSubring` is compatible with the maps to the completed residue field. -/
private theorem coe_equivSubring (z : ResidueFieldIntegers S x) :
    (equivSubring z : (residueFieldValuation x.val).Completion) = algebraMap _ _ z :=
  -- `ResidueFieldIntegers` and its algebra structure are defined as those of the valuation subring
  (ValuationSubring.algebraMap_apply _ z).symm

section Plus

variable [IsHuberRing (residueFieldValuation x.val).Completion]

/-- `ResidueFieldIntegers` is the plus ring of the completed residue pair. -/
noncomputable def ringEquivPlus :
    ResidueFieldIntegers S x ≃+* (residueFieldCompletionPair x.val).plus :=
  equivSubring.trans (RingEquiv.subringCongr (residueFieldCompletionPair_plus x.val).symm)

/-- `ringEquivPlus` is compatible with the maps to the completed residue field. -/
@[simp]
theorem coe_ringEquivPlus (z : ResidueFieldIntegers S x) :
    (ringEquivPlus S x z : (residueFieldValuation x.val).Completion) = algebraMap _ _ z := by
  rw [ringEquivPlus, RingEquiv.trans_apply, RingEquiv.coe_subringCongr_apply, coe_equivSubring]

/-- The inverse of `ringEquivPlus` is compatible with the maps to the completed residue field. -/
@[simp]
theorem algebraMap_ringEquivPlus_symm (z : (residueFieldCompletionPair x.val).plus) :
    algebraMap (ResidueFieldIntegers S x) (residueFieldValuation x.val).Completion
      ((ringEquivPlus S x).symm z) = z := by
  rw [← coe_ringEquivPlus, RingEquiv.apply_symm_apply]

end Plus

section Algebra

variable {O : Type*} [CommSemiring O] [Algebra O S.plus]

/-- The valuation ring of the completed residue field at a point of `Spa (A, A⁺)` is an algebra over
every ring over which `A⁺` is one, in particular over `A⁺` itself. -/
@[no_expose] noncomputable scoped instance instAlgebra : Algebra O (ResidueFieldIntegers S x) :=
  ((((residueFieldCompletionMap x.val).comp S.plus.subtype).codRestrict
    (Valued.v.valuationSubring : ValuationSubring _) fun a ↦ by
      rw [Valuation.mem_valuationSubring_iff]
      simpa using valuation_le_one_of_mem_spa x.property a.property).comp
        (algebraMap O S.plus)).toAlgebra

/-- The structure map to `ResidueFieldIntegers` is the restriction of the canonical map to the
completed residue field. -/
@[simp]
theorem algebraMap_algebraMap (a : O) :
    algebraMap (ResidueFieldIntegers S x) (residueFieldValuation x.val).Completion
      (algebraMap O _ a) = residueFieldCompletionMap x.val (algebraMap O S.plus a : A) :=
  -- `ResidueFieldIntegers` and its algebra structure are defined as those of the valuation subring
  (ValuationSubring.algebraMap_apply _ _).trans (RingHom.codRestrict_apply _ _ _ _)

instance : IsScalarTower O S.plus (ResidueFieldIntegers S x) :=
  .of_algebraMap_eq fun a ↦ (integers S x).hom_inj <| by
    simp only [algebraMap_algebraMap, Algebra.algebraMap_self_apply]

/-- An element of `A⁺` vanishes in `ResidueFieldIntegers S x` if and only if its value at `x` is
zero. -/
@[simp]
theorem algebraMap_eq_zero_iff {a : S.plus} :
    algebraMap S.plus (ResidueFieldIntegers S x) a = 0 ↔ x.val.valuation (a : A) = 0 := by
  rw [← map_eq_zero_iff _ (integers S x).hom_inj,
    ← (Valued.v (R := (residueFieldValuation x.val).Completion)).zero_iff]
  simp only [algebraMap_algebraMap, valued_residueFieldCompletionMap, Algebra.algebraMap_self_apply]

/-- Divisibility of elements of `A⁺` in `ResidueFieldIntegers S x` is comparison of their values at
`x`. -/
@[simp]
theorem algebraMap_dvd_algebraMap_iff {a b : S.plus} :
    algebraMap S.plus (ResidueFieldIntegers S x) a ∣ algebraMap S.plus _ b ↔
      x.val.valuation (b : A) ≤ x.val.valuation (a : A) := by
  simp only [← (integers S x).le_iff_dvd, algebraMap_algebraMap, valued_residueFieldCompletionMap,
    Algebra.algebraMap_self_apply]

variable {S x}

/-- A unit of `A` which lies in `A⁺` does not vanish in the valuation ring of a completed residue
field. -/
theorem algebraMap_ne_zero {ϖ : S.plus} (hϖ : IsUnit (ϖ : A)) :
    algebraMap S.plus (ResidueFieldIntegers S x) ϖ ≠ 0 :=
  (algebraMap_eq_zero_iff S x).not.2 (hϖ.map _).ne_zero

/-- A topologically nilpotent element of `A` is topologically nilpotent in the completed residue
field. -/
theorem isTopologicallyNilpotent_algebraMap {ϖ : O}
    (hϖ : IsTopologicallyNilpotent (algebraMap O S.plus ϖ : A)) :
    IsTopologicallyNilpotent (algebraMap (ResidueFieldIntegers S x)
      (residueFieldValuation x.val).Completion (algebraMap O _ ϖ)) := by
  rw [algebraMap_algebraMap]
  exact hϖ.map (continuous_residueFieldCompletionMap ((mem_spa_iff _ _).mp x.property).1)

/-- A topologically nilpotent element of `A` which is not zero in the completed residue field, for
example a pseudouniformiser of `A`, is a pseudouniformiser of the completed residue field. -/
theorem isPseudoUniformizer_algebraMap {ϖ : O}
    (hϖ : IsTopologicallyNilpotent (algebraMap O S.plus ϖ : A))
    (h0 : algebraMap O (ResidueFieldIntegers S x) ϖ ≠ 0) :
    IsPseudoUniformizer (algebraMap (ResidueFieldIntegers S x)
      (residueFieldValuation x.val).Completion (algebraMap O _ ϖ)) :=
  isPseudoUniformizer_iff.2
    ⟨isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (integers S x).hom_inj).2 h0),
      isTopologicallyNilpotent_algebraMap hϖ⟩

/-- The valuation ring of the completed residue field at a point of `Spa (A, A⁺)` is adically
complete for every topologically nilpotent element of `A⁺`. -/
theorem isAdicComplete {ϖ : O} (hϖ : IsTopologicallyNilpotent (algebraMap O S.plus ϖ : A)) :
    IsAdicComplete (Ideal.span {algebraMap O (ResidueFieldIntegers S x) ϖ})
      (ResidueFieldIntegers S x) := by
  by_cases h0 : algebraMap O (ResidueFieldIntegers S x) ϖ = 0
  · rw [h0]
    infer_instance
  · rw [← IsAdicComplete.congr_ringEquiv _ equivSubring, Ideal.map_span, Set.image_singleton]
    refine Subring.isAdicComplete_span_singleton _ (Valued.isOpen_valuationSubring _)
      (isBounded_valuationSubring _) _ ?_
    rw [RingHom.coe_coe, coe_equivSubring]
    exact isPseudoUniformizer_algebraMap hϖ h0

/-- Every nonzero element of `ResidueFieldIntegers S x` divides a power of any given topologically
nilpotent element of `A⁺`. -/
theorem exists_dvd_algebraMap_pow {ϖ : S.plus} (hϖ : IsTopologicallyNilpotent (ϖ : A))
    {z : ResidueFieldIntegers S x} (hz : z ≠ 0) :
    ∃ n : ℕ, z ∣ algebraMap S.plus _ ϖ ^ n := by
  obtain ⟨n, hn⟩ := Subring.exists_dvd_pow_of_isTopologicallyNilpotent _
    (Valued.isOpen_valuationSubring _) (a := equivSubring z)
    (b := equivSubring (algebraMap S.plus _ ϖ))
    (by
      rw [coe_equivSubring]
      exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (integers S x).hom_inj).2 hz))
    (by
      rw [coe_equivSubring]
      exact isTopologicallyNilpotent_algebraMap (O := S.plus) hϖ)
  exact ⟨n, (map_dvd_iff (equivSubring (S := S) (x := x))).1 (by rwa [map_pow])⟩

/-- Fractions of elements of `A⁺` are dense in `ResidueFieldIntegers S x`: if `ϖ ∈ A⁺` is
topologically nilpotent and does not vanish at `x`, for every `z` and `n` there are `a, b ∈ A⁺` with
`b ≠ 0` at `x` and `ϖ ^ n b ∣ z b - a`. -/
theorem exists_algebraMap_pow_mul_dvd {ϖ : S.plus} (hϖ : IsTopologicallyNilpotent (ϖ : A))
    (hx : x.val.valuation (ϖ : A) ≠ 0) (z : ResidueFieldIntegers S x) (n : ℕ) :
    ∃ a b : S.plus, algebraMap S.plus (ResidueFieldIntegers S x) b ≠ 0 ∧
      algebraMap S.plus _ (ϖ ^ n * b) ∣ z * algebraMap S.plus _ b - algebraMap S.plus _ a := by
  let ι := algebraMap (ResidueFieldIntegers S x) (residueFieldValuation x.val).Completion
  let φ := residueFieldCompletionMap x.val
  have hφ {c : A} (hc : x.val.valuation c ≠ 0) : φ c ≠ 0 := by
    rwa [← (Valued.v (R := (residueFieldValuation x.val).Completion)).ne_zero_iff,
      valued_residueFieldCompletionMap]
  have hpow (k : ℕ) : x.val.valuation ((ϖ : A) ^ k) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero k hx
  obtain ⟨a, s, hs, h⟩ := exists_valued_sub_div_le x.val (ι z) (c := φ (ϖ ^ n)) (hφ (hpow n))
  -- multiply numerator and denominator by a power of `ϖ`, so that they lie in `A⁺`
  have hmem (c : A) : ∀ᶠ m in atTop, c * (ϖ : A) ^ m ∈ S.plus :=
    eventually_mul_pow_mem_of_isTopologicallyNilpotent hϖ
      (S.isRingOfIntegralElements.isOpen.mem_nhds S.plus.zero_mem) c
  obtain ⟨m, ham, hsm⟩ := ((hmem a).and (hmem s)).exists
  refine ⟨⟨_, ham⟩, ⟨_, hsm⟩, (algebraMap_eq_zero_iff S x).not.2 ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hs (hpow m)
  have hs' : residueFieldCompletionMap x.val s ≠ 0 := hφ hs
  have hdiff : ι (z * algebraMap S.plus _ ⟨_, hsm⟩ - algebraMap S.plus _ ⟨_, ham⟩) =
      (ι z - φ a / φ s) * φ (s * ϖ ^ m) := by
    simp only [ι, φ, map_sub, map_mul, algebraMap_algebraMap, Algebra.algebraMap_self_apply]
    field_simp
  have hmul : ι (algebraMap S.plus _ (ϖ ^ n * ⟨_, hsm⟩)) = φ (ϖ ^ n) * φ (s * ϖ ^ m) := by
    simp only [ι, φ, map_mul, algebraMap_algebraMap, Algebra.algebraMap_self_apply,
      Subring.coe_pow]
  rw [← (integers S x).le_iff_dvd, hdiff, hmul, map_mul Valued.v, map_mul Valued.v]
  gcongr

section Fact

variable (π : O) [Fact (IsPseudoUniformizer (algebraMap O S.plus π : A))]

/-- The valuation ring of the completed residue field is `π`-adically complete, for a
pseudouniformiser `π` of `A`. -/
instance isAdicComplete_of_fact :
    IsAdicComplete (Ideal.span {algebraMap O (ResidueFieldIntegers S x) π})
      (ResidueFieldIntegers S x) :=
  have h : IsPseudoUniformizer (algebraMap O S.plus π : A) := Fact.out
  isAdicComplete h.isTopologicallyNilpotent

/-- The valuation ring of the completed residue field has characteristic `p` modulo `π` if `A⁺`
has. -/
instance charP_quotient_span_singleton {p : ℕ} [Fact p.Prime]
    [CharP (S.plus ⧸ Ideal.span {algebraMap O S.plus π}) p] :
    CharP (ResidueFieldIntegers S x ⧸
      Ideal.span {algebraMap O (ResidueFieldIntegers S x) π}) p := by
  have h := (isAdicComplete_of_fact π (x := x)).toIsHausdorff.not_isUnit_of_span_singleton
  rw [IsScalarTower.algebraMap_apply O S.plus (ResidueFieldIntegers S x)] at h ⊢
  exact RingHom.charP_quotient_span_singleton _ p h

/-- A pseudouniformiser `π` of `A` is not zero in the completed residue field. -/
instance neZero_algebraMap : NeZero (algebraMap O (ResidueFieldIntegers S x) π) where
  out := by
    rw [IsScalarTower.algebraMap_apply O S.plus]
    exact algebraMap_ne_zero (Fact.out : IsPseudoUniformizer (algebraMap O S.plus π : A)).isUnit

end Fact

end Algebra

end ResidueFieldIntegers

end Huber

end TauCeti.ValuationSpectrum
