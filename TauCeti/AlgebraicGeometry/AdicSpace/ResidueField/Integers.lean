/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion

import TauCeti.RingTheory.Huber.ValuedField

/-!
# The valuation ring of the completed residue field

Let `(A, A⁺)` be a Huber pair and `x` a point of `Spa (A, A⁺)`. This file introduces the valuation
ring `TauCeti.ValuationSpectrum.ResidueFieldIntegers` of the completed residue field of `x` as a
type of its own, together with its structure of an algebra over `A⁺`. It is the plus ring of the
completed residue pair `TauCeti.ValuationSpectrum.residueFieldCompletionPair`.

Divisibility in this ring is comparison of values. If `A` is a Tate ring, the ring is adically
complete for every pseudouniformiser of `A`, and fractions of elements of `A⁺` are dense in it.

The algebra structure is an instance in the scope `TauCeti.ValuationSpectrum.ResidueFieldIntegers`:
an algebra over `ℤ` has a canonical structure already.

## Main definitions

* `TauCeti.ValuationSpectrum.ResidueFieldIntegers`: the valuation ring of the completed residue
  field at a point of the adic spectrum.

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
@[expose] def ResidueFieldIntegers : Type _ :=
  (Valued.v (R := (residueFieldValuation x.val).Completion)).valuationSubring

namespace ResidueFieldIntegers

noncomputable instance : CommRing (ResidueFieldIntegers S x) :=
  inferInstanceAs (CommRing (Valued.v.valuationSubring : ValuationSubring _))

instance : IsDomain (ResidueFieldIntegers S x) :=
  inferInstanceAs (IsDomain (Valued.v.valuationSubring : ValuationSubring _))

instance : ValuationRing (ResidueFieldIntegers S x) :=
  inferInstanceAs (ValuationRing (Valued.v.valuationSubring : ValuationSubring _))

noncomputable instance :
    Algebra (ResidueFieldIntegers S x) (residueFieldValuation x.val).Completion :=
  inferInstanceAs (Algebra (Valued.v.valuationSubring : ValuationSubring _) _)

/-- `ResidueFieldIntegers` is the ring of integers of the completed residue field. -/
theorem integers : (Valued.v (R := (residueFieldValuation x.val).Completion)).Integers
    (ResidueFieldIntegers S x) :=
  Valuation.valuationSubring.integers _

section Algebra

variable {O : Type*} [CommSemiring O] [Algebra O S.plus]

/-- The valuation ring of the completed residue field at a point of `Spa (A, A⁺)` is an algebra over
every ring over which `A⁺` is one, in particular over `A⁺` itself. -/
noncomputable scoped instance instAlgebra : Algebra O (ResidueFieldIntegers S x) :=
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
      (algebraMap O _ a) = residueFieldCompletionMap x.val (algebraMap O S.plus a : A) := (rfl)

instance : IsScalarTower O S.plus (ResidueFieldIntegers S x) :=
  .of_algebraMap_eq fun a ↦ (integers S x).hom_inj <| by
    simp only [algebraMap_algebraMap, Algebra.algebraMap_self_apply]

/-- An element of `A⁺` vanishes in `ResidueFieldIntegers S x` if and only if its value at `x` is
zero. -/
theorem algebraMap_eq_zero_iff {a : S.plus} :
    algebraMap S.plus (ResidueFieldIntegers S x) a = 0 ↔ x.val.valuation (a : A) = 0 := by
  rw [← map_eq_zero_iff _ (integers S x).hom_inj, algebraMap_algebraMap,
    ← (Valued.v (R := (residueFieldValuation x.val).Completion)).zero_iff,
    valued_residueFieldCompletionMap, Algebra.algebraMap_self_apply]

/-- Divisibility of elements of `A⁺` in `ResidueFieldIntegers S x` is comparison of their values at
`x`. -/
theorem algebraMap_dvd_algebraMap_iff {a b : S.plus} :
    algebraMap S.plus (ResidueFieldIntegers S x) a ∣ algebraMap S.plus _ b ↔
      x.val.valuation (b : A) ≤ x.val.valuation (a : A) := by
  rw [← (integers S x).le_iff_dvd, algebraMap_algebraMap, algebraMap_algebraMap,
    valued_residueFieldCompletionMap, valued_residueFieldCompletionMap,
    Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]

end Algebra

end ResidueFieldIntegers

end Huber

namespace ResidueFieldIntegers

variable [IsTateRing A] {S : Pair A} {x : spa S.plus}

/-- A pseudouniformiser does not vanish in the valuation ring of a completed residue field. -/
theorem algebraMap_ne_zero {ϖ : S.plus} (hϖ : IsPseudoUniformizer (ϖ : A)) :
    algebraMap S.plus (ResidueFieldIntegers S x) ϖ ≠ 0 :=
  (algebraMap_eq_zero_iff S x).not.2 (hϖ.isUnit.map _).ne_zero

/-- A pseudouniformiser of `A` is a pseudouniformiser of the completed residue field. -/
theorem isPseudoUniformizer_algebraMap {O : Type*} [CommSemiring O] [Algebra O S.plus] {ϖ : O}
    (hϖ : IsPseudoUniformizer (algebraMap O S.plus ϖ : A)) :
    IsPseudoUniformizer (algebraMap (ResidueFieldIntegers S x)
      (residueFieldValuation x.val).Completion (algebraMap O _ ϖ)) := by
  rw [algebraMap_algebraMap]
  exact hϖ.map (continuous_residueFieldCompletionMap ((mem_spa_iff _ _).mp x.property).1)

/-- The valuation ring of the completed residue field at a point of `Spa (A, A⁺)` is adically
complete for every pseudouniformiser of `A`. -/
theorem isAdicComplete {O : Type*} [CommSemiring O] [Algebra O S.plus] {ϖ : O}
    (hϖ : IsPseudoUniformizer (algebraMap O S.plus ϖ : A)) :
    IsAdicComplete (Ideal.span {algebraMap O (ResidueFieldIntegers S x) ϖ})
      (ResidueFieldIntegers S x) :=
  Subring.isAdicComplete_span_singleton
    (Valued.v (R := (residueFieldValuation x.val).Completion)).valuationSubring.toSubring
    (Valued.isOpen_valuationSubring _) (isBounded_valuationSubring _) _
    (isPseudoUniformizer_algebraMap hϖ)

/-- Every nonzero element of `ResidueFieldIntegers S x` divides a power of a pseudouniformiser. -/
theorem exists_dvd_algebraMap_pow {ϖ : S.plus} (hϖ : IsPseudoUniformizer (ϖ : A))
    {z : ResidueFieldIntegers S x} (hz : z ≠ 0) :
    ∃ n : ℕ, z ∣ algebraMap S.plus _ ϖ ^ n :=
  Subring.exists_dvd_pow_of_isTopologicallyNilpotent
    (Valued.v (R := (residueFieldValuation x.val).Completion)).valuationSubring.toSubring
    (Valued.isOpen_valuationSubring _)
    (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (integers S x).hom_inj).2 hz))
    (isPseudoUniformizer_algebraMap (O := S.plus) hϖ).isTopologicallyNilpotent

/-- Fractions of elements of `A⁺` are dense in `ResidueFieldIntegers S x`: for every `z` and `n`
there are `a, b ∈ A⁺` with `b ≠ 0` at `x` and `ϖ ^ n b ∣ z b - a`. -/
theorem exists_algebraMap_pow_mul_dvd {ϖ : S.plus} (hϖ : IsPseudoUniformizer (ϖ : A))
    (z : ResidueFieldIntegers S x) (n : ℕ) :
    ∃ a b : S.plus, algebraMap S.plus (ResidueFieldIntegers S x) b ≠ 0 ∧
      algebraMap S.plus _ (ϖ ^ n * b) ∣ z * algebraMap S.plus _ b - algebraMap S.plus _ a := by
  let ι := algebraMap (ResidueFieldIntegers S x) (residueFieldValuation x.val).Completion
  let φ := residueFieldCompletionMap x.val
  obtain ⟨a, s, hs, h⟩ := exists_valued_sub_div_le x.val (ι z) (c := φ (ϖ ^ n))
    ((hϖ.isUnit.pow n).map φ).ne_zero
  -- multiply numerator and denominator by a power of `ϖ`, so that they lie in `A⁺`
  have hmem (c : A) : ∀ᶠ m in atTop, c * (ϖ : A) ^ m ∈ S.plus :=
    eventually_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
      (S.isRingOfIntegralElements.isOpen.mem_nhds S.plus.zero_mem) c
  obtain ⟨m, ham, hsm⟩ := ((hmem a).and (hmem s)).exists
  refine ⟨⟨_, ham⟩, ⟨_, hsm⟩, (algebraMap_eq_zero_iff S x).not.2 ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hs ((hϖ.isUnit.pow m).map x.val.valuation).ne_zero
  have hs' : φ s ≠ 0 := by
    rwa [← (Valued.v (R := (residueFieldValuation x.val).Completion)).ne_zero_iff,
      valued_residueFieldCompletionMap]
  have key : ι z * φ (s * ϖ ^ m) - φ (a * ϖ ^ m) = (ι z - φ a / φ s) * φ (s * ϖ ^ m) := by
    simp only [map_mul]
    field_simp
  rw [← (integers S x).le_iff_dvd, map_sub, map_mul, algebraMap_algebraMap, algebraMap_algebraMap,
    algebraMap_algebraMap]
  simp only [Algebra.algebraMap_self_apply, Subring.coe_mul, Subring.coe_pow]
  rw [key, map_mul φ (ϖ ^ n : A), map_mul Valued.v, map_mul Valued.v]
  gcongr

end ResidueFieldIntegers

end TauCeti.ValuationSpectrum
