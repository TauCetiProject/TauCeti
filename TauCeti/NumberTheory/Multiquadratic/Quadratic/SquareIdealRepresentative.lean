/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
public import TauCeti.RingTheory.ClassGroup.Square
public import TauCeti.Algebra.Group.SquareRoot

/-!
# Square ideal representatives in quadratic fields

In a quadratic field with only one ramified rational prime, the subgroup of squares in the
ordinary class group has index one by the genus bound on the 2-rank. Thus every nonzero
fractional ideal is a principal multiple of the square of a nonzero integral ideal. For an
imaginary quadratic field, the principal factor can be absorbed into a complex rescaling
of the ideal lattice.

As the class group is finite, squaring then permutes it
(`TauCeti.Multiquadratic.bijective_sq_classGroup_of_card_primeFactors_discr_eq_one`), so the class
number is odd (`TauCeti.Multiquadratic.odd_classNumber_of_card_primeFactors_discr_eq_one`), and
there are fractional ideals `𝔠 𝒞`, one in each ideal class `𝒞`, with product `(1)`
(`TauCeti.Multiquadratic.exists_classGroup_mk_eq_and_prod_eq_one`). This normalizes ideal
representatives so that a product over all classes is `(1)`, as in the Chowla–Selberg argument.
These follow `New.QuadField.classGroup_sq_bijective` and
`New.QuadField.exists_mk_eq_and_prod_eq_one` in the same grh-lean file, generalized from
`ℚ(√-d)` with `d ≡ 7 mod 8` prime; the bijectivity is deduced from the genus bound instead of the
direct argument of the source.

See D. A. Cox, *Primes of the Form x² + ny²*, §3.B, for genus theory. The application to
complex lattices follows `New.CMLattice.exists_latticeModule_eq_scaledIdeal_sq` in
`grh/src/Lib/CM/ChowlaSelberg.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

open NumberField
open scoped nonZeroDivisors

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K]

/-- Every ideal class of a quadratic field with one ramified rational prime is a square. -/
theorem isSquare_classGroup_of_card_primeFactors_discr_eq_one (hK : Module.finrank ℚ K = 2)
    (hD : (discr K).natAbs.primeFactors.card = 1) (C : ClassGroup (𝓞 K)) : IsSquare C := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hle := twoRank_le_ncard_ramifiedPrimes_sub_one hmin hgen hsf
  rw [ncard_ramifiedPrimes, hD, Nat.sub_self] at hle
  have hrank := Nat.le_zero.mp hle
  have htop : Subgroup.square (ClassGroup (𝓞 K)) = ⊤ := by
    apply Subgroup.index_eq_one.mp
    rw [← card_elementaryTwoQuotient_eq_index_square,
      ClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank, hrank, pow_zero]
  exact Subgroup.mem_square.mp (htop ▸ Subgroup.mem_top C)

/-- In a quadratic field of prime discriminant, a nonzero fractional ideal is a
principal multiple of the square of a nonzero integral ideal. -/
theorem exists_eq_spanSingleton_mul_sq_of_isPrimeDiscriminant (hK : Module.finrank ℚ K = 2)
    (hD : IsPrimeDiscriminant (discr K)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (x : Kˣ) (J : (Ideal (𝓞 K))⁰), (I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2 := by
  apply (ClassGroup.isSquare_mk_iff I).mp
  refine isSquare_classGroup_of_card_primeFactors_discr_eq_one hK ?_ _
  rw [hD.natAbs_primeFactors, Finset.card_singleton]

/-- A complex rescaling of the image of a nonzero fractional ideal in a quadratic field
of prime discriminant is a complex rescaling of the image of the square of an integral ideal.
For an imaginary quadratic field these images are lattices in `ℂ`. -/
theorem exists_image_mul_eq_image_mul_sq_of_isPrimeDiscriminant (hK : Module.finrank ℚ K = 2)
    (hD : IsPrimeDiscriminant (discr K)) (σ : K →+* ℂ) (c : ℂˣ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (w : ℂˣ) (J : (Ideal (𝓞 K))⁰),
      ((c : ℂ) * σ ·) '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
        ((w : ℂ) * σ ·) '' (↑((J : FractionalIdeal (𝓞 K)⁰ K) ^ 2) : Set K) := by
  obtain ⟨x, J, hJ⟩ := exists_eq_spanSingleton_mul_sq_of_isPrimeDiscriminant hK hD I
  refine ⟨c * Units.map σ.toMonoidHom x, J, ?_⟩
  rw [hJ]
  ext z
  simp only [Set.mem_image, SetLike.mem_coe, FractionalIdeal.mem_singleton_mul,
    Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by rw [map_mul, mul_assoc]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(x : K) * a, ⟨a, ha, rfl⟩, by rw [map_mul, mul_assoc]⟩

/-- In a quadratic field with one ramified rational prime, squaring permutes the class group. -/
theorem bijective_sq_classGroup_of_card_primeFactors_discr_eq_one
    (hK : Module.finrank ℚ K = 2) (hD : (discr K).natAbs.primeFactors.card = 1) :
    Function.Bijective (· ^ 2 : ClassGroup (𝓞 K) → ClassGroup (𝓞 K)) := by
  have hs : Function.Surjective (· ^ 2 : ClassGroup (𝓞 K) → ClassGroup (𝓞 K)) := fun C ↦
    (isSquare_classGroup_of_card_primeFactors_discr_eq_one hK hD C).imp fun r hr ↦
      (sq r).trans hr.symm
  exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

/-- A quadratic field with one ramified rational prime has odd class number. -/
theorem odd_classNumber_of_card_primeFactors_discr_eq_one (hK : Module.finrank ℚ K = 2)
    (hD : (discr K).natAbs.primeFactors.card = 1) : Odd (classNumber K) := by
  simpa [classNumber, Nat.card_eq_fintype_card] using
    odd_card_iff_bijective_sq.mpr (bijective_sq_classGroup_of_card_primeFactors_discr_eq_one hK hD)

/-- In a quadratic field with one ramified rational prime, there are fractional ideals `𝔠 𝒞`, one
in each ideal class `𝒞`, whose product is `(1)`. -/
theorem exists_classGroup_mk_eq_and_prod_eq_one (hK : Module.finrank ℚ K = 2)
    (hD : (discr K).natAbs.primeFactors.card = 1) :
    ∃ 𝔠 : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (∀ 𝒞, ClassGroup.mk K (𝔠 𝒞) = 𝒞) ∧ ∏ 𝒞, 𝔠 𝒞 = 1 :=
  (ClassGroup.mk K).exists_rightInverse_prod_eq_one (ClassGroup.induction K fun I ↦ ⟨I, rfl⟩)
    (bijective_sq_classGroup_of_card_primeFactors_discr_eq_one hK hD)

end TauCeti.Multiquadratic
