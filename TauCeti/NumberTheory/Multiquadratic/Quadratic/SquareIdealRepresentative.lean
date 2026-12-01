/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
public import TauCeti.RingTheory.ClassGroup.Square

/-!
# Square ideal representatives in quadratic fields

In a quadratic field with only one ramified rational prime, the subgroup of squares in the
ordinary class group has index one by the genus bound on the 2-rank. Thus every nonzero
fractional ideal is a principal multiple of the square of a nonzero integral ideal. For an
imaginary quadratic field, the principal factor can be absorbed into a complex rescaling
of the ideal lattice.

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
theorem exists_eq_spanSingleton_mul_sq_of_prime_discriminant (hK : Module.finrank ℚ K = 2)
    (hD : IsPrimeDiscriminant (discr K)) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (x : Kˣ) (J : (Ideal (𝓞 K))⁰), (I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2 := by
  apply (ClassGroup.isSquare_mk_iff I).mp
  refine isSquare_classGroup_of_card_primeFactors_discr_eq_one hK ?_ _
  have hset : (discr K).natAbs.primeFactors = {primeDiscriminantPrime (discr K)} := by
    ext p
    rw [Finset.mem_singleton, Nat.mem_primeFactors, ← Int.natCast_dvd]
    refine ⟨fun hp ↦ (natCast_dvd_primeDiscriminant_iff hD hp.1).mp hp.2.1, ?_⟩
    rintro rfl
    have hp := prime_primeDiscriminantPrime hD
    exact ⟨hp, (natCast_dvd_primeDiscriminant_iff hD hp).mpr rfl,
      Int.natAbs_ne_zero.mpr (discr_ne_zero K)⟩
  simp [hset]

/-- A complex rescaling of the image of a nonzero fractional ideal in a quadratic field
of prime discriminant is a complex rescaling of the image of the square of an integral ideal.
For an imaginary quadratic field these images are lattices in `ℂ`. -/
theorem exists_scaled_image_ideal_sq_of_prime_discriminant (hK : Module.finrank ℚ K = 2)
    (hD : IsPrimeDiscriminant (discr K)) (σ : K →+* ℂ) (c : ℂˣ)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (w : ℂˣ) (J : (Ideal (𝓞 K))⁰),
      ((c : ℂ) * σ ·) '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
        ((w : ℂ) * σ ·) '' (↑((J : FractionalIdeal (𝓞 K)⁰ K) ^ 2) : Set K) := by
  obtain ⟨x, J, hJ⟩ := exists_eq_spanSingleton_mul_sq_of_prime_discriminant hK hD I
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

end TauCeti.Multiquadratic
