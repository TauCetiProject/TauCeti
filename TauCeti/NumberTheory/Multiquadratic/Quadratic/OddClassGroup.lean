/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.SquareIdealRepresentative

/-!
# Odd class number and ideal representatives of product one

In a quadratic field `K` with only one ramified rational prime (for instance `ℚ(√-d)` for a prime
`d ≡ 3 mod 4`), every ideal class is a square
(`TauCeti.Multiquadratic.isSquare_classGroup_of_card_primeFactors_discr_eq_one`). As the class
group is finite, squaring permutes it
(`TauCeti.Multiquadratic.bijective_sq_classGroup_of_card_primeFactors_discr_eq_one`), so the class
number is odd (`TauCeti.Multiquadratic.odd_classNumber_of_card_primeFactors_discr_eq_one`).

Consequently there are fractional ideals `𝔠 𝒞`, one in each ideal class `𝒞`, whose product is
`(1)` (`TauCeti.Multiquadratic.exists_classGroup_mk_eq_and_prod_eq_one`): choose `𝔟 𝒞` in each
class and put `𝔠 𝒞 = 𝔟 (𝒞²) / 𝔟 𝒞`. This is the group-theoretic
`TauCeti.exists_map_eq_and_prod_eq_one` for a surjection onto a finite commutative group on which
squaring is bijective.

## Provenance

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/CM/ChowlaSelberg.lean` (declarations `New.QuadField.classGroup_sq_bijective` and
  `New.QuadField.exists_mk_eq_and_prod_eq_one`), generalized from `ℚ(√-d)` with `d ≡ 7 mod 8`
  prime to quadratic fields with one ramified prime. The bijectivity is deduced here from the
  genus bound already on Tau Ceti instead of the direct argument of the source.
-/

public section

open NumberField

namespace TauCeti

/-- If `π : M →* G` is surjective onto a finite commutative group on which squaring is bijective,
there are elements `c g` of `M` with `π (c g) = g` for every `g` and `∏ g, c g = 1`. -/
theorem exists_map_eq_and_prod_eq_one {M G : Type*} [CommGroup M] [CommGroup G] [Fintype G]
    (π : M →* G) (hπ : Function.Surjective π) (hsq : Function.Bijective fun g : G ↦ g ^ 2) :
    ∃ c : G → M, (∀ g, π (c g) = g) ∧ ∏ g, c g = 1 := by
  -- Choose `b g` over `g` and put `c g = b (g²) / b g`; as squaring permutes `G`, the `b (g²)`
  -- have the same product as the `b g`.
  choose b hb using hπ
  refine ⟨fun g ↦ b (g ^ 2) / b g, fun g ↦ by simp [hb, sq], ?_⟩
  rw [Finset.prod_div_distrib, hsq.prod_comp b, div_self']

namespace Multiquadratic

variable {K : Type*} [Field K] [NumberField K]

/-- In a quadratic field with one ramified rational prime, squaring permutes the class group. -/
theorem bijective_sq_classGroup_of_card_primeFactors_discr_eq_one
    (hK : Module.finrank ℚ K = 2) (hD : (discr K).natAbs.primeFactors.card = 1) :
    Function.Bijective fun C : ClassGroup (𝓞 K) ↦ C ^ 2 := by
  have hs : Function.Surjective fun C : ClassGroup (𝓞 K) ↦ C ^ 2 := fun C ↦
    (isSquare_classGroup_of_card_primeFactors_discr_eq_one hK hD C).imp fun r hr ↦
      (sq r).trans hr.symm
  exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

/-- A quadratic field with one ramified rational prime has odd class number. -/
theorem odd_classNumber_of_card_primeFactors_discr_eq_one (hK : Module.finrank ℚ K = 2)
    (hD : (discr K).natAbs.primeFactors.card = 1) : Odd (classNumber K) := by
  refine Nat.not_even_iff_odd.mp fun h ↦ ?_
  -- An element of order two would be a square root of `1` other than `1`.
  obtain ⟨C, hC⟩ := exists_prime_orderOf_dvd_card 2 (even_iff_two_dvd.mp h)
  have h1 : C = 1 := (bijective_sq_classGroup_of_card_primeFactors_discr_eq_one hK hD).injective
    (show C ^ 2 = 1 ^ 2 by rw [one_pow, ← hC, pow_orderOf_eq_one])
  simp [h1] at hC

/-- In a quadratic field with one ramified rational prime, there are fractional ideals `c 𝒞`, one
in each ideal class `𝒞`, whose product is `(1)`. -/
theorem exists_classGroup_mk_eq_and_prod_eq_one (hK : Module.finrank ℚ K = 2)
    (hD : (discr K).natAbs.primeFactors.card = 1) :
    ∃ c : ClassGroup (𝓞 K) → (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ,
      (∀ 𝒞, ClassGroup.mk K (c 𝒞) = 𝒞) ∧ ∏ 𝒞, c 𝒞 = 1 :=
  exists_map_eq_and_prod_eq_one _ (fun 𝒞 ↦ ClassGroup.induction K (fun I ↦ ⟨I, rfl⟩) 𝒞)
    (bijective_sq_classGroup_of_card_primeFactors_discr_eq_one hK hD)

end Multiquadratic

end TauCeti
