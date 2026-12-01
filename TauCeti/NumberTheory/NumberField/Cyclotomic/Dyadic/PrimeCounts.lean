/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Dyadic.Splitting
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import TauCeti.NumberTheory.RamificationInertia.PrimeCounts

/-!
# Prime counts in composita with the full dyadic tower

Adjoining a finite Galois field `M` to the full dyadic cyclotomic tower multiplies the number of
primes over `q ≡ 3 mod 4` by at most `[M : ℚ]`. In particular the primes with `q ≡ 3 mod 8`
or `q ≡ 7 mod 16` admit bounds independent of their size. These bounds control the number of
places that can ramify in the quadratic enlargements used in Iwasawa rank estimates.
-/

public section

open IntermediateField NumberField Module

namespace TauCeti.NumberField

/-- The uniform prime-count bound in the compositum of a finite Galois extension of `ℚ` and
`ℚ(μ_(2^∞))`. Extended cardinality ensures that the bound includes finiteness of the set. -/
theorem encard_primesOver_cyclotomicTower_two_sup_le {L : Type*} [Field L] [CharZero L]
    [∀ n : ℕ, HasEnoughRootsOfUnity L (2 ^ n)] (M : IntermediateField ℚ L)
    [FiniteDimensional ℚ M] [IsGalois ℚ M] {q : ℕ} [Fact q.Prime] (hq : q % 4 = 3) :
    ((Ideal.span {(q : ℤ)}).primesOver (𝓞 ↥(cyclotomicTower 2 ℚ L ⊔ M))).encard ≤
      (2 ^ (multiplicity 2 (q + 1) - 1) * finrank ℚ M : ℕ) := by
  let C := cyclotomicTower 2 ℚ L
  let E := extendScalars (le_sup_left : C ≤ C ⊔ M)
  -- `E` is `C ⊔ M` viewed over `C`; restricting its scalars back to `ℚ` recovers `C ⊔ M`.
  have : IsGalois ℚ E := by
    change IsGalois ℚ (E.restrictScalars ℚ)
    rw [extendScalars_restrictScalars]
    exact { }
  have : IsGalois C E := IsGalois.tower_top_of_isGalois ℚ C E
  have : FiniteDimensional C E := finiteDimensional_extendScalars_sup_left C M
  have hdeg : finrank C E ≤ finrank ℚ M :=
    relfinrank_eq_finrank_of_le (le_sup_left : C ≤ C ⊔ M) ▸ relfinrank_sup_le_finrank C M
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hcount := ncard_primesOver_cyclotomicTower_two_of_mod_four_eq_three (L := L) hq
  have hp : (p.primesOver (𝓞 C)).Finite := Set.finite_of_ncard_ne_zero (hcount ▸ by positivity)
  have hencard := hp.cast_ncard_eq
  rw [hcount] at hencard
  calc
    _ ≤ (p.primesOver (𝓞 C)).encard * finrank C E :=
      p.encard_primesOver_ringOfIntegers_le_mul C E
    _ ≤ _ := by
      rw [← hencard, Nat.cast_mul]
      gcongr

/-- Primes congruent to `3` modulo `8` have at most `2 * [M : ℚ]` primes above them in the
compositum with the full dyadic cyclotomic tower. This tower already contains `i`. -/
theorem encard_primesOver_cyclotomicTower_two_sup_le_of_mod_eight {L : Type*} [Field L]
    [CharZero L] [∀ n : ℕ, HasEnoughRootsOfUnity L (2 ^ n)] (M : IntermediateField ℚ L)
    [FiniteDimensional ℚ M] [IsGalois ℚ M] {q : ℕ} [Fact q.Prime] (hq : q % 8 = 3) :
    ((Ideal.span {(q : ℤ)}).primesOver (𝓞 ↥(cyclotomicTower 2 ℚ L ⊔ M))).encard ≤
      (2 * finrank ℚ M : ℕ) := by
  simpa only [multiplicity_two_add_one_eq_two_of_mod_eight hq, Nat.reduceSub, pow_one] using
    encard_primesOver_cyclotomicTower_two_sup_le M (show q % 4 = 3 by omega)

/-- After adjoining one rational square root to the compositum with the full dyadic tower,
a prime congruent to `7` modulo `16` has at most `8 * [M : ℚ]` primes above it. The square root
need not generate a linearly disjoint extension. -/
theorem encard_primesOver_cyclotomicTower_two_sup_adjoin_le_of_mod_sixteen {L : Type*} [Field L]
    [CharZero L] [∀ n : ℕ, HasEnoughRootsOfUnity L (2 ^ n)] (M : IntermediateField ℚ L)
    [FiniteDimensional ℚ M] [IsGalois ℚ M] {a : ℚ} {x : L} (hx : x ^ 2 = algebraMap ℚ L a)
    {d : ℕ} [Fact d.Prime] (hd : d % 16 = 7) :
    ((Ideal.span {(d : ℤ)}).primesOver (𝓞 ↥(cyclotomicTower 2 ℚ L ⊔ (M ⊔ ℚ⟮x⟯)))).encard ≤
      (8 * finrank ℚ M : ℕ) := by
  have hGal := Multiquadratic.isGalois (root := fun _ : Unit ↦ x) (d := fun _ ↦ a) fun _ ↦ hx
  have hrange : Set.range (fun _ : Unit ↦ x) = {x} := Set.range_const
  rw [hrange] at hGal
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional
    (IsIntegral.of_pow (n := 2) (by decide) (hx ▸ isIntegral_algebraMap))
  have : IsGalois ℚ ↥(M ⊔ ℚ⟮x⟯) := { }
  have hdeg := M.finrank_sup_adjoin_simple_le_mul_two (hx ▸ M.algebraMap_mem a)
  refine (encard_primesOver_cyclotomicTower_two_sup_le (M ⊔ ℚ⟮x⟯)
    (show d % 4 = 3 by omega)).trans ?_
  rw [multiplicity_two_add_one_eq_three_of_mod_sixteen hd]
  exact_mod_cast (show 2 ^ (3 - 1) * finrank ℚ ↥(M ⊔ ℚ⟮x⟯) ≤ 8 * finrank ℚ M by omega)

end TauCeti.NumberField
