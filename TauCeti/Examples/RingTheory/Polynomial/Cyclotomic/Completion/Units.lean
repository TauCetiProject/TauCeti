/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Units

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.Algebra.Ring.Invertible
import TauCeti.RingTheory.Localization.Int
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map

/-!
# Units of integral cyclotomic completions

Over `ℤ`, `1 - q` is a unit of `ℤ[q]^S` exactly when `S` contains neither one nor a prime power.
So `1 - q` is not a unit of the integral Habiro ring `ℤ[q]^{n > 0}`, where its value at one is
zero, nor of the order-two completion `ℤ[q]^{2}`, where its value at `-1` is two. It is a unit of
`ℤ[q]^{6}`, with inverse `q ∑_{k ≥ 0} Φ₆ ^ k`: modulo `Φ₆ ^ (K + 1)` the inverse is the partial sum
`q ∑_{k ≤ K} Φ₆ ^ k`, as `(1 - q) q = 1 - Φ₆`.

At the order two, `1 - q` becomes a unit once `2` is inverted: as `1 - q = 2 - Φ₂`, its inverse in
`ℤ[1/2][q]^{2}` is `∑_{k ≥ 0} Φ₂ ^ k / 2 ^ (k + 1)`. This inverse does not come from `ℤ[q]^{2}`.
Similarly `2 - q = 1 - Φ₁` has the inverse `∑_{k ≥ 0} (q - 1) ^ k` at the order one.

For odd `m`, the alternating sum `∑_{i < m} (-1) ^ i q ^ i` is a unit of the completion at the
positive orders coprime to `2 m`. For `m = 3` it is `1 - q + q ^ 2 = Φ₆`.

Finally, the geometric series `∑ q ^ n` does not define an element of a cyclotomic completion
with a positive order: its partial sums are not Cauchy. When `S` contains one, as for the Habiro
ring, the partial sums have value `N` at one, and the usual manipulation of geometric series would
wrongly make the nonunit `1 - q` invertible.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Proposition 7.1 and Remark 7.1, pp. 1141–1142.
-/

public section

open Polynomial Filter
open scoped Ring

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-! ### The unit `1 - q` -/

/-- Over `ℤ`, `1 - q` is a unit of `ℤ[q]^S` exactly when `S` contains neither one nor a prime
power, since no prime is a unit of `ℤ`. -/
example {S : Set ℕ} : IsUnit (fromPoly ℤ S (1 - X)) ↔ ∀ n ∈ S, n ≠ 1 ∧ ¬IsPrimePow n := by
  rw [isUnit_fromPoly_one_sub_X_iff]
  refine forall₂_congr fun n _ ↦ and_congr_right fun _ ↦
    ⟨fun h hpp ↦ ?_, fun h hpp ↦ (h hpp).elim⟩
  exact (Nat.minFac_prime hpp.ne_one).ne_one (Nat.isUnit_iff.1 (Int.ofNat_isUnit.1 (h hpp)))

/-- `1 - q` is not a unit of the integral Habiro ring `ℤ[q]^{n > 0}`: its value at one is zero. -/
example : ¬IsUnit (fromPoly ℤ {n | 0 < n} (1 - X)) :=
  fun h ↦ (isUnit_fromPoly_one_sub_X_iff.1 h 1 (by simp)).1 rfl

/-- `1 - q` is not a unit of the order-two completion `ℤ[q]^{2}`: its value at `-1` is two. -/
example : ¬IsUnit (fromPoly ℤ {2} (1 - X)) := fun h ↦ by
  simpa [Nat.prime_two.minFac_eq, Int.isUnit_iff] using
    (isUnit_fromPoly_one_sub_X_iff.1 h 2 rfl).2 Nat.prime_two.isPrimePow

/-- `1 - q` is a unit of the order-six completion `ℤ[q]^{6}`: six is neither one nor a prime
power. -/
example : IsUnit (fromPoly ℤ {6} (1 - X)) :=
  isUnit_fromPoly_one_sub_X_iff.2 fun n hn ↦ by
    obtain rfl : n = 6 := hn
    exact ⟨by norm_num, fun h ↦ absurd h (by decide)⟩

/-! ### Inverses as convergent series -/

/-- The inverse of `1 - q` in `R[q]^{6}` is `q ∑_{k ≥ 0} Φ₆ ^ k`, since `(1 - q) q = 1 - Φ₆`. Modulo
`Φ₆ ^ (K + 1)` it is the partial sum `q ∑_{k ≤ K} Φ₆ ^ k`. -/
example (R : Type*) [CommRing R] :
    HasSum (fun k : ℕ ↦ fromPoly R {6} (X * cyclotomic 6 R ^ k)) (fromPoly R {6} (1 - X))⁻¹ʳ ∧
      ∀ K : ℕ, proj (⟨cyclotomic 6 R ^ (K + 1), cyclotomic_pow_mem_cycloIndex rfl (K + 1)⟩ :
        cycloIndex R {6}) (fromPoly R {6} (1 - X))⁻¹ʳ =
          AdjoinRoot.mk _ (X * ∑ k ∈ Finset.range (K + 1), cyclotomic 6 R ^ k) := by
  have h : (1 - X) * X + cyclotomic 6 R * 1 = 1 := by rw [cyclotomic_six]; ring
  have hu : IsUnit (fromPoly R {6} (1 - X)) := by
    rw [← C_1, isUnit_fromPoly_C_sub_X_iff]
    rintro n rfl
    simp [cyclotomic_six]
  refine ⟨?_, fun K ↦ ?_⟩
  · convert hasSum_ringInverse_fromPoly (Set.finite_singleton 6)
      (by rwa [cycloProd_singleton] : (1 - X) * X + cycloProd R _ * 1 = 1) using 5
    rw [cycloProd_singleton, mul_one]
  · rw [proj_ringInverse_fromPoly hu (cyclotomic_mem_cycloIndex rfl) h, Finset.mul_sum]
    simp only [mul_one]

/-- If `2` is a unit of `R`, for instance for `R = ℤ[1/2]`, then `1 - q` is a unit of `R[q]^{2}`, as
`Φ₂(1) = 2`. -/
theorem isUnit_fromPoly_one_sub_X_order_two {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    IsUnit (fromPoly R {2} (1 - X)) := by
  rw [← C_1, isUnit_fromPoly_C_sub_X_iff]
  rintro n rfl
  simpa [one_add_one_eq_two] using h2

section OrderTwo

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

private theorem one_sub_X_mul_add_cyclotomic_two_mul :
    (1 - X) * C (⅟2 : R) + cyclotomic 2 R * C ⅟2 = 1 := by
  have h2 : (2 : R[X]) * C ⅟2 = 1 := TauCeti.ofNat_mul_map_invOf_ofNat C 2
  rw [cyclotomic_two]
  linear_combination h2

/-- **The inverse of `1 - q` at the order two.** If `2` is invertible in `R`, for instance for
`R = ℤ[1/2]`, then the inverse of `1 - q` in `R[q]^{2}` is `∑_{k ≥ 0} Φ₂ ^ k / 2 ^ (k + 1)`. -/
theorem hasSum_ringInverse_fromPoly_one_sub_X_order_two :
    HasSum (fun k : ℕ ↦ fromPoly R {2} (C (⅟2 ^ (k + 1)) * cyclotomic 2 R ^ k))
      (fromPoly R {2} (1 - X))⁻¹ʳ := by
  convert hasSum_ringInverse_fromPoly (R := R) (Set.finite_singleton 2)
    (by rw [cycloProd_singleton]; exact one_sub_X_mul_add_cyclotomic_two_mul) using 3 with k
  rw [cycloProd_singleton, C_pow]
  ring

/-- The partial sums are inverses modulo the powers of `Φ₂`:
`(1 - q) ∑_{k ≤ K} Φ₂ ^ k / 2 ^ (k + 1) ≡ 1` modulo `Φ₂ ^ (K + 1)`. -/
example (K : ℕ) : cyclotomic 2 R ^ (K + 1) ∣
    (1 - X) * ∑ k ∈ Finset.range (K + 1), C (⅟2 ^ (k + 1)) * cyclotomic 2 R ^ k - 1 := by
  have hu := isUnit_fromPoly_one_sub_X_order_two (isUnit_of_invertible (2 : R))
  have h := proj_ringInverse_fromPoly hu (cyclotomic_mem_cycloIndex rfl)
    one_sub_X_mul_add_cyclotomic_two_mul (K + 1)
  have h1 := congrArg (proj (⟨cyclotomic 2 R ^ (K + 1),
    cyclotomic_pow_mem_cycloIndex rfl (K + 1)⟩ : cycloIndex R {2})) (Ring.mul_inverse_cancel _ hu)
  rw [map_mul, map_one, proj_fromPoly, h, ← map_mul, ← map_one (AdjoinRoot.mk _),
    AdjoinRoot.mk_eq_mk] at h1
  convert h1 using 4 with k
  rw [C_pow]
  ring

end OrderTwo

/-- The inverse of `1 - q` over `ℤ[1/2]` at the order two does not come from the integral
completion `ℤ[q]^{2}`, in which `1 - q` is not a unit. -/
example : (fromPoly (Localization.Away ((2 : ℕ) : ℤ)) {2} (1 - X))⁻¹ʳ ∉
    Set.range (map (algebraMap ℤ (Localization.Away ((2 : ℕ) : ℤ))) {2}) := by
  rintro ⟨x, hx⟩
  have hinj : Function.Injective (algebraMap ℤ (Localization.Away ((2 : ℕ) : ℤ))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show ((2 : ℕ) : ℤ) ≠ 0 by norm_num))
  have hmul : fromPoly ℤ {2} (1 - X) * x = 1 := map_injective hinj {2} <| by
    rw [map_mul, map_one, hx, map_fromPoly]
    simpa using Ring.mul_inverse_cancel _
      (isUnit_fromPoly_one_sub_X_order_two (R := Localization.Away ((2 : ℕ) : ℤ))
        (by simpa using isUnit_natCast_localizationAway_self 2))
  simpa [Nat.prime_two.minFac_eq, Int.isUnit_iff] using
    (isUnit_fromPoly_one_sub_X_iff.1 (IsUnit.of_mul_eq_one _ hmul) 2 rfl).2 Nat.prime_two.isPrimePow

/-- `2 - q` is a unit of `R[q]^{1}`, as `Φ₁(2) = 1`, and its inverse is the geometric series
`∑_{k ≥ 0} (q - 1) ^ k`. Over `ℤ` it is not a unit of `ℤ[q]^{1, 2}`, as `Φ₂(2) = 3` is not a unit.
-/
example (R : Type*) [CommRing R] :
    HasSum (fun k : ℕ ↦ fromPoly R {1} ((X - 1) ^ k)) (fromPoly R {1} (C 2 - X))⁻¹ʳ ∧
      IsUnit (fromPoly R {1} (C 2 - X)) ∧ ¬IsUnit (fromPoly ℤ {1, 2} (C 2 - X)) := by
  have hdiv : (X - 1 : R[X]) /ₘ (X - C 2) = 1 := by
    nontriviality R
    exact (div_modByMonic_unique 1 1 (monic_X_sub_C 2)
      ⟨by rw [← one_add_one_eq_two, C_add, C_1]; ring, by simp⟩).1
  refine ⟨?_, isUnit_fromPoly_C_sub_X_iff.2 ?_, fun h ↦ ?_⟩
  · have h1 : (cycloProd R (Set.finite_singleton 1)).eval 2 = (1 : Rˣ) := by
      simp only [cycloProd_singleton, cyclotomic_one, eval_sub, eval_X, eval_one, Units.val_one]
      norm_num
    simpa [hdiv] using hasSum_ringInverse_fromPoly_C_sub_X (Set.finite_singleton 1) h1
  · rintro n rfl
    simp only [cyclotomic_one, eval_sub, eval_X, eval_one]
    norm_num
  · simpa [Int.isUnit_iff] using isUnit_fromPoly_C_sub_X_iff.1 h 2 (by simp)

/-! ### Alternating sums -/

/-- For odd `m`, the alternating sum `∑_{i < m} (-1) ^ i q ^ i` is a unit of the completion at the
positive orders coprime to `2 m`. -/
example {m : ℕ} (hm : Odd m) :
    IsUnit (fromPoly ℤ {n | 0 < n ∧ n.Coprime (2 * m)}
      (∑ i ∈ Finset.range m, (-1) ^ i * X ^ i)) := by
  have := isUnit_fromPoly_sum_neg_X_pow (R := ℤ) (S := {n | 0 < n ∧ n.Coprime (2 * m)}) hm
    fun n hn ↦ hn.2
  rwa [Finset.sum_congr rfl fun i _ ↦ neg_pow (X : ℤ[X]) i] at this

/-- For `m = 3`, the alternating sum `1 - q + q ^ 2`, which is `Φ₆`, is a unit on the orders
coprime to `6`. -/
example : IsUnit (fromPoly ℤ {n | n.Coprime 6} (1 - X + X ^ 2)) := by
  have := isUnit_fromPoly_sum_neg_X_pow (R := ℤ) (S := {n | n.Coprime 6}) (m := 3) ⟨1, rfl⟩
    fun n hn ↦ hn
  convert this using 2
  simp [Finset.sum_range_succ]
  ring

/-! ### The geometric series -/

/-- The partial sums of the geometric series `∑ q ^ n` have value `N` at one. -/
example {S : Set ℕ} (h1 : 1 ∈ S) (N : ℕ) :
    proj ⟨cyclotomic 1 ℤ, cyclotomic_mem_cycloIndex h1⟩
      (fromPoly ℤ S (∑ i ∈ Finset.range N, X ^ i)) = N := by
  simp [proj_cyclotomic_one_fromPoly_X h1]

/-- Over a nonzero ring, the geometric series `∑ q ^ n` does not define an element of a cyclotomic
completion with a positive order `n`: its partial sums are not Cauchy, since consecutive ones
differ by the unit `q ^ N`, which is nonzero modulo `Φ_n`. -/
example {R : Type*} [CommRing R] [Nontrivial R] {S : Set ℕ} {n : ℕ} (hn : n ∈ S) (hpos : 0 < n) :
    ¬CauchySeq fun N ↦ fromPoly R S (∑ i ∈ Finset.range N, X ^ i) := by
  intro h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  -- The residue modulo `Φ_n` is locally constant, so it is eventually that of the limit.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually
    ((isLocallyConstant_proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ : cycloIndex R S)
      ).isOpen_fiber _ |>.mem_nhds rfl))
  have h₁ := hN (N + 1) (by omega)
  rw [Finset.sum_range_succ, map_add, map_add, hN N le_rfl, add_eq_left] at h₁
  have : Nontrivial (AdjoinRoot (cyclotomic n R)) :=
    (AdjoinRoot.nontrivial_iff_of_monic (cyclotomic.monic n R)).mpr
      (degree_cyclotomic_pos n R hpos)
  exact ((isUnit_fromPoly_X.pow N).map _).ne_zero (by rwa [map_pow] at h₁)

end TauCeti.Examples
