/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Units

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Laurent

/-!
# Units of integral cyclotomic completions

Over `ℤ`, `1 - q` is a unit of `ℤ[q]^S` exactly when `S` contains neither one nor a prime power.
So `1 - q` is not a unit of the integral Habiro ring `ℤ[q]^{n > 0}`, where its value at one is
zero, nor of the order-two completion `ℤ[q]^{2}`, where its value at `-1` is two. It is a unit of
`ℤ[q]^{6}`, with inverse `q ∑_{k ≥ 0} Φ₆ ^ k`: modulo `Φ₆ ^ (K + 1)` the inverse is the partial sum
`q ∑_{k ≤ K} Φ₆ ^ k`, as `(1 - q) q = 1 - Φ₆`.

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

/-- The inverse of `1 - q` in `ℤ[q]^{6}` is `q ∑_{k ≥ 0} Φ₆ ^ k`: modulo `Φ₆ ^ (K + 1)` it is the
partial sum `q ∑_{k ≤ K} Φ₆ ^ k`, since `(1 - q) q ∑_{k ≤ K} Φ₆ ^ k = 1 - Φ₆ ^ (K + 1)`. -/
example (K : ℕ) {u : CycloCompletion ℤ {6}} (hu : fromPoly ℤ {6} (1 - X) * u = 1) :
    proj (⟨cyclotomic 6 ℤ ^ (K + 1), cyclotomic_pow_mem_cycloIndex rfl (K + 1)⟩ : cycloIndex ℤ {6})
      u = AdjoinRoot.mk _ (X * ∑ k ∈ Finset.range (K + 1), cyclotomic 6 ℤ ^ k) := by
  have hmul : AdjoinRoot.mk (cyclotomic 6 ℤ ^ (K + 1)) (1 - X) *
      AdjoinRoot.mk _ (X * ∑ k ∈ Finset.range (K + 1), cyclotomic 6 ℤ ^ k) = 1 := by
    rw [← map_mul, ← mul_assoc,
      show (1 - X) * X = 1 - cyclotomic 6 ℤ by rw [cyclotomic_six]; ring, mul_neg_geom_sum,
      map_sub, map_one, AdjoinRoot.mk_self, sub_zero]
  have hu' := congr_arg (proj
    (⟨cyclotomic 6 ℤ ^ (K + 1), cyclotomic_pow_mem_cycloIndex rfl (K + 1)⟩ : cycloIndex ℤ {6})) hu
  rw [map_mul, map_one, proj_fromPoly] at hu'
  exact left_inv_eq_right_inv (by rwa [mul_comm] at hu') hmul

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
