/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LocalPrimeSum
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum

/-!
# Local gains for capped prime sums

The gain at a prime sums its local contribution to the prime sums at the distinguished
places and to the sums at the cap orders at all places. Its logarithmically weighted sum
recovers the corresponding combination of global prime sums. The exact support restriction
matters when the same gains are removed by a rational normalizing factor: a prime at the
cutoff contributes nothing, even if it does not split.

The normalization is that of `New.Data.localPrimeSum` and `New.Data.primeSum_eq_sum_localPrimeSum`
in `New/UpperBound/Size/ShortColumns.lean` and of the gain in `New/Reduction/ShortAndEnough.lean`
of lsernau/grh-lean at revision `72fead1`.
-/

public section

open Finset ArithmeticFunction

namespace TauCeti.OneSidedBound.Parameters

/-- The local contribution at `p` to the prime sum of order `y` at `τ`, in units of `2 log p`.
The cap at a prime power `n` is read at the same signed partner as in `placePrimeSum`. -/
noncomputable def placeLocalPrimeSum (P : Parameters) (s p : ℕ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (y : ℝ) (τ : (ZMod (P.q₁ s))ˣ) : ℝ :=
  localPrimeSum P.d p fun n ↦ max (y / n - κ (P.placeOfInt s (-(n : ℤ)) * τ)) 0

/-- The placewise local sum is `localPrimeSum` applied to the signed-partner cap kernel. -/
theorem placeLocalPrimeSum_def (P : Parameters) (s p : ℕ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (y : ℝ) (τ : (ZMod (P.q₁ s))ˣ) :
    P.placeLocalPrimeSum s p κ y τ =
      localPrimeSum P.d p (fun n ↦ max (y / n - κ (P.placeOfInt s (-(n : ℤ)) * τ)) 0) := (rfl)

private theorem placePrimeKernel_eq_zero (P : Parameters) {s n : ℕ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {y c : ℝ} (τ : (ZMod (P.q₁ s))ˣ)
    (hn : 0 < n) (hy : y ≤ n * c) (hκ : c ≤ κ (P.placeOfInt s (-(n : ℤ)) * τ)) :
    max (y / n - κ (P.placeOfInt s (-(n : ℤ)) * τ)) 0 = 0 := by
  have h : y / (n : ℝ) ≤ c := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    (by simpa only [mul_comm (n : ℝ) c] using hy)
  exact max_eq_right (sub_nonpos.mpr (h.trans hκ))

/-- A place contributes nothing at a split prime. -/
@[simp] theorem placeLocalPrimeSum_eq_zero_of_legendreSym_eq_one (P : Parameters) {s p : ℕ}
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (y : ℝ) (τ : (ZMod (P.q₁ s))ˣ)
    (hp : legendreSym P.d p = 1) : P.placeLocalPrimeSum s p κ y τ = 0 := by
  simp [placeLocalPrimeSum_def, hp]

/-- If every cap is at least `c ≥ 0`, primes at or above the cutoff `X` have zero local
contribution at orders at most `X * c`. -/
theorem placeLocalPrimeSum_eq_zero_of_cutoff_le (P : Parameters) {s p X : ℕ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {y c : ℝ} (τ : (ZMod (P.q₁ s))ˣ)
    (hp : X ≤ p) (hc : 0 ≤ c) (hκ : ∀ σ, c ≤ κ σ) (hy : y ≤ X * c) :
    P.placeLocalPrimeSum s p κ y τ = 0 := by
  rw [placeLocalPrimeSum_def]
  by_cases hp0 : p = 0
  · subst p
    simp [localPrimeSum_def, legendreSym, P.prime_d.ne_zero.symm]
  refine localPrimeSum_eq_zero_of_lt_prime (N := X - 1) (by omega : X - 1 < p) ?_
  intro e _ he
  have hXp : X ≤ p ^ e := by omega
  exact P.placePrimeKernel_eq_zero τ (by omega)
    (hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hXp) hc)) (hκ _)

/-- Decompose a capped prime sum into local sums without truncating the local exponents.
If the smallest cap is at least `c`, the order bound kills all terms beyond `N`. -/
theorem placePrimeSum_eq_sum_placeLocalPrimeSum (P : Parameters) {s N : ℕ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {y c : ℝ} (τ : (ZMod (P.q₁ s))ˣ)
    (hc : 0 ≤ c) (hκ : ∀ σ, c ≤ κ σ) (hy : y ≤ ((N : ℝ) + 1) * c) :
    P.placePrimeSum s N κ y τ =
      ∑ p ∈ Nat.primesLE N, (2 * Real.log p) * P.placeLocalPrimeSum s p κ y τ := by
  have hone (n : ℕ) : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  simp only [placePrimeSum_def, placeLocalPrimeSum_def, primeWeight_def, hone, ite_true]
  refine sum_vonMangoldt_mul_one_sub_legendreSym_eq_sum_localPrimeSum P.d le_rfl ?_
  intro n hn _
  have hNn : (N : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  exact P.placePrimeKernel_eq_zero τ (Nat.zero_lt_of_lt hn)
    (hy.trans (mul_le_mul_of_nonneg_right hNn hc)) (hκ _)

/-- The gain at `p` of `m` lifts: each lift contributes the sum at order `a` over the distinguished
places `A` and `k` copies of the sum at the cap orders over all places. -/
noncomputable def thetaLiftGain (P : Parameters) (s p : ℕ) (A : Finset (ZMod (P.q₁ s))ˣ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (a : ℝ) (m k : ℕ) : ℝ :=
  m * ((∑ τ ∈ A, P.placeLocalPrimeSum s p κ a τ) +
    k * ∑ τ, P.placeLocalPrimeSum s p κ (κ τ) τ)

/-- Expand the gain into its two place sums, before rounding or deducting any losses. -/
theorem thetaLiftGain_def (P : Parameters) (s p : ℕ) (A : Finset (ZMod (P.q₁ s))ˣ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (a : ℝ) (m k : ℕ) :
    P.thetaLiftGain s p A κ a m k = m * ((∑ τ ∈ A, P.placeLocalPrimeSum s p κ a τ) +
      k * ∑ τ, P.placeLocalPrimeSum s p κ (κ τ) τ) := (rfl)

/-- No gain is charged at a split prime, at any order. -/
@[simp] theorem thetaLiftGain_eq_zero_of_legendreSym_eq_one (P : Parameters) {s p : ℕ}
    (A : Finset (ZMod (P.q₁ s))ˣ) (κ : (ZMod (P.q₁ s))ˣ → ℝ) (a : ℝ) (m k : ℕ)
    (hp : legendreSym P.d p = 1) : P.thetaLiftGain s p A κ a m k = 0 := by
  simp [thetaLiftGain_def, hp]

/-- The gain vanishes at or above the second cutoff when all the orders are at most the
cutoff times the common lower bound for the caps. -/
theorem thetaLiftGain_eq_zero_of_cutoff_le (P : Parameters) {s p X : ℕ}
    (A : Finset (ZMod (P.q₁ s))ˣ) {κ : (ZMod (P.q₁ s))ˣ → ℝ} {a c : ℝ} (m k : ℕ)
    (hp : X ≤ p) (hc : 0 ≤ c) (hκ : ∀ σ, c ≤ κ σ)
    (ha : a ≤ X * c) (hcap : ∀ σ, κ σ ≤ X * c) : P.thetaLiftGain s p A κ a m k = 0 := by
  simp [thetaLiftGain_def, P.placeLocalPrimeSum_eq_zero_of_cutoff_le _ hp hc hκ ha,
    fun τ ↦ P.placeLocalPrimeSum_eq_zero_of_cutoff_le τ hp hc hκ (hcap τ)]

/-- The logarithmically weighted gain, summed over the nonsplit primes strictly below `X`,
recovers the sum of the global capped prime sums, with both of their multiplicities. -/
theorem sum_mul_log_mul_thetaLiftGain (P : Parameters) {s X N : ℕ}
    (A : Finset (ZMod (P.q₁ s))ˣ) {κ : (ZMod (P.q₁ s))ˣ → ℝ} {a c : ℝ} (m k : ℕ)
    (hXN : X ≤ N + 1) (hc : 0 ≤ c) (hκ : ∀ σ, c ≤ κ σ)
    (ha : a ≤ X * c) (hcap : ∀ σ, κ σ ≤ X * c) :
    (∑ p ∈ (Nat.primesLE X).filter (fun p ↦ p < X ∧ legendreSym P.d p ≠ 1),
      (2 * Real.log p) * P.thetaLiftGain s p A κ a m k) =
      m * ((∑ τ ∈ A, P.placePrimeSum s N κ a τ) + k * ∑ τ, P.placePrimeSum s N κ (κ τ) τ) := by
  have hsub : (Nat.primesLE X).filter (fun p ↦ p < X ∧ legendreSym P.d p ≠ 1) ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hp, hpX, _⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primesLE hp⟩
  rw [sum_subset hsub (fun p hp hp' ↦ ?_)]
  · have hscale : (X : ℝ) * c ≤ ((N : ℝ) + 1) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hXN) hc
    simp_rw [P.placePrimeSum_eq_sum_placeLocalPrimeSum _ hc hκ (ha.trans hscale)]
    have hweights (τ : (ZMod (P.q₁ s))ˣ) :=
      P.placePrimeSum_eq_sum_placeLocalPrimeSum τ hc hκ ((hcap τ).trans hscale)
    simp only [hweights, thetaLiftGain_def, mul_left_comm (2 * Real.log _) (m : ℝ), mul_add,
      mul_left_comm (2 * Real.log _) (k : ℝ), mul_sum, sum_add_distrib]
    rw [sum_comm (s := Nat.primesLE N) (t := A), sum_comm (s := Nat.primesLE N) (t := univ)]
  · by_cases hpX : p < X
    · have hsplit : legendreSym P.d p = 1 := by
        by_contra! h
        exact hp' (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpX.le, Nat.prime_of_mem_primesLE hp⟩,
          hpX, h⟩)
      simp [hsplit]
    · simp [P.thetaLiftGain_eq_zero_of_cutoff_le A m k (le_of_not_gt hpX) hc hκ ha hcap]

end TauCeti.OneSidedBound.Parameters
