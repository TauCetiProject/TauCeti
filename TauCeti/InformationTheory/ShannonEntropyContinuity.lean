/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Audenaert's continuity bound for the Shannon entropy

For probability vectors `p` and `q` on a finite type `ι` with `n` elements, write
`H(p) = ∑ i, negMulLog (p i)` for the Shannon entropy in nats and
`λ = (∑ i, |p i - q i|) / 2` for the total variation distance. **Audenaert's bound** is

`|H(p) - H(q)| ≤ λ * log (n - 1) + binEntropy λ`.

It is sharp: `p = (1 - λ, λ / (n - 1), …, λ / (n - 1))` and `q = (1, 0, …, 0)` attain it. For
`n = 1` both sides vanish, since then `p = q` and `log 0 = 0`; for `n = 0` there is no
probability vector.

## Main results

* `TauCeti.abs_sub_shannon_le`: Audenaert's bound.

## Proof

Write `m = min p q`, `a = p - m` and `b = q - m`, so that `a` and `b` are nonnegative with
disjoint supports and both have total mass `λ`, while `m` has mass `1 - λ`. Subadditivity of
`negMulLog` (`Real.negMulLog_add_le`) gives `H(q) ≤ ∑ negMulLog m + ∑ negMulLog b`, and the mixing
bound `Real.sum_negMulLog_add_sum_negMulLog_le` gives
`∑ negMulLog m + ∑ negMulLog a ≤ H(p) + binEntropy λ`. Subadditivity again gives
`negMulLog λ ≤ ∑ negMulLog a`, and the support of `b` misses the support of `a`, so it has at most
`n - 1` points when `λ > 0` and `Real.sum_negMulLog_le` gives
`∑ negMulLog b ≤ negMulLog λ + λ * log (n - 1)`. This is a coupling-free form of the proof of
Watrous through a coupling of `p` and `q` that disagrees with probability `λ`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Theorem 5.14, p. 261.
* K. M. R. Audenaert, *A sharp continuity estimate for the von Neumann entropy*, J. Phys. A 40
  (2007), 8127–8136.
-/

public section

open Finset Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/- One half of Audenaert's bound: `H(q) - H(p) ≤ λ * log (n - 1) + binEntropy λ`. -/
private theorem sum_negMulLog_sub_sum_negMulLog_le {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    ∑ i, negMulLog (q i) - ∑ i, negMulLog (p i) ≤
      (∑ i, |p i - q i|) / 2 * log (Fintype.card ι - 1) +
        binEntropy ((∑ i, |p i - q i|) / 2) := by
  set T := (∑ i, |p i - q i|) / 2
  -- `p = m + a` and `q = m + b` with `m = min p q`; `a` and `b` have disjoint supports.
  set m : ι → ℝ := fun i ↦ min (p i) (q i)
  set a : ι → ℝ := fun i ↦ p i - m i
  set b : ι → ℝ := fun i ↦ q i - m i
  have hm (i : ι) : 0 ≤ m i := le_min (hp i) (hq i)
  have ha (i : ι) : 0 ≤ a i := sub_nonneg.2 (min_le_left _ _)
  have hb (i : ι) : 0 ≤ b i := sub_nonneg.2 (min_le_right _ _)
  have hab (i : ι) : |p i - q i| = a i + b i ∧ (a i = 0 ∨ b i = 0) := by
    simp only [a, b, m]
    rcases le_total (p i) (q i) with h | h
    · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact ⟨by ring, .inl (sub_self _)⟩
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
      exact ⟨by ring, .inr (sub_self _)⟩
  have hsab : ∑ i, a i + ∑ i, b i = 2 * T := by
    rw [← sum_add_distrib, sum_congr rfl fun i _ ↦ (hab i).1.symm]
    ring
  have hdiff : ∑ i, a i = ∑ i, b i := by
    simp only [a, b, sum_sub_distrib]
    linarith
  have hsa : ∑ i, a i = T := by linarith
  have hsb : ∑ i, b i = T := by linarith
  have hma : ∑ i, m i + ∑ i, a i = 1 := by simp [a, hp1]
  -- `H(q) ≤ ∑ negMulLog m + ∑ negMulLog b`, by subadditivity of `negMulLog`.
  have hA : ∑ i, negMulLog (q i) ≤ ∑ i, negMulLog (m i) + ∑ i, negMulLog (b i) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ by simpa [b] using negMulLog_add_le (hm i) (hb i)
  -- `∑ negMulLog m + ∑ negMulLog a ≤ H(p) + binEntropy λ`, the mixing bound.
  have hB := sum_negMulLog_add_sum_negMulLog_le hm ha hma
  simp only [a, add_sub_cancel] at hB
  have hsm : ∑ i, m i = 1 - T := by linarith
  rw [hsm, binEntropy_one_sub] at hB
  -- `negMulLog λ ≤ ∑ negMulLog a`, by subadditivity of `negMulLog`.
  have hC : negMulLog T ≤ ∑ i, negMulLog (a i) := hsa ▸ le_sum_of_subadditive_on_pred
    negMulLog (0 ≤ ·) negMulLog_zero.le (fun _ _ hx hy ↦ negMulLog_add_le hx hy)
    (fun _ _ ↦ add_nonneg) a fun i _ ↦ ha i
  -- `∑ negMulLog b ≤ negMulLog λ + λ * log (n - 1)`, since `b` vanishes where `a` does not.
  have hD : ∑ i, negMulLog (b i) ≤ negMulLog T + T * log (Fintype.card ι - 1) := by
    rcases (hsa ▸ sum_nonneg fun i _ ↦ ha i : 0 ≤ T).eq_or_lt with h0 | hpos
    · have hb0 (i : ι) : b i = 0 :=
        (sum_eq_zero_iff_of_nonneg fun i _ ↦ hb i).1 (hsb.trans h0.symm) i (mem_univ i)
      simp [hb0, ← h0]
    obtain ⟨j, -, hj⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ ↦ 0) (g := a) (by simpa [hsa])
    rw [← hsb]
    exact sum_negMulLog_le_of_eq_zero hb ((hab j).2.resolve_left hj.ne')
  linarith

/-- **Audenaert's continuity bound for the Shannon entropy**, in nats: for probability vectors
`p` and `q` on a finite type with `n` elements and `λ = (∑ i, |p i - q i|) / 2`,
`|H(p) - H(q)| ≤ λ * log (n - 1) + binEntropy λ`, where `H(p) = ∑ i, negMulLog (p i)`. For
`n = 1` both sides are `0`. -/
theorem abs_sub_shannon_le {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    |∑ i, negMulLog (p i) - ∑ i, negMulLog (q i)| ≤
      (∑ i, |p i - q i|) / 2 * log (Fintype.card ι - 1) +
        binEntropy ((∑ i, |p i - q i|) / 2) := by
  have hsymm : ∑ i, |q i - p i| = ∑ i, |p i - q i| := sum_congr rfl fun i _ ↦ abs_sub_comm _ _
  refine abs_sub_le_iff.2 ⟨?_, sum_negMulLog_sub_sum_negMulLog_le hp hq hp1 hq1⟩
  simpa only [hsymm] using sum_negMulLog_sub_sum_negMulLog_le hq hp hq1 hp1

end TauCeti
