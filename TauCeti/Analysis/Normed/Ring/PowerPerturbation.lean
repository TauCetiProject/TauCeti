/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Ring.GeomSum

/-!
# Powers of a perturbed element of a seminormed ring

If the powers `c ^ k`, `k ≤ n`, of an element of a seminormed ring are bounded by `K`, then a
perturbation `c + b` with `‖b‖ ≤ L` has `‖(c + b) ^ n‖ ≤ K (1 + K L) ^ n`
(`TauCeti.norm_add_pow_le_mul_one_add_mul_pow`). The ring need not be commutative, and no bound on
`c` itself beyond the bound on its powers is used, so `‖c‖` may exceed `1`.

The proof writes `(c + b) ^ m - c ^ m` as the telescoping sum
`∑_{k < m} (c + b) ^ k * b * c ^ (m - 1 - k)` (`TauCeti.sum_range_pow_mul_sub_mul_pow`) and runs a
discrete Gronwall argument over `m ≤ n`. For the operators `1 + τ A` and `C τ + B τ` of a
time-stepping scheme with `‖B τ‖ ≤ L τ` and `n τ ≤ T` this gives the bound `K e^(K L T)`, uniform in
the step `τ`: a perturbation of size `O(τ)` preserves stability.

At the identity, subtracting the linear term gives a quadratic remainder.
`TauCeti.norm_pow_sub_one_sub_nsmul_le` gives an explicit bound in the radius and exponent.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, 1996, Theorem 4.3 (stated there without proof).
-/

public section

namespace TauCeti

open Finset

/-- **Perturbation of power-bounded elements.** In a seminormed ring, if `‖c ^ k‖ ≤ K` for every
`k ≤ n` and `‖b‖ ≤ L`, then `‖(c + b) ^ n‖ ≤ K * (1 + K * L) ^ n`. -/
theorem norm_add_pow_le_mul_one_add_mul_pow {R : Type*} [SeminormedRing R] (c b : R) (n : ℕ)
    {K L : ℝ} (hc : ∀ k ≤ n, ‖c ^ k‖ ≤ K) (hb : ‖b‖ ≤ L) :
    ‖(c + b) ^ n‖ ≤ K * (1 + K * L) ^ n := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hc 0 n.zero_le)
  have hL : 0 ≤ L := (norm_nonneg _).trans hb
  set q : ℝ := 1 + K * L with hq
  -- Strong induction on `m ≤ n`: the telescoping identity bounds `‖(c + b) ^ m‖` by `K` plus the
  -- bounds already proved for the lower powers.
  suffices h : ∀ m ≤ n, ‖(c + b) ^ m‖ ≤ K * q ^ m from h n le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hgeom : (∑ k ∈ range m, q ^ k) * (q - 1) = q ^ m - 1 := geom_sum_mul q m
    calc ‖(c + b) ^ m‖ = ‖c ^ m + ∑ k ∈ range m, (c + b) ^ k * b * c ^ (m - 1 - k)‖ := by
          have h := sum_range_pow_mul_sub_mul_pow (c + b) c m
          rw [add_sub_cancel_left] at h
          rw [h, add_sub_cancel]
      _ ≤ ‖c ^ m‖ + ∑ k ∈ range m, ‖(c + b) ^ k * b * c ^ (m - 1 - k)‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ ≤ K + ∑ k ∈ range m, K * q ^ k * L * K := by
          refine add_le_add (hc m hm) (sum_le_sum fun k hk ↦ norm_mul₃_le.trans ?_)
          have hk : k < m := mem_range.mp hk
          gcongr
          exacts [ih k hk (by omega), hc _ (by omega)]
      _ = K * q ^ m := by
          have hsum : ∑ k ∈ range m, K * q ^ k * L * K =
              K * ((∑ k ∈ range m, q ^ k) * (q - 1)) := by
            rw [sum_mul, mul_sum]
            refine sum_congr rfl fun k _ ↦ ?_
            rw [hq]
            ring
          rw [hsum, hgeom]
          ring

/-- A uniform quadratic remainder bound for the linear approximation of a power at one. -/
theorem norm_pow_sub_one_sub_nsmul_le {R : Type*} [SeminormedRing R] (x : R) {r : ℝ}
    (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖x ^ n - 1 - n • (x - 1)‖ ≤ (n : ℝ) ^ 2 * r ^ n * ‖x - 1‖ ^ 2 := by
  have : 0 ≤ r := zero_le_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : x ^ (n + 1) - 1 - (n + 1) • (x - 1) =
        (x ^ n - 1 - n • (x - 1)) * x + n • ((x - 1) * (x - 1)) := by
      simp only [pow_succ, succ_nsmul, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc,
        nsmul_sub]
      abel
    calc
      _ ≤ ‖x ^ n - 1 - n • (x - 1)‖ * ‖x‖ + n * ‖x - 1‖ ^ 2 := by
        rw [hrec]
        refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
        exact (norm_nsmul_le ..).trans (by rw [sq]; gcongr; exact norm_mul_le _ _)
      _ ≤ ((n : ℝ) ^ 2 * r ^ n * ‖x - 1‖ ^ 2) * r + n * ‖x - 1‖ ^ 2 := by gcongr
      _ ≤ ((n : ℝ) ^ 2 + n) * r ^ (n + 1) * ‖x - 1‖ ^ 2 := by
        have := one_le_pow₀ hr (n := n + 1)
        calc
          _ ≤ ((n : ℝ) ^ 2 * r ^ n * ‖x - 1‖ ^ 2) * r +
              (n * ‖x - 1‖ ^ 2) * r ^ (n + 1) := by
                exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) this)
          _ = _ := by ring
      _ ≤ _ := by push_cast; gcongr; nlinarith

end TauCeti
