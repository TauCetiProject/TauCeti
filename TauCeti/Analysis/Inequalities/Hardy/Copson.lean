/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Inequalities.Hardy.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.Absorb
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Copson's inequality for tails of series

For `p > 1` and a sequence `a` in `ℝ≥0∞`, the tails `Tₙ = ∑_{k ≥ n} a k` satisfy Copson's
inequality

`∑ₙ Tₙ ^ p ≤ p ^ p ∑ₙ ((n + 1) aₙ) ^ p`,

with strict inequality when `a ≠ 0` and the right side is finite, and the constant `p ^ p` is best
possible. The indices start at `0`, so `n + 1` is the index from `1` of the source.

## Main results

* `TauCeti.tsum_copson_le`: Copson's inequality for every sequence in `ℝ≥0∞`, for `p ≥ 1`.
* `TauCeti.tsum_copson_lt`: the strict inequality for nonzero `a` with finite right side.
* `TauCeti.tsum_copson_sharp`: for `p > 0`, every constant `c < p ^ p` fails for some sequence with
  finite right side.

## Proof route

Duality with Hardy's inequality (Hardy–Littlewood–Pólya, pp. 246–247). Summation by parts
(`ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul`) turns `∑ₙ uₙ Tₙ` into
`∑ₘ (∑_{n ≤ m} uₙ) aₘ`, which Hölder's inequality bounds by `(∑ ((m + 1) aₘ) ^ p) ^ (1 / p)` times
the `ℓ^q` norm of the Hardy averages of `u`, `q = p / (p - 1)`; Hardy's inequality
`TauCeti.tsum_hardy_lt` for the exponent `q` bounds that norm by `p ‖u‖_q`. The `ℓ^p` duality
`ENNReal.rpow_tsum_le_of_forall_tsum_mul_le` then gives the non-strict inequality. For the strict
one, take `u = T ^ (p - 1)`: with `S = ∑ Tₙ ^ p` and `C = ∑ ((n + 1) aₙ) ^ p`, the strict Hardy
inequality gives `S < p C ^ (1 / p) S ^ (1 - 1 / p)`, and the factor `S ^ (1 - 1 / p)` is absorbed
(`ENNReal.lt_rpow_mul_of_lt_mul_rpow_mul_rpow`).

For the best constant, take `aₙ = (n + 1) ^ (-s) - (n + 2) ^ (-s)` with `s > 1 / p`, whose tails are
`Tₙ = (n + 1) ^ (-s)`. Since `(n + 1) aₙ ≤ s (n + 1) ^ (-s)`, the ratio of the two sums is at least
`s ^ (-p)`, which tends to `p ^ p` as `s → 1 / p`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 331, p. 246 (with the best constant), and its proof, pp. 246–247.
-/

public section

open Filter Finset
open scoped ENNReal Topology

namespace TauCeti

/-- Pairing `u` with the tails of `a` is at most the `ℓᵖ` norm of `((n + 1) aₙ)` times the
`ℓ^q` norm of the Hardy averages of `u`, for conjugate exponents `p` and `q`. -/
private theorem tsum_mul_tail_le {p q : ℝ} (hpq : p.HolderConjugate q) (u a : ℕ → ℝ≥0∞) :
    ∑' n, u n * ∑' k, a (n + k) ≤ (∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p) ^ (1 / p) *
      (∑' n : ℕ, ((∑ k ∈ range (n + 1), u k) / ((n : ℝ≥0∞) + 1)) ^ q) ^ (1 / q) := by
  rw [ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul]
  refine le_trans (le_of_eq (tsum_congr fun m ↦ ?_)) (ENNReal.inner_le_Lp_mul_Lq_tsum _ _ hpq)
  rw [mul_comm (_ + 1) (a m), mul_assoc, ENNReal.mul_div_cancel (by positivity) (by simp),
    mul_comm]

/-- **Copson's inequality.** For `p ≥ 1` and every sequence `a` in `ℝ≥0∞`, the tails satisfy
`∑ₙ (∑_{k ≥ n} a k) ^ p ≤ p ^ p ∑ₙ ((n + 1) aₙ) ^ p`. -/
theorem tsum_copson_le {p : ℝ} (hp : 1 ≤ p) (a : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (∑' k, a (n + k)) ^ p ≤
      ENNReal.ofReal (p ^ p) * ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p := by
  -- For `p = 1` both sides are equal, by summation by parts with `u = 1`.
  rcases hp.eq_or_lt with rfl | hp
  · simpa only [ENNReal.rpow_one, Real.rpow_one, ENNReal.ofReal_one, one_mul, sum_const,
      card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using
      (ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul (fun _ ↦ 1) a).le
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp0 : 0 < p := hpq.pos
  set q := p / (p - 1)
  set C := ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p
  -- By duality, it suffices to pair the tails with every `g` in `ℓ^q`.
  have h : (∑' n, (∑' k, a (n + k)) ^ p) ^ p⁻¹ ≤ ENNReal.ofReal p * C ^ p⁻¹ := by
    refine ENNReal.rpow_tsum_le_of_forall_tsum_mul_le hpq fun g hg ↦ ?_
    rcases eq_or_ne g 0 with rfl | hg0
    · simp
    calc ∑' n, (∑' k, a (n + k)) * g n = ∑' n, g n * ∑' k, a (n + k) :=
          tsum_congr fun n ↦ mul_comm _ _
      _ ≤ C ^ (1 / p) *
            (∑' n : ℕ, ((∑ k ∈ range (n + 1), g k) / ((n : ℝ≥0∞) + 1)) ^ q) ^ (1 / q) :=
          tsum_mul_tail_le hpq g a
      _ ≤ C ^ (1 / p) * (ENNReal.ofReal p * (∑' n, g n ^ q) ^ (1 / q)) := by
          gcongr
          exact (rpow_tsum_hardy_lt hpq hg0 hg).le
      _ = _ := by rw [one_div, one_div, ← mul_assoc, mul_comm (C ^ p⁻¹)]
  rwa [ENNReal.rpow_inv_le_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.rpow_inv_rpow hp0.ne', ENNReal.ofReal_rpow_of_nonneg hp0.le hp0.le] at h

/-- **Copson's inequality, strict form.** For `p > 1` and a nonzero sequence `a` in `ℝ≥0∞` with
`∑ₙ ((n + 1) aₙ) ^ p < ∞`, `∑ₙ (∑_{k ≥ n} a k) ^ p < p ^ p ∑ₙ ((n + 1) aₙ) ^ p`. -/
theorem tsum_copson_lt {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ≥0∞}
    (ha : ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p ≠ ⊤) (ha0 : a ≠ 0) :
    ∑' n : ℕ, (∑' k, a (n + k)) ^ p <
      ENNReal.ofReal (p ^ p) * ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < p / (p - 1) := hpq.symm.pos
  set q := p / (p - 1)
  set S := ∑' n : ℕ, (∑' k, a (n + k)) ^ p
  set C := ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p
  have hS : S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) (tsum_copson_le hp.le a)
  obtain ⟨n, hn⟩ := Function.ne_iff.1 ha0
  have hTn : ∑' k, a (n + k) ≠ 0 := fun h ↦ hn (by simpa using tsum_eq_zero_iff.1 h 0)
  let u := fun n ↦ (∑' k, a (n + k)) ^ (p - 1)
  have hu : ∑' n, u n ^ q = S := tsum_congr fun n ↦ by
    simp only [u, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
  have hu0 : u ≠ 0 := Function.ne_iff.2
    ⟨n, fun h ↦ hTn ((ENNReal.rpow_eq_zero_iff_of_pos hpq.sub_one_pos).mp h)⟩
  have hC0 : C ≠ 0 := by
    refine fun h ↦ ?_
    have := tsum_eq_zero_iff.1 h n
    exact hn (by simpa [ENNReal.rpow_eq_zero_iff, hp0, hp0.not_gt] using this)
  -- `S ≤ ∑ₙ uₙ Tₙ ≤ C ^ (1 / p) ‖H u‖_q < C ^ (1 / p) p S ^ (1 / q)` by Hölder and strict Hardy.
  have h1 : S ≤ ∑' n, u n * ∑' k, a (n + k) := tsum_le_tsum fun n ↦
    ENNReal.rpow_le_rpow_sub_one_mul le_rfl hp.le
  have h4 := rpow_tsum_hardy_lt hpq hu0 (by rw [hu]; exact hS)
  rw [hu] at h4
  have hCp0 : C ^ (1 / p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hC0, hp0, hp0.le]
  have hCpt : C ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp0).le ha
  have h5 := (h1.trans (tsum_mul_tail_le hpq u a)).trans_lt (ENNReal.mul_lt_mul_right hCp0 hCpt h4)
  -- Absorb the factor `S ^ (1 / q) = S ^ (1 - 1 / p)`.
  rw [one_div, one_div, ← hpq.one_sub_inv, mul_left_comm] at h5
  simpa only [ENNReal.ofReal_rpow_of_nonneg hp0.le hp0.le] using
    ENNReal.lt_rpow_mul_of_lt_mul_rpow_mul_rpow hp0 h5

/-- For `aₙ = (n + 1) ^ (-s) - (n + 2) ^ (-s)`, `(n + 1) aₙ ≤ s (n + 1) ^ (-s)` in `ℝ≥0∞`. For
`s ≤ 0` both sides are `0` by truncation. -/
private theorem add_one_mul_rpow_neg_sub_le (s : ℝ) (n : ℕ) :
    ((n : ℝ≥0∞) + 1) * (ENNReal.ofReal (((n : ℝ) + 1) ^ (-s)) -
      ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) + 1) ^ (-s))) ≤
      ENNReal.ofReal s * ENNReal.ofReal (((n : ℝ) + 1) ^ (-s)) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [tsub_eq_zero_of_le, mul_zero]
    · exact zero_le
    · gcongr
      · linarith
      · exact n.le_succ
  have hm : 0 < (n : ℝ) + 1 := by positivity
  -- the real inequality, from `(m + 1) ^ (-s) - m ^ (-s) ≥ -s m ^ (-s - 1)` at `m = n + 1`
  have hreal : ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 1 + 1) ^ (-s)) ≤
      s * ((n : ℝ) + 1) ^ (-s) := by
    have h := Real.add_one_rpow_sub_rpow_div_le_rpow (α := -s - 1) (by linarith) hm
    have hα : -s - 1 + 1 = -s := by ring
    rw [hα, Real.rpow_sub_one hm.ne'] at h
    field_simp at h
    linarith
  have hcast : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [ENNReal.ofReal_add n.cast_nonneg zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hcast, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul hm.le,
    ← ENNReal.ofReal_mul hs.le]
  exact ENNReal.ofReal_le_ofReal (by push_cast; exact hreal)

/-- **The constant in Copson's inequality is best possible.** For `p > 0` and every `c < p ^ p`
there is a sequence `a` in `ℝ≥0∞` with `∑ₙ ((n + 1) aₙ) ^ p < ∞` and
`c ∑ₙ ((n + 1) aₙ) ^ p < ∑ₙ (∑_{k ≥ n} a k) ^ p`. For `p ≥ 1` this is the sharpness of
`TauCeti.tsum_copson_le`. -/
theorem tsum_copson_sharp {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞} (hc : c < ENNReal.ofReal (p ^ p)) :
    ∃ a : ℕ → ℝ≥0∞, ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p ≠ ⊤ ∧
      c * ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p < ∑' n : ℕ, (∑' k, a (n + k)) ^ p := by
  -- Choose `s > 1 / p` with `c s ^ p < 1`.
  obtain ⟨s, hsp, hcs⟩ : ∃ s > p⁻¹, c * ENNReal.ofReal (s ^ p) < 1 := by
    have hcont : Continuous fun s : ℝ ↦ c * ENNReal.ofReal (s ^ p) :=
      (ENNReal.continuous_const_mul hc.ne_top).comp (ENNReal.continuous_ofReal.comp
        (Real.continuous_rpow_const hp.le))
    -- `c (1 / p) ^ p = c / p ^ p < 1`
    have hinv : ENNReal.ofReal (p⁻¹ ^ p) = (ENNReal.ofReal (p ^ p))⁻¹ := by
      rw [Real.inv_rpow hp.le, ENNReal.ofReal_inv_of_pos (by positivity)]
    have hlt : c * ENNReal.ofReal (p⁻¹ ^ p) < 1 := by
      rw [hinv, ← div_eq_mul_inv]
      exact (ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).2
        (by rwa [one_mul])
    exact ((hcont.tendsto _).eventually_lt_const hlt).exists_gt
  have hs : 0 < s := (inv_pos.2 hp).trans hsp
  -- The tails of `a` are `f n = (n + 1) ^ (-s)`.
  set f : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ (-s)) with hf
  have hf_anti : Antitone f := fun m n hmn ↦ ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith))
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop hs).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have htail (n : ℕ) : ∑' k, (f (n + k) - f (n + k + 1)) = f n := by
    simpa only [zero_add, add_zero, add_assoc] using ENNReal.add_tsum_sub_eq_of_antitone
      (b := fun k ↦ f (n + k)) (fun _ _ h ↦ hf_anti (by gcongr))
      (hf_lim.comp (tendsto_add_atTop_nat n |>.congr fun k ↦ add_comm k n))
  -- `S = ∑ₙ f n ^ p` is finite and nonzero.
  set S := ∑' n, f n ^ p
  have hS : S ≠ ⊤ := by
    have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(s * p)) := by
      simpa using (summable_nat_add_iff 1).2
        (Real.summable_nat_rpow.2 (neg_lt_neg ((inv_lt_iff_one_lt_mul₀ hp).1 hsp)))
    convert hsum.tsum_ofReal_ne_top using 3 with n
    rw [hf, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← Real.rpow_mul (by positivity),
      neg_mul]
  have hS0 : S ≠ 0 := fun h ↦ by simpa [f, hp.ne'] using tsum_eq_zero_iff.1 h 0
  -- Termwise `(n + 1) a n ≤ s f n`.
  have hC : ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * (f n - f (n + 1))) ^ p ≤
      ENNReal.ofReal (s ^ p) * S := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hs.le hp.le, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow (add_one_mul_rpow_neg_sub_le s n) hp.le
  refine ⟨fun n ↦ f n - f (n + 1), ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hS) hC, ?_⟩
  simp_rw [htail]
  calc _ ≤ c * ENNReal.ofReal (s ^ p) * S := by rw [mul_assoc]; gcongr
    _ < 1 * S := ENNReal.mul_lt_mul_left hS0 hS hcs
    _ = S := one_mul S

end TauCeti
