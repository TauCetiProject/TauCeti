/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticFunction.Additive

/-!
# The Erdős–Kátai–Máté theorem

A real function `f` on the positive integers that turns products into sums, and whose increments
`f (n + 1) - f n` are eventually at least `-ε` for every `ε > 0`, is a multiple of the logarithm.

## Main results

* `ArithmeticFunction.IsAdditiveOnCoprime.exists_eq_smul_log`: the theorem for real arithmetic
  functions whose values add on products of coprime positive integers.
* `TauCeti.exists_eq_mul_log_of_logarithmic`: the theorem for a function `f : ℕ → ℝ` with
  `f (m * n) = f m + f n` for all positive `m` and `n`.

## References

* T. Leinster, *Entropy and Diversity: The Axiomatic Approach*, Cambridge University Press, 2021,
  Theorem 1.2.2 and the remark on coprime products after it.
-/

public section

open Filter

namespace ArithmeticFunction

variable {f : ArithmeticFunction ℝ}

/-- If `f` is additive, its increments are eventually at least `-ε` for every `ε > 0`, and
`f M = 0` for some `M ≥ 2`, then `n ↦ f n + δ * log n` is bounded below for every `δ > 0`. -/
private theorem IsAdditive.exists_forall_le_add_mul_log (hf : IsAdditive f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) {M : ℕ} (hM : 2 ≤ M) (hfM : f M = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ n : ℕ, C ≤ f n + δ * Real.log n := by
  have hstep (a : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, f n - ε ≤ f (n + a) := by
    induction a generalizing ε with
    | zero => exact .of_forall fun n ↦ by simpa using hε.le
    | succ a ih =>
      filter_upwards [ih _ (half_pos hε),
        (tendsto_add_atTop_nat a).eventually (hinc _ (half_pos hε))] with n h₁ h₂
      rw [← add_assoc]
      linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 <| (eventually_all_finset (Finset.range (M ^ 2))).2
    fun a _ ↦ hstep a _ (mul_pos hδ (Real.log_pos (Nat.one_lt_cast.2 hM)))
  obtain ⟨C, hC⟩ := ((Finset.range (n₀ + M ^ 2)).image f).exists_ge
  refine ⟨C, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih
  obtain hn | hn := lt_or_ge n (n₀ + M ^ 2)
  · exact (hC _ (Finset.mem_image_of_mem f (Finset.mem_range.2 hn))).trans
      (le_add_of_nonneg_right (mul_nonneg hδ.le (Real.log_natCast_nonneg n)))
  -- Write `n = M * m + a` with `m` coprime to `M` and `a < M ^ 2`.
  obtain ⟨m, a, hm0, ha, hmn, hm⟩ : ∃ m a, 0 < m ∧ a < M ^ 2 ∧ n = M * m + a ∧ M.Coprime m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ n by nlinarith)
    exact ⟨M * (k / M ^ 2) + 1, k % M ^ 2, by omega, Nat.mod_lt _ (by positivity),
      by linarith [Nat.div_add_mod k (M ^ 2)], by simp⟩
  have h₁ := ih m (by nlinarith)
  have h₂ := hn₀ (M * m) (by omega) a (Finset.mem_range.2 ha)
  rw [hf.map_mul_of_coprime hm, hfM, zero_add, ← hmn] at h₂
  have h₃ : Real.log M + Real.log m ≤ Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (mod_cast (by omega : M * m ≤ n))
  linarith [mul_le_mul_of_nonneg_left h₃ hδ.le]

/-- If `f` is additive, its increments are eventually at least `-ε` for every `ε > 0`, and
`f M = 0` for some `M ≥ 2`, then `f N ≥ 0` for every `N`. -/
private theorem IsAdditive.apply_nonneg_of_apply_eq_zero (hf : IsAdditive f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) {M : ℕ} (hM : 2 ≤ M) (hfM : f M = 0)
    (N : ℕ) : 0 ≤ f N := by
  by_contra! hfN
  have hN : 2 ≤ N := (Nat.two_le_iff N).2
    ⟨by rintro rfl; simp at hfN, by rintro rfl; simp [hf.map_one] at hfN⟩
  have hlog : 0 < Real.log N := Real.log_pos (Nat.one_lt_cast.2 hN)
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ > 0, δ * Real.log N = -f N / 4 :=
    ⟨-f N / 4 / Real.log N, div_pos (by linarith) hlog, div_mul_cancel₀ _ hlog.ne'⟩
  obtain ⟨C, hC⟩ := hf.exists_forall_le_add_mul_log hinc hM hfM hδ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hinc (-f N / 4) (by linarith))
  -- If `n` is coprime to `N`, then so is `N * n - 1`, where `f + δ * log` is less by at least
  -- `-f N / 2`.
  let s : Set ℝ := (fun n : ℕ ↦ f n + δ * Real.log n) '' {n | n₀ < n ∧ N.Coprime n}
  obtain ⟨_, ⟨n, ⟨hn, hcop⟩, rfl⟩, h⟩ := Real.lt_sInf_add_pos (s := s)
    ⟨_, N * n₀ + 1, ⟨by nlinarith, by simp⟩, rfl⟩ (show 0 < -f N / 2 by linarith)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N * n by nlinarith)
  have hnm : n₀ < m := by nlinarith
  have hcop' : (N * n).Coprime m := by rw [hm]; simp
  have h₁ := hn₀ m hnm.le
  rw [← hm, hf.map_mul_of_coprime hcop] at h₁
  have h₂ : Real.log m ≤ Real.log N + Real.log n := by
    rw [← Real.log_mul (by positivity) (Nat.cast_ne_zero.2 (by omega))]
    exact Real.log_le_log (Nat.cast_pos.2 (by omega)) (mod_cast (by omega : m ≤ N * n))
  have h₃ : sInf s ≤ f m + δ * Real.log m := csInf_le
    ⟨C, by rintro _ ⟨k, -, rfl⟩; exact hC k⟩ ⟨m, ⟨hnm, hcop'.coprime_mul_right⟩, rfl⟩
  dsimp only at h
  linarith [mul_le_mul_of_nonneg_left h₂ hδ.le]

/-- Let `f` be a real arithmetic function with `f (m * n) = f m + f n` for all coprime positive `m`
and `n`. If for every `ε > 0` the increments `f (n + 1) - f n` are eventually at least `-ε`, that
is, `liminf (f (n + 1) - f n) ≥ 0` in the extended reals, then `f` is a constant multiple of the
logarithm. -/
theorem IsAdditiveOnCoprime.exists_eq_smul_log (hf : IsAdditiveOnCoprime f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) : ∃ c : ℝ, f = c • log := by
  have hf := hf.isAdditive
  have hlog {K : ℕ} (hK : 2 ≤ K) : 0 < Real.log K := Real.log_pos (Nat.one_lt_cast.2 hK)
  have key {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) : f M / Real.log M ≤ f N / Real.log N := by
    set c := f M / Real.log M
    have hg : IsAdditive (f - c • log) := IsAdditiveOnCoprime.isAdditive
      ⟨fun hm hn hmn ↦ by simp [hf.map_mul hm hn hmn, Real.log_mul, hm, hn]; ring⟩
    have hlim := Real.tendsto_log_nat_add_one_sub_log.const_mul c
    rw [mul_zero] at hlim
    have h := hg.apply_nonneg_of_apply_eq_zero (fun ε hε ↦ by
      filter_upwards [hinc _ (half_pos hε), hlim.eventually_le_const (half_pos hε)] with n h₁ h₂
      simp only [sub_apply, smul_apply, log_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      linarith) hM (by simp [c, (hlog hM).ne']) N
    simpa [le_div_iff₀ (hlog hN)] using h
  refine ⟨f 2 / Real.log (2 : ℕ), ext fun n ↦ ?_⟩
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · simp
  · simp [hf.map_one]
  rw [← (key hn le_rfl).antisymm (key le_rfl hn)]
  simp [(hlog hn).ne']

end ArithmeticFunction

/-- **Erdős–Kátai–Máté theorem.** If `f : ℕ → ℝ` satisfies `f (m * n) = f m + f n` for all
positive `m` and `n`, and for every `ε > 0` the increments `f (n + 1) - f n` are eventually at
least `-ε`, then there is a real `c` with `f n = c * log n` for all positive `n`. -/
theorem TauCeti.exists_eq_mul_log_of_logarithmic {f : ℕ → ℝ}
    (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hdiff : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) :
    ∃ c : ℝ, ∀ n, 0 < n → f n = c * Real.log n := by
  -- The arithmetic function that agrees with `f` away from `0`.
  let g : ArithmeticFunction ℝ := ⟨Function.update f 0 0, by simp⟩
  have hgf {n : ℕ} (hn : 0 < n) : g n = f n := by
    simp [g, Function.update_of_ne hn.ne']
  have hg : g.IsAdditiveOnCoprime := ⟨fun hm hn _ ↦ by
    rw [← Nat.pos_iff_ne_zero] at hm hn
    rw [hgf (Nat.mul_pos hm hn), hgf hm, hgf hn, hmul _ _ hm hn]⟩
  obtain ⟨c, hc⟩ := hg.exists_eq_smul_log fun ε hε ↦ by
    filter_upwards [hdiff ε hε, eventually_gt_atTop 0] with n h hn
    rwa [hgf n.succ_pos, hgf hn]
  exact ⟨c, fun n hn ↦ by simp [← hgf hn, hc]⟩
