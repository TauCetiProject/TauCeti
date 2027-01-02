/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# Smooth homogeneous dyadic partitions acting on Schwartz functions

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`) and let `f` be a Schwartz function. The pieces `ψⱼ` vanish
at the origin, and the sum of the series `∑ⱼ ψⱼ f` is `f` only on `E \ {0}`. So the series cannot
converge to `f` in the Schwartz topology unless `f` vanishes at the origin. This file shows that it
does converge as far as `f` is flat there: if the derivatives of `f` of order at most `N` vanish at
the origin, then `∑ⱼ ψⱼ f = f` in every Schwartz seminorm with at most `N` derivatives.

The estimate behind this is explicit. The multiplier `h = ∑_{j ∈ t} ψⱼ - 1` satisfies the
scale-invariant bounds `‖y‖ ^ i ‖D^i h(y)‖ ≤ Bᵢ` uniformly in the finite set `t`, and it vanishes on
an annulus `ε < ‖y‖ < ε⁻¹`, where `ε → 0` as `t` grows. By the Leibniz rule it remains to bound
`‖y‖ ^ k ‖D^i h(y)‖ ‖D^{n - i} f(y)‖` off the annulus. For `‖y‖ ≤ ε` the flatness of `f` gives
`‖D^{n - i} f(y)‖ ≤ M ‖y‖ ^ (i + 1)`, and for `‖y‖ ≥ ε⁻¹` the decay of `f` gives one more power of
`‖y‖⁻¹`. Both regions contribute `O(ε)`.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily.hasTemperateGrowth` and
  `TauCeti.IsHomogeneousDyadicFamily.hasTemperateGrowth_ofReal`: the pieces of a homogeneous dyadic
  family have temperate growth, as real-valued and as complex-valued functions.
* `SchwartzMap.seminorm_le_mul_of_eq_smul_of_iteratedFDeriv_eq_zero`: the bound
  `seminorm k n (h • f) ≤ K ε` for a multiplier `h` vanishing on the annulus `ε < ‖y‖ < ε⁻¹` and a
  Schwartz function `f` flat at the origin.
* `TauCeti.IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub`: the convergence of
  `∑ⱼ ψⱼ f` to `f` for `f` flat at the origin.

## References

* J. Peetre, *New thoughts on Besov spaces*, Duke University Mathematics Series 1, 1976, Chapter 3.
-/

public section

open Filter Topology
open scoped ContDiff SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace SchwartzMap

/-- One term of the Leibniz expansion of `h • f`, off the annulus `ε < ‖y‖ < ε⁻¹`, for a multiplier
`h` with a scale-invariant bound on its derivative of order `i` and a Schwartz function `f` flat to
order `N` at the origin. -/
private lemma pow_mul_norm_iteratedFDeriv_mul_le {h : E → ℝ} {B ε : ℝ} {i k n N : ℕ} {y : E}
    (hB : ‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖ ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hy : ‖y‖ ≤ ε ∨ ε⁻¹ ≤ ‖y‖) (f : 𝓢(E, F)) (hf : ∀ l ≤ N, iteratedFDeriv ℝ l f 0 = 0)
    (hin : i ≤ n) (hn : n ≤ N) :
    ‖y‖ ^ k * (‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖) ≤
      B * ((SchwartzMap.seminorm ℝ 0 (N + 1) f + SchwartzMap.seminorm ℝ (k + 1) (n - i) f) *
        ε) := by
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ _).trans hB
  rcases hy with hyε | hyε
  · -- Near the origin the flatness of `f` gains `i + 1` powers of `‖y‖`.
    have hy1 : ‖y‖ ≤ 1 := hyε.trans hε1
    have hfy : ‖iteratedFDeriv ℝ (n - i) f y‖ ≤
        SchwartzMap.seminorm ℝ 0 (N + 1) f * (‖y‖ ^ i * ε) := by
      have hflat := TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero (f := f) (x := 0)
        (k := N) (s := Set.univ) (fun z _ ↦ (f.smooth _).contDiffAt) convex_univ (Set.mem_univ _)
        (fun z _ ↦ f.norm_iteratedFDeriv_le_seminorm ℝ (N + 1) z) (j := N - (n - i)) (by omega)
        (fun l _ hl ↦ hf l hl) (Set.mem_univ y)
      rw [Nat.sub_sub_self (by omega), hf (n - i) (by omega), sub_zero, sub_zero] at hflat
      refine hflat.trans ?_
      gcongr
      calc ‖y‖ ^ (N - (n - i) + 1) ≤ ‖y‖ ^ (i + 1) :=
            pow_le_pow_of_le_one (norm_nonneg y) hy1 (by omega)
        _ ≤ ‖y‖ ^ i * ε := by rw [pow_succ]; gcongr
    calc ‖y‖ ^ k * (‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖)
        ≤ 1 * (‖iteratedFDeriv ℝ i h y‖ *
            (SchwartzMap.seminorm ℝ 0 (N + 1) f * (‖y‖ ^ i * ε))) := by
          gcongr; exact pow_le_one₀ (norm_nonneg y) hy1
      _ = (‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖) * (SchwartzMap.seminorm ℝ 0 (N + 1) f * ε) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (apply_nonneg _ _)
  · -- Far from the origin the decay of `f` gains a factor `ε`.
    have hy1 : 1 ≤ ‖y‖ := ((one_le_inv₀ hε).2 hε1).trans hyε
    have hεy : 1 ≤ ‖y‖ * ε := (inv_le_iff_one_le_mul₀ hε).1 hyε
    calc ‖y‖ ^ k * (‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖)
        ≤ ‖y‖ ^ k * ((‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖) * ‖iteratedFDeriv ℝ (n - i) f y‖) *
            (‖y‖ * ε) := by
          refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hεy)
          gcongr
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hy1)
      _ = (‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖) *
            ((‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f y‖) * ε) := by ring
      _ ≤ _ := by
          gcongr
          exact (le_seminorm ℝ (k + 1) (n - i) f y).trans (le_add_of_nonneg_left (apply_nonneg _ _))

/-- **Multipliers vanishing on a large annulus.** Let `f` be a Schwartz function flat to order `N`
at the origin, and let `h` be smooth with the scale-invariant bounds `‖y‖ ^ i * ‖D^i h y‖ ≤ B i`. If
`h` vanishes on the annulus `ε < ‖y‖ < ε⁻¹`, where `0 < ε ≤ 1`, then the Schwartz seminorms of
`h • f` with `n ≤ N` derivatives are `O(ε)`, with a constant depending only on `B` and on seminorms
of `f`. -/
theorem seminorm_le_mul_of_eq_smul_of_iteratedFDeriv_eq_zero {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    {B : ℕ → ℝ} (hB : ∀ i y, ‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖ ≤ B i) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (h0 : ∀ y, ε < ‖y‖ → ‖y‖ < ε⁻¹ → h y = 0) {f g : 𝓢(E, F)}
    (hg : ∀ y, g y = h y • f y) {N : ℕ} (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) (k : ℕ) {n : ℕ}
    (hn : n ≤ N) :
    SchwartzMap.seminorm ℝ k n g ≤ (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i *
      (SchwartzMap.seminorm ℝ 0 (N + 1) f + SchwartzMap.seminorm ℝ (k + 1) (n - i) f)) * ε := by
  have hK : 0 ≤ (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i *
      (SchwartzMap.seminorm ℝ 0 (N + 1) f + SchwartzMap.seminorm ℝ (k + 1) (n - i) f)) * ε :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ by
      have : 0 ≤ B i := (by positivity : (0 : ℝ) ≤ _).trans (hB i 0)
      positivity) hε.le
  refine seminorm_le_bound ℝ k n g hK fun y ↦ ?_
  rw [show ⇑g = fun y ↦ h y • f y from funext hg]
  by_cases hy : ε < ‖y‖ ∧ ‖y‖ < ε⁻¹
  · -- Near a point of the annulus the product vanishes.
    have hzero : (fun y ↦ h y • f y) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy.1,
        (isOpen_lt continuous_norm continuous_const).mem_nhds hy.2] with z hz hz'
      simp [h0 z hz hz']
    rwa [(hzero.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
      mul_zero]
  rw [not_and_or, not_lt, not_lt] at hy
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hh (f.smooth ⊤) y
    (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have H := mul_le_mul_of_nonneg_left (pow_mul_norm_iteratedFDeriv_mul_le (k := k) (hB i y) hε hε1
    hy f hf (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hn) (Nat.cast_nonneg (α := ℝ) (n.choose i))
  convert H using 1 <;> ring

end SchwartzMap

namespace TauCeti

variable {ψ : ℤ → E → ℝ}

/-- The pieces of a homogeneous dyadic family have temperate growth, since all their derivatives are
bounded. -/
theorem IsHomogeneousDyadicFamily.hasTemperateGrowth (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    (ψ j).HasTemperateGrowth :=
  .of_norm_iteratedFDeriv_le (hψ.contDiff j) fun k ↦
    have ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    ⟨B / (2 ^ j) ^ k, hB j⟩

/-- The pieces of a homogeneous dyadic family, as complex-valued functions, have temperate growth,
so they are Fourier multipliers. -/
theorem IsHomogeneousDyadicFamily.hasTemperateGrowth_ofReal (hψ : IsHomogeneousDyadicFamily ψ)
    (j : ℤ) : (fun ξ ↦ (ψ j ξ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (hψ.hasTemperateGrowth j)

/-- **A homogeneous dyadic partition of unity converges on functions flat at the origin.** If the
derivatives of order at most `N` of a Schwartz function `f` vanish at the origin, then `∑ⱼ ψⱼ f`
converges to `f`, unconditionally, in every Schwartz seminorm with at most `N` derivatives. -/
theorem IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub
    (hψ : IsHomogeneousDyadicPartition ψ) {f : 𝓢(E, F)} {N : ℕ}
    (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    Tendsto (fun t : Finset ℤ ↦ SchwartzMap.seminorm ℝ k n
      (∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f)) atTop (𝓝 0) := by
  choose C hC using hψ.exists_norm_pow_mul_sum_norm_iteratedFDeriv_le
  -- The multiplier `∑_{j ∈ t} ψⱼ - 1` satisfies scale-invariant bounds uniformly in `t`.
  have hB (t : Finset ℤ) (i : ℕ) (y : E) :
      ‖y‖ ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ ∑ j ∈ t, ψ j y - 1) y‖ ≤ C i + 1 := by
    have hs (j : ℤ) : ContDiffAt ℝ i (ψ j) y := ((hψ.contDiff j).of_le (mod_cast le_top)).contDiffAt
    rw [fun_iteratedFDeriv_sub_apply (ContDiffAt.sum fun j _ ↦ hs j) contDiffAt_const,
      iteratedFDeriv_fun_sum_apply fun j _ ↦ hs j]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      (hC i t y)) ?_
    rcases i with _ | i
    · simp
    · simp [iteratedFDeriv_succ_const]
  set K := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C i + 1) *
    (SchwartzMap.seminorm ℝ 0 (N + 1) f + SchwartzMap.seminorm ℝ (k + 1) (n - i) f)
  -- So it suffices that it vanishes on the annulus `ε < ‖y‖ < ε⁻¹` for large `t`.
  have hbound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ t : Finset ℤ in atTop,
      SchwartzMap.seminorm ℝ k n (∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f) ≤ K * ε := by
    filter_upwards [hψ.eventually_sum_eq_one hε ε⁻¹] with t ht
    refine SchwartzMap.seminorm_le_mul_of_eq_smul_of_iteratedFDeriv_eq_zero
      ((ContDiff.sum fun j _ ↦ hψ.contDiff j).sub contDiff_const) (hB t) hε hε1
      (fun y h1 h2 ↦ sub_eq_zero.2 (ht y h1.le h2.le)) (fun y ↦ ?_) hf k hn
    simp [SchwartzMap.smulLeftCLM_apply_apply (hψ.hasTemperateGrowth _), sub_smul, Finset.sum_smul]
  have hK : Tendsto (fun ε : ℝ ↦ K * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.const_mul K).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun t ↦ ha.trans_le (apply_nonneg _ _),
    fun a ha ↦ ?_⟩
  obtain ⟨ε, hεa, hε, hε1⟩ :=
    ((hK.eventually (gt_mem_nhds ha)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact (hbound hε hε1).mono fun t ht ↦ ht.trans_lt hεa

end TauCeti
