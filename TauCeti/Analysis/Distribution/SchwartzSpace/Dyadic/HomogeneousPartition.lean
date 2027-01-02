/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.HomogeneousDyadicPartition
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.SpecificLimits.ZPow

/-!
# Smooth homogeneous dyadic partitions acting on Schwartz functions

Let `ψⱼ`, `j ∈ ℤ`, be a smooth homogeneous dyadic partition
(`TauCeti.IsHomogeneousDyadicPartition`). The pieces sum to `1` only away from the origin, and for a
Schwartz function `f` the series `∑ⱼ ψⱼ f` need not converge to `f` in the Schwartz topology: every
partial sum vanishes near the origin. It does converge to `f` if all derivatives of `f` vanish at
the origin. More precisely, if the derivatives of `f` of order at most `N` vanish at the origin,
then the series converges to `f` in every Schwartz seminorm of order at most `N`. Since a tempered
distribution is bounded by finitely many Schwartz seminorms, the second form is the one that
applies to a single distribution.

Both follow from the bound `p_{k,n}(ψⱼ f) ≤ C 2^{-|j|}`, `n ≤ N`, for the Schwartz seminorms of the
terms. For `j ≥ 0` it holds because `ψⱼ` vanishes on a ball of radius comparable to `2^j`. For
`j ≤ 0` it holds by Taylor's formula, because `ψⱼ` is supported in a ball of radius comparable to
`2^j` about the origin, where `f` is flat.

## Main declarations

* `TauCeti.IsHomogeneousDyadicFamily.hasTemperateGrowth`: the pieces have temperate growth.
* `TauCeti.IsHomogeneousDyadicFamily.exists_seminorm_smulLeftCLM_le`: the bound on the seminorms of
  the terms.
* `TauCeti.IsHomogeneousDyadicPartition.tendsto_seminorm_sum_smulLeftCLM_sub`: convergence in the
  seminorms of order at most `N`.
* `TauCeti.IsHomogeneousDyadicPartition.hasSum_smulLeftCLM`: convergence in `𝓢(E, F)`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2.
-/

public section

open Filter Metric Topology
open scoped ContDiff SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ψ : ℤ → E → ℝ}

namespace IsHomogeneousDyadicFamily

/-- The pieces of a homogeneous dyadic family have temperate growth, since all their derivatives
are bounded. -/
theorem hasTemperateGrowth (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) :
    (ψ j).HasTemperateGrowth :=
  .of_norm_iteratedFDeriv_le (hψ.contDiff j) fun k ↦
    have ⟨B, hB⟩ := hψ.exists_norm_iteratedFDeriv_le k
    ⟨B / (2 ^ j) ^ k, hB j⟩

/-- The term `ψⱼ f` as a function. -/
private theorem coe_smulLeftCLM (hψ : IsHomogeneousDyadicFamily ψ) (j : ℤ) (f : 𝓢(E, F)) :
    ⇑(SchwartzMap.smulLeftCLM F (ψ j) f) = fun y ↦ ψ j y • f y :=
  funext fun y ↦ SchwartzMap.smulLeftCLM_apply_apply (hψ.hasTemperateGrowth j) f y

/-- **High frequencies.** The seminorms of `ψⱼ f`, `j ≥ 0`, are `O(2^{-j})`. -/
private theorem exists_seminorm_smulLeftCLM_le_of_nonneg (hψ : IsHomogeneousDyadicFamily ψ)
    (f : 𝓢(E, F)) (k n : ℕ) : ∃ C : ℝ, ∀ j : ℤ, 0 ≤ j →
      (SchwartzMap.smulLeftCLM F (ψ j) f).seminorm ℝ k n ≤ C * 2⁻¹ ^ j.natAbs := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  set K := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * |B i| * SchwartzMap.seminorm ℝ (k + 1) (n - i) f
  refine ⟨K / a, fun j hj ↦ ?_⟩
  lift j to ℕ using hj
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  refine (SchwartzMap.seminorm_le_of_eq_smul_of_eq_zero (hψ.contDiff j) (B := fun i ↦ |B i|)
    (fun i y ↦ (hB i j y).trans ?_) (ρ := 2 ^ j * a) (by positivity) (fun y hy ↦ ?_)
    (fun y ↦ SchwartzMap.smulLeftCLM_apply_apply (hψ.hasTemperateGrowth j) f y) k n).trans_eq ?_
  · rw [zpow_natCast]
    exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (div_le_self (abs_nonneg _) (one_le_pow₀ h1))
  · by_contra h
    exact hy.not_ge (by simpa using (hab j y h).2)
  · change K / _ = _
    rw [Int.natAbs_natCast, inv_pow]
    field_simp

/-- **Low frequencies.** If `f` is flat to order `N` at the origin, then the seminorms of `ψⱼ f`,
`j ≤ 0`, of order at most `N` are `O(2^j)`. -/
private theorem exists_seminorm_smulLeftCLM_le_of_nonpos (hψ : IsHomogeneousDyadicFamily ψ)
    {f : 𝓢(E, F)} {N : ℕ} (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) (k : ℕ) {n : ℕ}
    (hn : n ≤ N) : ∃ C : ℝ, ∀ j : ℤ, j ≤ 0 →
      (SchwartzMap.smulLeftCLM F (ψ j) f).seminorm ℝ k n ≤ C * 2⁻¹ ^ j.natAbs := by
  choose B hB using hψ.exists_norm_iteratedFDeriv_le
  obtain ⟨a, b₀, -, hab⟩ := hψ.exists_norm_le_and_le_norm
  -- Every `ψⱼ` is supported in the ball of radius `2^j b`, with `b ≥ 1`.
  set b := max b₀ 1
  set c := ∑ l ∈ Finset.range (N + 1), |B l| * b ^ l
  set M := SchwartzMap.seminorm ℝ 0 (N + 1) f
  have hM : 0 ≤ M := apply_nonneg _ _
  refine ⟨b ^ k * (2 ^ N * c * M * b ^ (N + 1 - n)), fun j hj ↦ ?_⟩
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : (2 : ℝ) ^ j ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hj
  have hpow : (2⁻¹ : ℝ) ^ j.natAbs = 2 ^ j := by
    rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonpos hj, inv_zpow, zpow_neg, inv_inv]
  have hsupp : tsupport (ψ j) ⊆ closedBall 0 (2 ^ j * b) :=
    closure_minimal (fun ξ hξ ↦ mem_closedBall_zero_iff.2 <| (hab j ξ hξ).1.trans <| by
      gcongr; exact le_max_left _ _) isClosed_closedBall
  have hε : (2 : ℝ) ^ j * b ≤ b := mul_le_of_le_one_left (by positivity) h1
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun y ↦ ?_
  rw [hψ.coe_smulLeftCLM, hpow]
  by_cases hy : y ∈ tsupport (ψ j)
  swap
  · have hy' : y ∉ tsupport fun y ↦ ψ j y • f y := fun h ↦ hy (tsupport_smul_subset_left _ _ h)
    rw [Function.notMem_support.1 fun h ↦ hy' (support_iteratedFDeriv_subset n h), norm_zero,
      mul_zero]
    positivity
  have key := norm_iteratedFDeriv_smul_le_of_iteratedFDeriv_eq_zero (χ := ψ j) (u := f)
    (A := {0}) (r := N) (ε := 2 ^ j * b) (c := c) (M := M) (by positivity)
    ((hψ.contDiff j).of_le (mod_cast le_top)) (fun z hz ↦ ⟨0, rfl, hsupp hz⟩)
    (fun l hl z ↦ (hB l j z).trans ?_) (f.smooth _) (by simpa using hf)
    (fun _ _ z _ ↦ f.norm_iteratedFDeriv_le_seminorm ℝ (N + 1) z) hn y
  · rw [abs_of_nonneg hM] at key
    have hp : (2 ^ j * b) ^ (N + 1 - n) ≤ 2 ^ j * b ^ (N + 1 - n) := by
      rw [mul_pow]
      gcongr
      exact pow_le_of_le_one h2.le h1 (by omega)
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ ψ j y • f y) y‖
        ≤ b ^ k * (2 ^ N * c * M * (2 ^ j * b ^ (N + 1 - n))) := by
          gcongr
          · exact (mem_closedBall_zero_iff.1 (hsupp hy)).trans hε
          · exact key.trans (by gcongr)
      _ = _ := by ring
  · calc B l / (2 ^ j) ^ l ≤ |B l| / (2 ^ j) ^ l := by gcongr; exact le_abs_self _
      _ = (2 ^ j * b)⁻¹ ^ l * (|B l| * b ^ l) := by
          rw [← mul_assoc, mul_comm _ |B l|, mul_assoc, ← mul_pow, mul_inv, inv_mul_cancel_right₀
            (by positivity), inv_pow, div_eq_mul_inv]
      _ ≤ (2 ^ j * b)⁻¹ ^ l * c := by
          gcongr
          exact Finset.single_le_sum (f := fun l ↦ |B l| * b ^ l) (fun _ _ ↦ by positivity)
            (Finset.mem_range_succ_iff.2 hl)

/-- **The terms `ψⱼ f` decay geometrically at both ends.** If the derivatives of order at most `N`
of a Schwartz function `f` vanish at the origin, then each Schwartz seminorm of `ψⱼ f` of order
`n ≤ N` is at most `C 2^{-|j|}`. -/
theorem exists_seminorm_smulLeftCLM_le (hψ : IsHomogeneousDyadicFamily ψ) {f : 𝓢(E, F)} {N : ℕ}
    (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    ∃ C : ℝ, ∀ j : ℤ,
      (SchwartzMap.smulLeftCLM F (ψ j) f).seminorm ℝ k n ≤ C * 2⁻¹ ^ j.natAbs := by
  obtain ⟨C₁, hC₁⟩ := hψ.exists_seminorm_smulLeftCLM_le_of_nonneg f k n
  obtain ⟨C₂, hC₂⟩ := hψ.exists_seminorm_smulLeftCLM_le_of_nonpos hf k hn
  refine ⟨max C₁ C₂, fun j ↦ ?_⟩
  rcases le_total 0 j with hj | hj
  · exact (hC₁ j hj).trans (by gcongr; exact le_max_left _ _)
  · exact (hC₂ j hj).trans (by gcongr; exact le_max_right _ _)

/-- Away from the origin only finitely many pieces of a homogeneous dyadic family are active: a
point `ξ ≠ 0` has a neighbourhood on which all but finitely many of them vanish. -/
private theorem exists_finset_eventually_eq_zero (hψ : IsHomogeneousDyadicFamily ψ) {ξ : E}
    (hξ : ξ ≠ 0) : ∃ s : Finset ℤ, ∀ᶠ y in 𝓝 ξ, ∀ j ∉ s, ψ j y = 0 := by
  obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hlow : ∀ᶠ j : ℤ in atBot, (2 : ℝ) ^ j * b < ‖ξ‖ / 2 :=
    ((tendsto_zpow_atBot_nhds_zero_of_one_lt one_lt_two).mul_const b).eventually
      (gt_mem_nhds (by rw [zero_mul]; positivity))
  have hhigh : ∀ᶠ j : ℤ in atTop, 2 * ‖ξ‖ < (2 : ℝ) ^ j * a :=
    ((tendsto_zpow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ha).eventually_gt_atTop _
  have hfin : ∀ᶠ j : ℤ in cofinite, (2 : ℝ) ^ j * b < ‖ξ‖ / 2 ∨ 2 * ‖ξ‖ < (2 : ℝ) ^ j * a := by
    rw [Int.cofinite_eq]
    exact eventually_sup.2 ⟨hlow.mono fun _ ↦ .inl, hhigh.mono fun _ ↦ .inr⟩
  refine ⟨(eventually_cofinite.1 hfin).toFinset, ?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hξ0)),
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith : ‖ξ‖ < 2 * ‖ξ‖))]
    with y hy₁ hy₂ j hj
  have hj' : (2 : ℝ) ^ j * b < ‖ξ‖ / 2 ∨ 2 * ‖ξ‖ < (2 : ℝ) ^ j * a := by
    simpa [-not_or, -not_lt] using hj
  by_contra h
  obtain ⟨h₁, h₂⟩ := hab j y h
  rcases hj' with hj' | hj' <;> linarith

end IsHomogeneousDyadicFamily

namespace IsHomogeneousDyadicPartition

/-- If `f` is flat to order `N` at the origin, then its derivatives of order `n ≤ N` are, at every
point, the sums of those of the terms `ψⱼ f`. Away from the origin the sum is finite. -/
private theorem hasSum_iteratedFDeriv_smul (hψ : IsHomogeneousDyadicPartition ψ) {f : 𝓢(E, F)}
    {N : ℕ} (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) {n : ℕ} (hn : n ≤ N) (ξ : E) :
    HasSum (fun j ↦ iteratedFDeriv ℝ n (SchwartzMap.smulLeftCLM F (ψ j) f) ξ)
      (iteratedFDeriv ℝ n f ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · -- At the origin everything vanishes, since each `ψⱼ` vanishes near it.
    rw [hf n hn]
    convert hasSum_zero with j
    obtain ⟨a, b, ha, hab⟩ := hψ.exists_norm_le_and_le_norm
    have h0 : ⇑(SchwartzMap.smulLeftCLM F (ψ j) f) =ᶠ[𝓝 0] 0 := by
      filter_upwards [ball_mem_nhds (0 : E) (by positivity : 0 < (2 : ℝ) ^ j * a)] with y hy
      have : ψ j y = 0 := by
        by_contra h
        exact (mem_ball_zero_iff.1 hy).not_ge (hab j y h).2
      simp [hψ.coe_smulLeftCLM, this]
    rw [(h0.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  · obtain ⟨s, hs⟩ := hψ.exists_finset_eventually_eq_zero hξ
    have hsum : (fun y ↦ ∑ j ∈ s, SchwartzMap.smulLeftCLM F (ψ j) f y) =ᶠ[𝓝 ξ] f := by
      filter_upwards [hs, isOpen_ne.mem_nhds hξ] with y hy hy0
      simp only [hψ.coe_smulLeftCLM]
      rw [← Finset.sum_smul, (hasSum_sum_of_ne_finset_zero hy).unique (hψ.hasSum hy0), one_smul]
    rw [← (hsum.iteratedFDeriv ℝ n).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun j _ ↦ (SchwartzMap.smulLeftCLM F (ψ j) f).contDiffAt n]
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    have h0 : ⇑(SchwartzMap.smulLeftCLM F (ψ j) f) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [hs] with y hy
      simp [hψ.coe_smulLeftCLM, hy j hj]
    rw [(h0.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

/-- **A homogeneous dyadic partition reproduces flat functions in the seminorms of low order.** If
the derivatives of order at most `N` of a Schwartz function `f` vanish at the origin, then the
partial sums of `∑ⱼ ψⱼ f` converge to `f` in every Schwartz seminorm of order `n ≤ N`. -/
theorem tendsto_seminorm_sum_smulLeftCLM_sub (hψ : IsHomogeneousDyadicPartition ψ) {f : 𝓢(E, F)}
    {N : ℕ} (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    Tendsto (fun t : Finset ℤ ↦
      (∑ j ∈ t, SchwartzMap.smulLeftCLM F (ψ j) f - f).seminorm ℝ k n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hψ.exists_seminorm_smulLeftCLM_le hf k hn
  set c : ℤ → ℝ := fun j ↦ C * 2⁻¹ ^ j.natAbs
  have hgeom : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hc : Summable c := Summable.mul_left C <|
    .of_nat_of_neg (by simpa using hgeom) (by simpa using hgeom)
  have hc0 (j : ℤ) : 0 ≤ c j := (apply_nonneg _ _).trans (hC j)
  have hlim : Tendsto (fun t : Finset ℤ ↦ ∑' j, c j - ∑ j ∈ t, c j) atTop (𝓝 0) := by
    simpa using hc.hasSum.const_sub (∑' j, c j)
  refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun t ↦ ?_) hlim
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (sub_nonneg.2 (hc.sum_le_tsum t fun j _ ↦ hc0 j))
    fun ξ ↦ ?_
  -- The difference is the limit of the sums over `s \ t`, which are bounded by the tail of `c`.
  have hξ := hψ.hasSum_iteratedFDeriv_smul hf hn ξ
  rw [FunLike.coe_sub, iteratedFDeriv_sub_apply (SchwartzMap.contDiffAt _ n) (f.contDiffAt n),
    FunLike.coe_sum, iteratedFDeriv_sum_apply fun j _ ↦ SchwartzMap.contDiffAt _ n, norm_sub_rev]
  refine le_of_tendsto ((hξ.sub_const _).norm.const_mul (‖ξ‖ ^ k)) ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  calc ‖ξ‖ ^ k * ‖∑ j ∈ s \ t, iteratedFDeriv ℝ n (SchwartzMap.smulLeftCLM F (ψ j) f) ξ‖
      ≤ ∑ j ∈ s \ t, ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (SchwartzMap.smulLeftCLM F (ψ j) f) ξ‖ := by
        rw [← Finset.mul_sum]
        gcongr
        exact norm_sum_le _ _
    _ ≤ ∑ j ∈ s \ t, c j := Finset.sum_le_sum fun j _ ↦
        (SchwartzMap.le_seminorm ℝ k n _ ξ).trans (hC j)
    _ ≤ ∑' j, c j - ∑ j ∈ t, c j := by
        rw [le_sub_iff_add_le, Finset.sum_sdiff hs]
        exact hc.sum_le_tsum s fun j _ ↦ hc0 j

/-- **A homogeneous dyadic partition reproduces flat functions.** If all derivatives of a Schwartz
function `f` vanish at the origin, then the series `∑_{j ∈ ℤ} ψⱼ f` converges unconditionally to
`f` in `𝓢(E, F)`. -/
theorem hasSum_smulLeftCLM (hψ : IsHomogeneousDyadicPartition ψ) {f : 𝓢(E, F)}
    (hf : ∀ i, iteratedFDeriv ℝ i f 0 = 0) :
    HasSum (fun j ↦ SchwartzMap.smulLeftCLM F (ψ j) f) f := by
  rw [HasSum, (schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  exact (hψ.tendsto_seminorm_sum_smulLeftCLM_sub (fun i _ ↦ hf i) k le_rfl).eventually
    (gt_mem_nhds hε)

end IsHomogeneousDyadicPartition

end TauCeti
