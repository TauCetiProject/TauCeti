/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Dominated convergence: eventually constant terms, `ℓ^r` norms, suprema and power series

Tannery's theorem (`tendsto_tsum_of_dominated_convergence`) passes a limit through a series whose
terms are dominated by a summable sequence. This file records its consequences in three groups.

## Eventually constant terms

* `TauCeti.summable_norm_and_tendsto_tsum_of_eventually_eqOn`: if the series `∑ᵢ f t i` converge
  absolutely, `f t = a` on a set `s` eventually in `t`, and the terms outside `s` are dominated by a
  summable sequence and tend to `a i`, then `∑ᵢ a i` converges absolutely and is the limit of the
  sums. No dominating sequence on `s` is needed.

## `ℓ^r` norms and suprema

For families `b t j ≥ 0` of real numbers dominated by a sequence `a j` and tending to `0`
termwise:

* `TauCeti.tendsto_tsum_rpow_rpow_of_dominated`: if `∑ⱼ (a j)^r < ∞`, `r > 0`, then the `ℓ^r` norms
  `(∑ⱼ (b t j)^r)^{1/r}` tend to `0`;
* `TauCeti.tendsto_iSup_of_dominated`: if `a j → 0`, then the suprema `⨆ⱼ b t j` tend to `0`.

Applied to the weighted Littlewood–Paley blocks of `T t u - u`, these show that operators `T t`
converging blockwise and bounded blockwise converge strongly on the Besov spaces `B^s_{p,q}` with
`q < ∞` and on the little Besov spaces.

## Power series

For power series over a complete normed ring, coefficientwise convergence with a dominating
sequence `M` of coefficient bounds gives uniform convergence of the sums on every closed ball
`‖z‖ ≤ R` with `∑ₖ M k Rᵏ < ∞` (`TauCeti.tendstoUniformlyOn_tsum_mul_pow_of_dominated`), and
locally uniform convergence when this holds for every `R`
(`TauCeti.tendstoLocallyUniformly_tsum_mul_pow_of_dominated`). This is the form in which limits
of rescaled polynomials, such as the Mehler–Heine limits of orthogonal polynomials, are passed
to their limiting entire functions.
-/

public section

open Filter Set Topology in
/-- **Dominated convergence for a family that is eventually constant on a set.** Let the series
`∑ᵢ f t i` converge absolutely, eventually along `l`. Suppose that, eventually along `l`, `f t = a`
on the set `s` and `‖f t i‖ ≤ g i` for all `i` outside `s`, where `g` is summable, and that
`f t i → a i` for `i` outside `s`. Then `∑ᵢ a i` converges absolutely, and `∑ᵢ f t i → ∑ᵢ a i`. -/
theorem TauCeti.summable_norm_and_tendsto_tsum_of_eventually_eqOn {α ι G : Type*}
    [NormedAddCommGroup G] [CompleteSpace G] {l : Filter α} [l.NeBot] {f : α → ι → G} {a : ι → G}
    {s : Set ι} {g : ι → ℝ} (hf : ∀ᶠ t in l, Summable fun i ↦ ‖f t i‖)
    (hs : ∀ᶠ t in l, EqOn (f t) a s) (hlim : ∀ i ∉ s, Tendsto (fun t ↦ f t i) l (𝓝 (a i)))
    (hg : Summable g) (hle : ∀ᶠ t in l, ∀ i ∉ s, ‖f t i‖ ≤ g i) :
    Summable (fun i ↦ ‖a i‖) ∧ Tendsto (fun t ↦ ∑' i, f t i) l (𝓝 (∑' i, a i)) := by
  obtain ⟨t₀, hf₀, hs₀⟩ := (hf.and hs).exists
  -- On `s` the terms of index `t₀` dominate, outside `s` the sequence `g` does.
  have hbd : Summable fun i ↦ ‖f t₀ i‖ + |g i| := hf₀.add hg.abs
  have hdom : ∀ᶠ t in l, ∀ i, ‖f t i‖ ≤ ‖f t₀ i‖ + |g i| := by
    filter_upwards [hs, hle] with t ht hgt i
    by_cases hi : i ∈ s
    · rw [ht hi, hs₀ hi]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · exact ((hgt i hi).trans (le_abs_self _)).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hta (i : ι) : Tendsto (fun t ↦ f t i) l (𝓝 (a i)) := by
    by_cases hi : i ∈ s
    · exact tendsto_const_nhds.congr' (hs.mono fun t ht ↦ (ht hi).symm)
    · exact hlim i hi
  exact ⟨hbd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
    le_of_tendsto (hta i).norm (hdom.mono fun t ht ↦ ht i),
    tendsto_tsum_of_dominated_convergence hbd hta hdom⟩

open Filter Topology in
/-- **Dominated convergence for `ℓ^r` norms.** If `0 ≤ b t j ≤ a j` with `∑ⱼ (a j)^r < ∞`, `r > 0`,
and each `b t j → 0` along `l`, then `(∑ⱼ (b t j)^r)^{1/r} → 0` along `l`. Applied to the weighted
blocks of `T t u - u`, this is strong continuity of a family of operators `T t` on a Besov space
with `q < ∞` that converge blockwise and are bounded blockwise. -/
theorem TauCeti.tendsto_tsum_rpow_rpow_of_dominated {α ι : Type*} {l : Filter α}
    {b : α → ι → ℝ} {a : ι → ℝ} {r : ℝ} (hr : 0 < r) (hb0 : ∀ t j, 0 ≤ b t j)
    (hba : ∀ t j, b t j ≤ a j) (hb : ∀ j, Tendsto (fun t ↦ b t j) l (𝓝 0))
    (ha : Summable fun j ↦ a j ^ r) :
    Tendsto (fun t ↦ (∑' j, b t j ^ r) ^ (1 / r)) l (𝓝 0) := by
  have hsum : Tendsto (fun t ↦ ∑' j, b t j ^ r) l (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence ha (fun j ↦ ?_) (.of_forall fun t j ↦ ?_)
    · have h := (hb j).rpow_const (Or.inr hr.le)
      rwa [Real.zero_rpow hr.ne'] at h
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb0 t j) r)]
      exact Real.rpow_le_rpow (hb0 t j) (hba t j) hr.le
  rw [tsum_zero] at hsum
  have h := hsum.rpow_const (Or.inr (one_div_pos.2 hr).le)
  rwa [Real.zero_rpow (one_div_pos.2 hr).ne'] at h

open Filter Topology in
/-- **Dominated convergence for `ℓ^∞` norms of null sequences.** If `0 ≤ b t j ≤ a j` with
`a j → 0` as `j → ∞`, and each `b t j → 0` along `l`, then `⨆ⱼ b t j → 0` along `l`: beyond some
`N` every `b t j` is small uniformly in `t`, and the finitely many others converge. -/
theorem TauCeti.tendsto_iSup_of_dominated {α : Type*} {l : Filter α} {b : α → ℕ → ℝ}
    {a : ℕ → ℝ} (hb0 : ∀ t j, 0 ≤ b t j) (hba : ∀ t j, b t j ≤ a j)
    (hb : ∀ j, Tendsto (fun t ↦ b t j) l (𝓝 0)) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun t ↦ ⨆ j, b t j) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha (ε / 2) (half_pos hε)
  have hlow : ∀ᶠ t in l, ∀ j ∈ Finset.range N, b t j < ε / 2 :=
    (Finset.range N).eventually_all.2 fun j _ ↦ (hb j).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hlow] with t ht
  rw [Real.dist_0_eq_abs, abs_of_nonneg (Real.iSup_nonneg (hb0 t))]
  refine lt_of_le_of_lt (ciSup_le fun j ↦ ?_) (half_lt_self hε)
  rcases lt_or_ge j N with hj | hj
  · exact (ht j (Finset.mem_range.2 hj)).le
  · have hNj := hN j hj
    rw [Real.dist_0_eq_abs] at hNj
    exact (hba t j).trans ((le_abs_self _).trans hNj.le)

open Filter Topology Metric in
/-- **Tannery's theorem for power series.** If the coefficients `a t k` tend to `b k` along `l`
for each `k`, and are bounded, eventually along `l`, by `M k` with `∑ₖ M k Rᵏ < ∞`, then the
power series `∑ₖ a t k zᵏ` tend to `∑ₖ b k zᵏ` uniformly on the closed ball `‖z‖ ≤ R`. -/
theorem TauCeti.tendstoUniformlyOn_tsum_mul_pow_of_dominated {ι 𝕜 : Type*} [NormedRing 𝕜]
    [CompleteSpace 𝕜] {l : Filter ι} {a : ι → ℕ → 𝕜} {b : ℕ → 𝕜} {M : ℕ → ℝ} {R : ℝ}
    (hlim : ∀ k, Tendsto (a · k) l (𝓝 (b k))) (hbound : ∀ᶠ t in l, ∀ k, ‖a t k‖ ≤ M k)
    (hM : Summable fun k ↦ M k * R ^ k) :
    TendstoUniformlyOn (fun t z ↦ ∑' k, a t k * z ^ k) (fun z ↦ ∑' k, b k * z ^ k) l
      (closedBall 0 R) := by
  rcases l.eq_or_neBot with rfl | _
  · simp [Metric.tendstoUniformlyOn_iff]
  rcases lt_or_ge R 0 with hR | hR
  · rw [closedBall_eq_empty.2 hR]
    exact tendstoUniformlyOn_empty
  have hb (k : ℕ) : ‖b k‖ ≤ M k :=
    le_of_tendsto (hlim k).norm (hbound.mono fun _ ht ↦ ht k)
  -- On the ball, `‖zᵏ‖ ≤ ρ k = C Rᵏ` with `C = max ‖1‖ 1`, the constant accounting for `k = 0`.
  set C := max ‖(1 : 𝕜)‖ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hρ0 (k : ℕ) : 0 ≤ C * R ^ k := by positivity
  have hMρ : Summable fun k ↦ M k * (C * R ^ k) := by
    simpa only [mul_left_comm] using hM.mul_left C
  -- Eventually, the weighted differences `‖a t k - b k‖ C Rᵏ` are dominated by `2 M k C Rᵏ`.
  have hdom : ∀ᶠ t in l, ∀ k, ‖a t k - b k‖ * (C * R ^ k) ≤ 2 * M k * (C * R ^ k) :=
    hbound.mono fun t ht k ↦ mul_le_mul_of_nonneg_right
      (by linarith [norm_sub_le (a t k) (b k), ht k, hb k]) (hρ0 k)
  -- The sums differ by at most `∑ₖ ‖a t k - b k‖ C Rᵏ`, which tends to `0` by Tannery's theorem.
  have he : Tendsto (fun t ↦ ∑' k, ‖a t k - b k‖ * (C * R ^ k)) l (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (hMρ.mul_left 2)
      (fun k ↦ (((hlim k).sub_const (b k)).norm.mul_const (C * R ^ k)))
      (hdom.mono fun t ht k ↦ ?_)
    · simpa using h
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (hρ0 k), ← mul_assoc 2]
    exact ht k
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 he).2 ε hε, hbound, hdom] with t het ht hd z hz
  rw [mem_closedBall_zero_iff] at hz
  have hzk (k : ℕ) : ‖z ^ k‖ ≤ C * R ^ k := by
    rcases k with _ | k
    · simp [C]
    · exact (norm_pow_le' z k.succ_pos).trans ((pow_le_pow_left₀ (norm_nonneg z) hz _).trans
        (le_mul_of_one_le_left (pow_nonneg hR _) hC))
  have hterm {c : ℕ → 𝕜} {N : ℕ → ℝ} (hc : ∀ k, ‖c k‖ ≤ N k) (k : ℕ) :
      ‖c k * z ^ k‖ ≤ N k * (C * R ^ k) :=
    (norm_mul_le _ _).trans (mul_le_mul (hc k) (hzk k) (norm_nonneg _)
      ((norm_nonneg _).trans (hc k)))
  have hdiff : Summable fun k ↦ ‖b k - a t k‖ * (C * R ^ k) :=
    (hMρ.mul_left 2).of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hρ0 k)) fun k ↦ by
      rw [norm_sub_rev, ← mul_assoc 2]
      exact hd k
  rw [dist_eq_norm, ← (hMρ.of_norm_bounded (hterm hb)).tsum_sub
    (hMρ.of_norm_bounded (hterm ht))]
  refine lt_of_le_of_lt (tsum_of_norm_bounded hdiff.hasSum fun k ↦ ?_) ?_
  · rw [← sub_mul]
    exact hterm (c := fun k ↦ b k - a t k) (fun _ ↦ le_rfl) k
  · simpa only [norm_sub_rev] using het

open Filter Topology Metric in
/-- **Tannery's theorem for entire power series.** If the coefficients `a t k` tend to `b k`
along `l` for each `k`, and are bounded, eventually along `l`, by `M k` with `∑ₖ M k Rᵏ < ∞` for
every `R`, then the power series `∑ₖ a t k zᵏ` tend to `∑ₖ b k zᵏ` locally uniformly. -/
theorem TauCeti.tendstoLocallyUniformly_tsum_mul_pow_of_dominated {ι 𝕜 : Type*} [NormedRing 𝕜]
    [CompleteSpace 𝕜] {l : Filter ι} {a : ι → ℕ → 𝕜} {b : ℕ → 𝕜} {M : ℕ → ℝ}
    (hlim : ∀ k, Tendsto (a · k) l (𝓝 (b k))) (hbound : ∀ᶠ t in l, ∀ k, ‖a t k‖ ≤ M k)
    (hM : ∀ R, Summable fun k ↦ M k * R ^ k) :
    TendstoLocallyUniformly (fun t z ↦ ∑' k, a t k * z ^ k) (fun z ↦ ∑' k, b k * z ^ k) l := by
  intro u hu x
  refine ⟨closedBall 0 (‖x‖ + 1), mem_of_superset (ball_mem_nhds x one_pos) fun y hy ↦ ?_,
    tendstoUniformlyOn_tsum_mul_pow_of_dominated hlim hbound (hM _) u hu⟩
  rw [mem_ball, dist_eq_norm] at hy
  rw [mem_closedBall_zero_iff]
  linarith [norm_le_insert' y x]
