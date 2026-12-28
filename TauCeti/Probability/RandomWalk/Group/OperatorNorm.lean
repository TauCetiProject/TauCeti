/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Basic
public import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.Convex.Sequence.LogConvex
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The spectral radius of a walk as an operator norm

For a random walk on a group `G` whose step law `μ : G → ℝ` is nonnegative, summable and
symmetric (`μ g⁻¹ = μ g`), the spectral radius `ρ(μ) = limsup p_n^(1/n)` of the walk is the norm
of the convolution operator `f ↦ μ ⋆ᵣ f` on `ℓ²(G)`: it is the least upper bound of
`‖μ ⋆ᵣ f‖₂ / ‖f‖₂` over the nonzero finitely supported `f`, and `‖μ ⋆ᵣ g‖₂ ≤ ρ(μ) ‖g‖₂` for every
square-summable `g`. No total mass `1` and no generation of `G` by the support of `μ` are
assumed.

## Main results

* `TauCeti.isLUB_l2Norm_ringConvolution_div`: `ρ(μ)` is the least upper bound of
  `‖μ ⋆ᵣ f‖₂ / ‖f‖₂` over the nonzero finitely supported `f`.
* `TauCeti.l2Norm_ringConvolution_le_walkSpectralRadius_mul`: `‖μ ⋆ᵣ g‖₂ ≤ ρ(μ) ‖g‖₂` for every
  square-summable `g`.
* `TauCeti.walkSpectralRadius_le_of_forall_finsupp`: for any summable `μ`, if
  `‖μ ⋆ᵣ f‖₂ ≤ r ‖f‖₂` for every finitely supported `f`, then `ρ(μ) ≤ r`.
* `TauCeti.l2Norm_convPow`: for summable symmetric `μ`, `‖μ^{*n}‖₂ = √p_{2n}`.
* `TauCeti.abs_tsum_ringConvolution_mul_le_walkSpectralRadius_mul`: the Rayleigh quotients are
  bounded by the spectral radius, `|⟨μ ⋆ᵣ g, g⟩| ≤ ρ(μ) ‖g‖₂²` for every square-summable `g`.

## Implementation notes

For the upper bound, fix a nonzero finitely supported `f` and put `b_n = ‖μ^{*n} ⋆ᵣ f‖₂`. Since
convolution by `μ` is symmetric for the `ℓ²` pairing, `b_{n+1}² = ⟨μ^{*n} ⋆ᵣ f, μ^{*(n+2)} ⋆ᵣ f⟩
≤ b_n b_{n+2}`, so the sequence is logarithmically convex and `b_1ⁿ ≤ b_0^(n-1) b_n`
(`TauCeti.pow_le_mul_pow_mul_pow_of_sq_le_mul`). Young's inequality gives
`b_n ≤ ‖μ^{*n}‖₂ ‖f‖₁ = √p_{2n} ‖f‖₁`
(`DiscreteConvolution.l2Norm_ringConvolution_le_of_summable_right`), so
`(b_1 / b_0)^(2n) ≤ (‖f‖₁ / b_0)² p_{2n}` and `b_1 / b_0 ≤ ρ(μ)`
(`TauCeti.le_walkSpectralRadius_of_pow_le_mul_returnProb`). The bound extends from finitely
supported functions to `ℓ²` (`DiscreteConvolution.l2Norm_ringConvolution_le_of_forall_finsupp`).

For the converse, a bound `‖μ ⋆ᵣ f‖₂ ≤ r ‖f‖₂` on finitely supported `f` extends to `ℓ²`, so
`‖μ^{*(n+1)}‖₂ ≤ r ‖μ^{*n}‖₂`, hence `|p_n| ≤ ‖μ^{*n}‖₂ ≤ rⁿ` and `ρ(μ) ≤ r`. This direction
needs neither symmetry nor nonnegativity of `μ`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 6.6 and its proof, pp. 184–185.
-/

public section

open Filter Topology DiscreteConvolution

namespace TauCeti

variable {G : Type*} [Group G] {μ : G → ℝ}

/-- For summable symmetric `μ`, `‖μ^{*n}‖₂ = √p_{2n}`. -/
theorem l2Norm_convPow (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    l2Norm (convPow μ n) = √(returnProb μ (2 * n)) := by
  rw [l2Norm_def, returnProb_two_mul hμ hs]

/-- The norms `b_n = ‖μ^{*n} ⋆ᵣ f‖₂` of the iterates of a finitely supported `f` under a summable
symmetric `μ` are logarithmically convex: `b_{n+1}² ≤ b_n b_{n+2}`. -/
private theorem sq_l2Norm_convPow_ringConvolution_le (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g)
    (f : G →₀ ℝ) (n : ℕ) :
    l2Norm (convPow μ (n + 1) ⋆ᵣ ⇑f) ^ 2 ≤
      l2Norm (convPow μ n ⋆ᵣ ⇑f) * l2Norm (convPow μ (n + 2) ⋆ᵣ ⇑f) := by
  have hf : Summable ⇑f := summable_of_hasFiniteSupport f.hasFiniteSupport
  set u : ℕ → G → ℝ := fun k ↦ convPow μ k ⋆ᵣ ⇑f
  have hu (k : ℕ) : Summable fun x ↦ u k x ^ 2 :=
    summable_ringConvolution_sq (hμ.convPow k) hf.sq
  have hsucc (k : ℕ) : μ ⋆ᵣ u k = u (k + 1) := by
    simp only [u]
    rw [convPow_succ', ringConvolution_assoc_of_summable_norm (by simpa using hμ.abs)
      (by simpa using (hμ.convPow k).abs) (by simpa using hf.abs)]
  calc l2Norm (u (n + 1)) ^ 2 = ∑' x, (μ ⋆ᵣ u n) x * u (n + 1) x := by
        rw [sq_l2Norm, hsucc]
        exact tsum_congr fun x ↦ sq _
    _ = ∑' x, u n x * u (n + 2) x := by
        rw [tsum_ringConvolution_mul_eq_tsum_mul_ringConvolution hμ hs (hu n) (hu (n + 1)), hsucc]
    _ ≤ l2Norm (u n) * l2Norm (u (n + 2)) :=
        (le_abs_self _).trans (abs_tsum_mul_le_l2Norm_mul_l2Norm (hu n) (hu (n + 2)))

/-- **Upper bound on finitely supported functions.** For nonnegative, summable, symmetric `μ` and
finitely supported `f`, `‖μ ⋆ᵣ f‖₂ ≤ ρ(μ) ‖f‖₂`. -/
private theorem l2Norm_ringConvolution_finsupp_le (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) (f : G →₀ ℝ) :
    l2Norm (μ ⋆ᵣ ⇑f) ≤ walkSpectralRadius μ * l2Norm ⇑f := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hf : Summable ⇑f := summable_of_hasFiniteSupport f.hasFiniteSupport
  set b : ℕ → ℝ := fun n ↦ l2Norm (convPow μ n ⋆ᵣ ⇑f)
  set C := ∑' x, |f x|
  have hb0 : b 0 = l2Norm ⇑f := by
    simp [b, Set.indicator_singleton]
  have hb1 : b 1 = l2Norm (μ ⋆ᵣ ⇑f) := by simp [b]
  have hb0pos : 0 < b 0 := hb0 ▸ l2Norm_finsupp_pos hf0
  set r := b 1 / b 0
  have hr0 : 0 ≤ r := div_nonneg (l2Norm_nonneg _) hb0pos.le
  -- `rⁿ ≤ (C / b_0) √p_{2n}`, from log-convexity and Young's inequality `b_n ≤ C √p_{2n}`
  have hpow (n : ℕ) (hn : 0 < n) : r ^ n ≤ C / b 0 * √(returnProb μ (2 * n)) := by
    have hlc := pow_le_mul_pow_mul_pow_of_sq_le_mul (a := b) (c := 1) (k := n) zero_le_one
      (l2Norm_nonneg _) (l2Norm_nonneg _) (fun j hj hjn ↦ by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simpa [b, one_mul] using sq_l2Norm_convPow_ringConvolution_le hμ hs f i) hn
    have hyoung : b n ≤ C * √(returnProb μ (2 * n)) := by
      rw [← l2Norm_convPow hμ hs]
      exact l2Norm_ringConvolution_le_of_summable_right (hμ.convPow n).sq hf
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [div_pow, div_le_iff₀ (pow_pos hb0pos _)]
    calc b 1 ^ (k + 1) ≤ b 0 ^ k * b (k + 1) := by simpa using hlc
      _ ≤ b 0 ^ k * (C * √(returnProb μ (2 * (k + 1)))) :=
          mul_le_mul_of_nonneg_left hyoung (by positivity)
      _ = C / b 0 * √(returnProb μ (2 * (k + 1))) * b 0 ^ (k + 1) := by
          field_simp
          ring
  -- so `r^(2n) ≤ (C / b_0)² p_{2n}`, and `r ≤ ρ(μ)`
  have hrρ : r ≤ walkSpectralRadius μ := by
    refine le_walkSpectralRadius_of_pow_le_mul_returnProb h0 hμ (K := (C / b 0) ^ 2)
      ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    rw [pow_mul', ← Real.sq_sqrt (returnProb_nonneg h0 (2 * n)), ← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg hr0 n) (hpow n hn) 2
  rw [← hb1, ← hb0]
  calc b 1 = r * b 0 := (div_mul_cancel₀ _ hb0pos.ne').symm
    _ ≤ walkSpectralRadius μ * b 0 := mul_le_mul_of_nonneg_right hrρ hb0pos.le

/-- **The walk operator is bounded by the spectral radius.** For nonnegative, summable, symmetric
`μ` on a group, `‖μ ⋆ᵣ g‖₂ ≤ ρ(μ) ‖g‖₂` for every square-summable `g`. -/
theorem l2Norm_ringConvolution_le_walkSpectralRadius_mul (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) {g : G → ℝ} (hg : Summable fun x ↦ g x ^ 2) :
    l2Norm (μ ⋆ᵣ g) ≤ walkSpectralRadius μ * l2Norm g :=
  l2Norm_ringConvolution_le_of_forall_finsupp hμ (l2Norm_ringConvolution_finsupp_le h0 hμ hs) hg

/-- **No smaller bound for the walk operator.** For summable `μ` on a group, if
`‖μ ⋆ᵣ f‖₂ ≤ r ‖f‖₂` for every finitely supported `f`, then `ρ(μ) ≤ r`. -/
theorem walkSpectralRadius_le_of_forall_finsupp (hμ : Summable μ) {r : ℝ}
    (hr : ∀ f : G →₀ ℝ, l2Norm (μ ⋆ᵣ ⇑f) ≤ r * l2Norm ⇑f) : walkSpectralRadius μ ≤ r := by
  have hr0 : 0 ≤ r := nonneg_of_forall_l2Norm_ringConvolution_le hr
  -- `‖μ^{*n}‖₂ ≤ rⁿ`, since the bound extends to the square-summable `μ^{*n}`
  have ha (n : ℕ) : l2Norm (convPow μ n) ≤ r ^ n := by
    induction n with
    | zero => classical simp [Set.indicator_singleton]
    | succ n ih =>
      rw [convPow_succ', pow_succ']
      exact (l2Norm_ringConvolution_le_of_forall_finsupp hμ hr (hμ.convPow n).sq).trans
        (mul_le_mul_of_nonneg_left ih hr0)
  -- so `|p_n| ≤ ‖μ^{*n}‖₂ ≤ rⁿ` and `|p_n^(1/n)| ≤ r` for `n ≥ 1`
  have hu (n : ℕ) (hn : n ≠ 0) : |returnProb μ n ^ (n : ℝ)⁻¹| ≤ r :=
    calc |returnProb μ n ^ (n : ℝ)⁻¹| ≤ |returnProb μ n| ^ (n : ℝ)⁻¹ :=
          Real.abs_rpow_le_abs_rpow _ _
      _ ≤ (r ^ n) ^ (n : ℝ)⁻¹ := by
          gcongr
          rw [returnProb_def]
          exact (abs_le_l2Norm (hμ.convPow n).sq 1).trans (ha n)
      _ = r := Real.pow_rpow_inv_natCast hr0 hn
  rw [walkSpectralRadius_def]
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
      ((eventually_ne_atTop 0).mono fun n hn ↦ (neg_le_of_abs_le (hu n hn))))
    ((eventually_ne_atTop 0).mono fun n hn ↦ (le_abs_self _).trans (hu n hn))

/-- **The spectral radius is the operator norm** (Lyons–Peres, Proposition 6.6). For nonnegative,
summable, symmetric `μ` on a group, `ρ(μ)` is the least upper bound of `‖μ ⋆ᵣ f‖₂ / ‖f‖₂` over
the nonzero finitely supported `f`, that is, the norm of convolution by `μ` on `ℓ²(G)`. -/
theorem isLUB_l2Norm_ringConvolution_div (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) :
    IsLUB {r | ∃ f : G →₀ ℝ, f ≠ 0 ∧ r = l2Norm (μ ⋆ᵣ ⇑f) / l2Norm ⇑f}
      (walkSpectralRadius μ) := by
  refine ⟨?_, fun r hr ↦ walkSpectralRadius_le_of_forall_finsupp hμ fun f ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    rw [div_le_iff₀ (l2Norm_finsupp_pos hf)]
    exact l2Norm_ringConvolution_finsupp_le h0 hμ hs f
  · rcases eq_or_ne f 0 with rfl | hf
    · simp
    · exact (div_le_iff₀ (l2Norm_finsupp_pos hf)).1 (hr ⟨f, hf, rfl⟩)

/-- **Rayleigh quotients are at most the spectral radius.** For nonnegative, summable, symmetric
`μ` on a group and square-summable `g`, `|⟨μ ⋆ᵣ g, g⟩| ≤ ρ(μ) ‖g‖₂²`. -/
theorem abs_tsum_ringConvolution_mul_le_walkSpectralRadius_mul (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) {g : G → ℝ} (hg : Summable fun x ↦ g x ^ 2) :
    |∑' x, (μ ⋆ᵣ g) x * g x| ≤ walkSpectralRadius μ * l2Norm g ^ 2 :=
  calc |∑' x, (μ ⋆ᵣ g) x * g x| ≤ l2Norm (μ ⋆ᵣ g) * l2Norm g :=
        abs_tsum_mul_le_l2Norm_mul_l2Norm (summable_ringConvolution_sq hμ hg) hg
    _ ≤ walkSpectralRadius μ * l2Norm g * l2Norm g :=
        mul_le_mul_of_nonneg_right
          (l2Norm_ringConvolution_le_walkSpectralRadius_mul h0 hμ hs hg) (l2Norm_nonneg _)
    _ = walkSpectralRadius μ * l2Norm g ^ 2 := by ring

end TauCeti
