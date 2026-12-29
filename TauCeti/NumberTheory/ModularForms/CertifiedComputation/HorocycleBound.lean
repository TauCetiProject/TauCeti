/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.QuasiPeriodic.ShiftedSeries
public import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Normed.Group.Basic

/-!
# A horocycle bound from automorphy under `S` and retained coefficients

Let `F : ℂ → (ι → ℂ)` have components with shifted expansions
`F τ i = ∑ₙ a i n exp(2πi(n + r i)τ)` on the upper half-plane, with coefficients vanishing
below `n₀ i`, and suppose that on the horocycle segment `τ = x + iy₀`, `|x| ≤ 1/2`, it satisfies
the transformation law under `S : τ ↦ -1/τ` in the inverted form
`F τ = τ⁻ᵏ ρ(S)⁻¹ F(-1/τ)`, where `ρ(S)⁻¹` is a matrix of sup-norm operator bound `s`.
Retain the coefficients with `n₀ i ≤ n < N i` and record them rescaled to a height `y`, as
`a i n exp(-2π(n + r i)y)`.

For `0 < y₀ < √3/2`, the image `-1/τ` of the segment lies in the strip
`r₀ ≤ Im ≤ 1/y₀` with `r₀ = y₀ / (1/4 + y₀²) > y₀`. There the retained part is controlled by the
rescaled coefficients through the endpoint weights `A`, and the discarded part by the geometric
tail factor `δ` times the supremum `M₀` of `‖F‖` on the segment, since that supremum bounds every
coefficient (`TauCeti.norm_le_iSup_norm_mul_exp`). Automorphy under `S` then gives
`M₀ ≤ σ(A U + δ M₀)` with `σ = y₀⁻ᵏ s`, so if `σδ < 1`, then
`M₀ ≤ σ A U / (1 - σδ)` whenever `U` bounds the rescaled retained coefficients.
This is an a priori estimate of a modular function by finitely many of its coefficients, intended
for making the Fourier collocation (Hejhal's) method rigorous.

## Main results

* `TauCeti.bddAbove_range_norm_apply_add_mul_I`: `‖F‖` is bounded on the segment, so `M₀` is a
  genuine supremum.
* `TauCeti.norm_le_iSup_norm_mul_exp`: `‖a i n‖ ≤ M₀ exp(2π(n + r i)y₀)`.
* `TauCeti.iSup_norm_apply_add_mul_I_le_of_eq_smul_mulVec`: `M₀ ≤ σ A U / (1 - σδ)`, with the
  pointwise form `TauCeti.norm_apply_add_mul_I_le_of_eq_smul_mulVec`.

## References

* D. Berghaus, H. Monien and D. Radchenko, *On the computation of modular forms on noncongruence
  subgroups*, arXiv:2207.13365, §3.1 (Hejhal's method and its numerical formulation; the bounds
  proved here are not taken from that paper).
-/

public section

open Complex Finset
open scoped Real Matrix

namespace TauCeti

/-- On the centered horocycle segment `|Re τ| ≤ 1/2` at nonnegative height, the height of
`-τ⁻¹` is at least `Im τ / (1/4 + (Im τ)²)`. -/
theorem im_div_quarter_add_sq_le_im_neg_inv {τ : ℂ} (hre : |τ.re| ≤ 1 / 2) (him : 0 ≤ τ.im) :
    τ.im / (1 / 4 + τ.im ^ 2) ≤ (-τ⁻¹).im := by
  simpa only [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] using
    div_sq_add_sq_le_im_neg_inv hre him

/-- At positive height, the inverted weight factor `(τ ^ k)⁻¹` multiplies an upper bound on
the norm of a vector by at most `(Im τ ^ k)⁻¹`. -/
theorem norm_inv_pow_smul_le_of_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {τ : ℂ} {k : ℕ} {v : E} {B : ℝ} (him : 0 < τ.im) (hB : ‖v‖ ≤ B) :
    ‖(τ ^ k)⁻¹ • v‖ ≤ (τ.im ^ k)⁻¹ * B := by
  have hpow : τ.im ^ k ≤ ‖τ‖ ^ k := pow_le_pow_left₀ him.le (im_le_norm τ) k
  refine (norm_smul_le _ _).trans ?_
  rw [norm_inv, norm_pow]
  exact mul_le_mul (inv_anti₀ (pow_pos him _) hpow) hB (norm_nonneg _) (by positivity)

/-- **Finiteness of the horocycle supremum.** If the components of `F` have shifted expansions
`F τ i = ∑ₙ a i n exp(2πi(n + r i)τ)` on the horizontal line `Im τ = y₀`, then `‖F‖` is bounded
on the horocycle segment `x + iy₀`, `|x| ≤ 1/2`. -/
theorem bddAbove_range_norm_apply_add_mul_I {ι : Type*} [Fintype ι] {F : ℂ → ι → ℂ}
    {a : ι → ℤ → ℂ} {r : ι → ℝ} {y₀ : ℝ}
    (hF : ∀ i (x : ℝ),
      HasSum (fun n : ℤ ↦ a i n * cexp (2 * π * I * (n + r i) * (x + y₀ * I))) (F (x + y₀ * I) i)) :
    BddAbove (Set.range fun t : Set.Icc (-(1 / 2) : ℝ) (1 / 2) ↦ ‖F (t + y₀ * I)‖) := by
  refine ⟨∑ i, ∑' n, ‖a i n‖ * Real.exp (-(2 * π * (n + r i) * y₀)), ?_⟩
  rintro _ ⟨t, rfl⟩
  have hnonneg (i : ι) : 0 ≤ ∑' n, ‖a i n‖ * Real.exp (-(2 * π * (n + r i) * y₀)) :=
    tsum_nonneg fun n ↦ by positivity
  refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ ↦ hnonneg i)).2 fun i ↦ ?_
  have hterm (x : ℝ) (n : ℤ) : ‖a i n * cexp (2 * π * I * (n + r i) * (x + y₀ * I))‖ =
      ‖a i n‖ * Real.exp (-(2 * π * (n + r i) * y₀)) := by
    rw [norm_mul_cexp, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  -- convergence of a series in `ℂ` is absolute
  have habs : Summable fun n : ℤ ↦ ‖a i n‖ * Real.exp (-(2 * π * (n + r i) * y₀)) := by
    simpa only [hterm 0] using summable_norm_iff.2 (hF i 0).summable
  exact ((hF i t).norm_le_of_bounded habs.hasSum fun n ↦ (hterm t n).le).trans
    (single_le_sum (fun i _ ↦ hnonneg i) (mem_univ i))

/-- **Coefficient bound from the horocycle supremum.** If the components of `F` have shifted
expansions `F τ i = ∑ₙ a i n exp(2πi(n + r i)τ)` on the horizontal line `Im τ = y₀`, then each
coefficient satisfies `‖a i n‖ ≤ M₀ exp(2π(n + r i)y₀)`, where `M₀` is the supremum of `‖F‖` on
the horocycle segment `x + iy₀`, `|x| ≤ 1/2`. -/
theorem norm_le_iSup_norm_mul_exp {ι : Type*} [Fintype ι] {F : ℂ → ι → ℂ}
    {a : ι → ℤ → ℂ} {r : ι → ℝ} {y₀ : ℝ}
    (hF : ∀ i (x : ℝ),
      HasSum (fun n : ℤ ↦ a i n * cexp (2 * π * I * (n + r i) * (x + y₀ * I))) (F (x + y₀ * I) i))
    (i : ι) (n : ℤ) :
    ‖a i n‖ ≤ (⨆ t : Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖F (t + y₀ * I)‖) *
      Real.exp (2 * π * (n + r i) * y₀) :=
  norm_le_mul_exp_of_hasSum_mul_cexp (f := fun τ ↦ F τ i) (c := -(1 / 2)) (hF i)
    (fun t ht ↦ (norm_le_pi_norm _ i).trans
      (le_ciSup (bddAbove_range_norm_apply_add_mul_I hF) ⟨t, ht.1, by linarith [ht.2]⟩)) n

/-- On the strip `h₁ ≤ Im z ≤ h₂` above `y₀`, the vector `F z` is at most the retained part
`A U` plus the tail `δ M`, when `M` bounds every coefficient at height `y₀`. -/
private lemma norm_apply_le_mul_add_mul {ι : Type*} [Fintype ι] [Nonempty ι] {F : ℂ → ι → ℂ}
    {a : ι → ℤ → ℂ} {r : ι → ℝ} {n₀ N : ι → ℤ} {y₀ y h₁ h₂ A δ U M : ℝ} (hh : y₀ < h₁)
    (hM : 0 ≤ M) (hU₀ : 0 ≤ U) (ha : ∀ i, ∀ n < n₀ i, a i n = 0) (hN : ∀ i, 0 ≤ N i + r i)
    (hcoeff : ∀ i n, ‖a i n‖ ≤ M * Real.exp (2 * π * (n + r i) * y₀))
    (hA : ∀ i, ∑ n ∈ Ico (n₀ i) (N i), max (Real.exp (-(2 * π * (n + r i) * (h₁ - y))))
        (Real.exp (-(2 * π * (n + r i) * (h₂ - y)))) ≤ A)
    (hδ : ∀ i, Real.exp (-(2 * π * (N i + r i) * (h₁ - y₀))) /
      (1 - Real.exp (-(2 * π * (h₁ - y₀)))) ≤ δ)
    (hU : ∀ i, ∀ n ∈ Ico (n₀ i) (N i), ‖a i n‖ * Real.exp (-(2 * π * (n + r i) * y)) ≤ U)
    {z : ℂ} (hz₁ : h₁ ≤ z.im) (hz₂ : z.im ≤ h₂)
    (hF : ∀ i, HasSum (fun n : ℤ ↦ a i n * cexp (2 * π * I * (n + r i) * z)) (F z i)) :
    ‖F z‖ ≤ A * U + δ * M := by
  refine (pi_norm_le_iff_of_nonempty _).2 fun i ↦ ?_
  have htail := norm_sub_sum_Ico_mul_cexp_le (ha i) (hN i) hh (fun n _ ↦ hcoeff i n) hz₁ (hF i)
  have hret := norm_sum_mul_cexp_le (Ico (n₀ i) (N i)) hz₁ hz₂ (hU i)
  calc ‖F z i‖
      ≤ ‖∑ n ∈ Ico (n₀ i) (N i), a i n * cexp (2 * π * I * (n + r i) * z)‖ +
          ‖F z i - ∑ n ∈ Ico (n₀ i) (N i), a i n * cexp (2 * π * I * (n + r i) * z)‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ U * A + M * δ := add_le_add (hret.trans (by gcongr; exact hA i))
        (htail.trans (by gcongr; exact hδ i))
    _ = A * U + δ * M := by ring

/-- **Horocycle bound from retained coefficients.** Let `F : ℂ → (ι → ℂ)` have the shifted
expansions `F τ i = ∑ₙ a i n exp(2πi(n + r i)τ)` on the upper half-plane, with coefficients
vanishing below `n₀ i` and cutoffs `N i` satisfying `N i + r i ≥ 0`. Suppose that on the segment
`τ = x + iy₀`, `|x| ≤ 1/2`, with `0 < y₀` and `y₀² < 3/4`, it satisfies
`F τ = τ⁻ᵏ (Sinv *ᵥ F(-1/τ))` for a matrix `Sinv` with `‖Sinv *ᵥ v‖ ≤ s ‖v‖`. Put
`r₀ = y₀ / (1/4 + y₀²)` and let `A` bound, for every component, the sum over the retained indices
`n₀ i ≤ n < N i` of the larger of `exp(-2π(n + r i)(r₀ - y))` and `exp(-2π(n + r i)(1/y₀ - y))`,
and `δ` bound every tail factor `exp(-2π(N i + r i)(r₀ - y₀)) / (1 - exp(-2π(r₀ - y₀)))`.
If `σ = y₀⁻ᵏ s` satisfies `σδ < 1` and `U ≥ 0` bounds the rescaled retained coefficients
`‖a i n‖ exp(-2π(n + r i)y)`, then the supremum of `‖F‖` on the segment is at most
`σ A U / (1 - σδ)`. -/
theorem iSup_norm_apply_add_mul_I_le_of_eq_smul_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ℂ → ι → ℂ} {a : ι → ℤ → ℂ} {r : ι → ℝ} {n₀ N : ι → ℤ} {k : ℕ} {Sinv : Matrix ι ι ℂ}
    {y₀ y s A δ U : ℝ} (hy₀ : 0 < y₀) (hy₀' : y₀ ^ 2 < 3 / 4)
    (hF : ∀ i τ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ a i n * cexp (2 * π * I * (n + r i) * τ)) (F τ i))
    (ha : ∀ i, ∀ n < n₀ i, a i n = 0) (hN : ∀ i, 0 ≤ N i + r i)
    (hS : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      F (x + y₀ * I) = ((x + y₀ * I) ^ k)⁻¹ • (Sinv *ᵥ F (-(x + y₀ * I)⁻¹)))
    (hs : ∀ v : ι → ℂ, ‖Sinv *ᵥ v‖ ≤ s * ‖v‖)
    (hA : ∀ i, ∑ n ∈ Ico (n₀ i) (N i),
      max (Real.exp (-(2 * π * (n + r i) * (y₀ / (1 / 4 + y₀ ^ 2) - y))))
        (Real.exp (-(2 * π * (n + r i) * (y₀⁻¹ - y)))) ≤ A)
    (hδ : ∀ i, Real.exp (-(2 * π * (N i + r i) * (y₀ / (1 / 4 + y₀ ^ 2) - y₀))) /
      (1 - Real.exp (-(2 * π * (y₀ / (1 / 4 + y₀ ^ 2) - y₀)))) ≤ δ)
    (hσδ : (y₀ ^ k)⁻¹ * s * δ < 1) (hU₀ : 0 ≤ U)
    (hU : ∀ i, ∀ n ∈ Ico (n₀ i) (N i), ‖a i n‖ * Real.exp (-(2 * π * (n + r i) * y)) ≤ U) :
    ⨆ t : Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖F (t + y₀ * I)‖ ≤
      (y₀ ^ k)⁻¹ * s * A * U / (1 - (y₀ ^ k)⁻¹ * s * δ) := by
  set r₀ := y₀ / (1 / 4 + y₀ ^ 2) with hr₀_def
  set σ := (y₀ ^ k)⁻¹ * s with hσ_def
  have hr₀ : y₀ < r₀ := by
    rw [hr₀_def, lt_div_iff₀ (by positivity)]
    nlinarith
  have hs₀ : 0 ≤ s :=
    (subsingleton_or_nonneg_of_norm_le hs).resolve_left (not_subsingleton _)
  have : Nonempty (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  set M₀ := ⨆ t : Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖F (t + y₀ * I)‖
  have hM₀ : 0 ≤ M₀ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  -- the bound at one point of the segment, through automorphy under `S`
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
      ‖F (t + y₀ * I)‖ ≤ σ * (A * U + δ * M₀) := by
    have him : ((t : ℂ) + y₀ * I).im = y₀ := by simp
    have hz₁ : r₀ ≤ (-((t : ℂ) + y₀ * I)⁻¹).im := by
      simpa only [hr₀_def, him] using im_div_quarter_add_sq_le_im_neg_inv (τ := t + y₀ * I)
        (by simpa using abs_le.2 ht) (him.symm ▸ hy₀.le)
    have hz₂ : (-((t : ℂ) + y₀ * I)⁻¹).im ≤ y₀⁻¹ := by
      have h := im_neg_inv_le_inv_im (w := t + y₀ * I) (him.symm ▸ hy₀.le)
      rwa [him] at h
    have hz := norm_apply_le_mul_add_mul hr₀ hM₀ hU₀ ha hN
      (norm_le_iSup_norm_mul_exp fun i x ↦ hF i _ (by simpa using hy₀))
      hA hδ hU hz₁ hz₂ fun i ↦ hF i _ ((hy₀.trans hr₀).trans_le hz₁)
    rw [hS t ht, hσ_def, mul_assoc]
    simpa only [him] using
      norm_inv_pow_smul_le_of_norm_le (τ := t + y₀ * I) (k := k) (him.symm ▸ hy₀)
        ((hs _).trans (mul_le_mul_of_nonneg_left hz hs₀))
  -- `M₀ ≤ σ(A U + δ M₀)`, solved for `M₀`
  have hM₀le : M₀ ≤ σ * (A * U + δ * M₀) := ciSup_le fun t ↦ hpt t t.property
  have hden : 0 < 1 - σ * δ := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-- **Pointwise horocycle bound from retained coefficients.** Under the hypotheses of
`TauCeti.iSup_norm_apply_add_mul_I_le_of_eq_smul_mulVec`, `‖F(x + iy₀)‖ ≤ σ A U / (1 - σδ)` at
every point of the segment `|x| ≤ 1/2`. -/
theorem norm_apply_add_mul_I_le_of_eq_smul_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ℂ → ι → ℂ} {a : ι → ℤ → ℂ} {r : ι → ℝ} {n₀ N : ι → ℤ} {k : ℕ} {Sinv : Matrix ι ι ℂ}
    {y₀ y s A δ U : ℝ} (hy₀ : 0 < y₀) (hy₀' : y₀ ^ 2 < 3 / 4)
    (hF : ∀ i τ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ a i n * cexp (2 * π * I * (n + r i) * τ)) (F τ i))
    (ha : ∀ i, ∀ n < n₀ i, a i n = 0) (hN : ∀ i, 0 ≤ N i + r i)
    (hS : ∀ x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      F (x + y₀ * I) = ((x + y₀ * I) ^ k)⁻¹ • (Sinv *ᵥ F (-(x + y₀ * I)⁻¹)))
    (hs : ∀ v : ι → ℂ, ‖Sinv *ᵥ v‖ ≤ s * ‖v‖)
    (hA : ∀ i, ∑ n ∈ Ico (n₀ i) (N i),
      max (Real.exp (-(2 * π * (n + r i) * (y₀ / (1 / 4 + y₀ ^ 2) - y))))
        (Real.exp (-(2 * π * (n + r i) * (y₀⁻¹ - y)))) ≤ A)
    (hδ : ∀ i, Real.exp (-(2 * π * (N i + r i) * (y₀ / (1 / 4 + y₀ ^ 2) - y₀))) /
      (1 - Real.exp (-(2 * π * (y₀ / (1 / 4 + y₀ ^ 2) - y₀)))) ≤ δ)
    (hσδ : (y₀ ^ k)⁻¹ * s * δ < 1) (hU₀ : 0 ≤ U)
    (hU : ∀ i, ∀ n ∈ Ico (n₀ i) (N i), ‖a i n‖ * Real.exp (-(2 * π * (n + r i) * y)) ≤ U)
    {x : ℝ} (hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ‖F (x + y₀ * I)‖ ≤ (y₀ ^ k)⁻¹ * s * A * U / (1 - (y₀ ^ k)⁻¹ * s * δ) :=
  (le_ciSup (bddAbove_range_norm_apply_add_mul_I fun i x ↦ hF i _ (by simpa using hy₀))
    ⟨x, hx⟩).trans
    (iSup_norm_apply_add_mul_I_le_of_eq_smul_mulVec hy₀ hy₀' hF ha hN hS hs hA hδ hσδ hU₀ hU)

end TauCeti
