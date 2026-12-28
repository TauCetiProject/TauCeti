/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Projection
import TauCeti.LinearAlgebra.Matrix.Determinant.Cauchy
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-!
# The `L²` distance from a power to a span of powers

For real exponents `q` and distinct `λ₀, …, λₙ₋₁`, all greater than `-1/2`, the squared
`L²[0, 1]` distance from `x ^ q` to the span of the powers `x ^ λₖ` is
`(2q + 1)⁻¹ ∏ₖ ((q - λₖ) / (q + λₖ + 1)) ^ 2`. The span is dense in `L²[0, 1]` exactly when these
distances tend to `0` for every natural `q`, which is how the `L²` Müntz theorem is proved.

The powers are square integrable on `(0, 1)`, with `⟪x ^ α, x ^ β⟫ = (α + β + 1)⁻¹`, so their Gram
matrix is the Cauchy matrix of the numbers `λₖ + 1/2`. The squared distance is the ratio of two
Gram determinants (`Matrix.det_gram_sumElim_eq_mul_infDist_sq`), each evaluated by Cauchy's
determinant formula.

## Main results

* `TauCeti.iInf_integral_sq_rpow_sub_sum`: for `q > -1/2` and distinct `λₖ > -1/2`,
  `⨅ c, ∫₀¹ (x ^ q - ∑ₖ cₖ x ^ λₖ) ^ 2 = (2q + 1)⁻¹ ∏ₖ ((q - λₖ) / (q + λₖ + 1)) ^ 2`.
* `TauCeti.infDist_toLp_rpow_span_sq`: the same identity for the squared distance in `L²(0, 1)`
  from `x ^ q` to the span of the `x ^ λₖ`.
* `TauCeti.exists_eLpNorm_rpow_sub_lt_iff_prod`: some combination of the `x ^ λₖ`, `k ∈ s`, is
  within `ε` of `x ^ q` in the `L²[0, 1]` seminorm if and only if this squared distance is less
  than `ε ^ 2`.
* `TauCeti.sq_mul_prod_le_integral_sq_sum_rpow`: the resulting explicit bound for a coefficient of a
  combination of powers in terms of its `L²[0, 1]` norm.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Theorem 5.4, pp. 346–347.
* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.2, E.2 c], p. 177.
* B. Braams, lean-CKMA (<https://github.com/bjbraams/lean-CKMA>),
  `CKMA/Analysis/Approximation/Polynomial/Muntz.lean`: an earlier formalization of this `L²`
  residual, for strictly increasing exponents with `λ₀ > 0`, on the way to the `C[0, 1]` Müntz
  theorem.
-/

public section

noncomputable section

open MeasureTheory Set Finset Matrix
open scoped InnerProductSpace ENNReal

namespace TauCeti

/-- The `L²(0, 1)` inner product of two powers with exponents greater than `-1/2`. -/
private theorem inner_toLp_rpow {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    ⟪(memLp_two_rpow_restrict_Ioo hα).toLp, (memLp_two_rpow_restrict_Ioo hβ).toLp⟫_ℝ =
      (α + β + 1)⁻¹ := by
  rw [L2.toLp_inner_of_ae_eq (memLp_two_rpow_restrict_Ioo hα)
    (memLp_two_rpow_restrict_Ioo hβ).coeFn_toLp]
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, x ^ (α + β) :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [Real.inner_apply, Real.rpow_add hx.1, mul_comm]
    _ = (α + β + 1)⁻¹ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith)), Real.one_rpow,
        Real.zero_rpow (by linarith), sub_zero, one_div]

/-- The squared `L²(0, 1)` distance from a power to a combination of powers is the integral of
the squared difference over `[0, 1]`. -/
private theorem dist_toLp_rpow_sum_sq {ι : Type*} [Fintype ι] {q : ℝ} (hq : -1 / 2 < q)
    {lam : ι → ℝ} (hlam : ∀ k, -1 / 2 < lam k) (c : ι → ℝ) :
    dist (memLp_two_rpow_restrict_Ioo hq).toLp
        (∑ k, c k • (memLp_two_rpow_restrict_Ioo (hlam k)).toLp) ^ 2 =
      ∫ x in (0 : ℝ)..1, (x ^ q - ∑ k, c k * x ^ lam k) ^ 2 := by
  have h : (memLp_two_rpow_restrict_Ioo hq).toLp -
        ∑ k, c k • (memLp_two_rpow_restrict_Ioo (hlam k)).toLp
      =ᵐ[volume.restrict (Ioo 0 1)] fun x ↦ x ^ q - ∑ k, c k * x ^ lam k :=
    Lp.coeFn_sub_ae_eq_of_ae_eq (memLp_two_rpow_restrict_Ioo hq).coeFn_toLp
      (Lp.coeFn_finsetSum_smul_toLp (fun k ↦ memLp_two_rpow_restrict_Ioo (hlam k)) c)
  rw [dist_eq_norm, L2.norm_sq_eq_intervalIntegral_sq_of_ae_eq zero_le_one h]

/-- The Gram matrix in `L²(0, 1)` of powers with exponents `λₖ > -1/2` is the Cauchy matrix of
the numbers `λₖ + 1/2`. -/
private theorem gram_toLp_rpow {ι : Type*} {lam : ι → ℝ} (hlam : ∀ k, -1 / 2 < lam k) :
    gram ℝ (fun k ↦ (memLp_two_rpow_restrict_Ioo (hlam k)).toLp) =
      of fun i j ↦ ((lam i + 1 / 2) + (lam j + 1 / 2))⁻¹ := by
  ext i j
  rw [gram_apply, of_apply, inner_toLp_rpow (hlam i) (hlam j)]
  ring_nf

/-- Removing the first of `n + 1` powers divides their Gram determinant by
`(2μ₀ + 1)⁻¹ ∏ᵢ ((μ₀ - μᵢ₊₁) / (μ₀ + μᵢ₊₁ + 1)) ^ 2`. -/
private theorem det_gram_toLp_rpow_succ {n : ℕ} {μ : Fin (n + 1) → ℝ}
    (hμ : ∀ i, -1 / 2 < μ i) :
    (gram ℝ fun i ↦ (memLp_two_rpow_restrict_Ioo (hμ i)).toLp).det =
      (2 * μ 0 + 1)⁻¹ * (∏ i : Fin n, ((μ 0 - μ i.succ) / (μ 0 + μ i.succ + 1)) ^ 2) *
        (gram ℝ fun i : Fin n ↦ (memLp_two_rpow_restrict_Ioo (hμ i.succ)).toLp).det := by
  rw [gram_toLp_rpow hμ, gram_toLp_rpow (lam := fun i : Fin n ↦ μ i.succ) fun i ↦ hμ i.succ,
    det_cauchy_succ _ _ fun i j ↦ by linarith [hμ i, hμ j]]
  congr 1
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  · ring
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [div_mul_div_comm, div_pow]
    congr 1 <;> ring

/-- The infimum of the squared `L²(0, 1)` distances from `x ^ q` to the combinations of the powers
`x ^ λₖ` is the squared distance from `x ^ q` to their span. -/
private theorem iInf_integral_sq_rpow_sub_sum_eq_infDist_sq {ι : Type*} [Fintype ι] {q : ℝ}
    (hq : -1 / 2 < q) {lam : ι → ℝ} (hlam : ∀ k, -1 / 2 < lam k) :
    ⨅ c : ι → ℝ, ∫ x in (0 : ℝ)..1, (x ^ q - ∑ k, c k * x ^ lam k) ^ 2 =
      Metric.infDist (memLp_two_rpow_restrict_Ioo hq).toLp
        (Submodule.span ℝ (range fun k ↦ (memLp_two_rpow_restrict_Ioo (hlam k)).toLp) : Set _) ^
          2 := by
  set K := Submodule.span ℝ (range fun k ↦ (memLp_two_rpow_restrict_Ioo (hlam k)).toLp)
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_range _)
  simp_rw [← dist_toLp_rpow_sum_sq hq hlam]
  -- The infimum is attained at the orthogonal projection onto `K`.
  obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (K.starProjection_apply_mem (memLp_two_rpow_restrict_Ioo hq).toLp)
  refine le_antisymm ((ciInf_le ⟨0, ?_⟩ c₀).trans_eq ?_) (le_ciInf fun c ↦
    pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem (K.sum_mem fun k _ ↦
      K.smul_mem _ (Submodule.subset_span (mem_range_self k)))) 2)
  · rintro _ ⟨c, rfl⟩
    positivity
  · rw [hc₀, K.dist_starProjection_eq_infDist]

/-- Completing the powers `x ^ λₖ`, `λₖ > -1/2`, by `x ^ q`, `q > -1/2`, multiplies their Gram
determinant in `L²(0, 1)` by `(2q + 1)⁻¹ ∏ₖ ((q - λₖ) / (q + λₖ + 1)) ^ 2`. -/
private theorem det_gram_sumElim_toLp_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ}
    (hq : -1 / 2 < q) {lam : ι → ℝ} (hlam : ∀ k, -1 / 2 < lam k) :
    (gram ℝ (Sum.elim (fun k ↦ (memLp_two_rpow_restrict_Ioo (hlam k)).toLp)
      fun _ : Unit ↦ (memLp_two_rpow_restrict_Ioo hq).toLp)).det =
      (2 * q + 1)⁻¹ * (∏ k, ((q - lam k) / (q + lam k + 1)) ^ 2) *
        (gram ℝ fun k ↦ (memLp_two_rpow_restrict_Ioo (hlam k)).toLp).det := by
  -- List `x ^ q` first and the `x ^ λₖ` after it, as the powers with exponents `μ`.
  set σ := (Fintype.equivFin ι).symm
  set e : Fin (Fintype.card ι + 1) ≃ ι ⊕ Unit :=
    (finSuccEquiv _).trans ((Equiv.optionEquivSumPUnit _).trans (Equiv.sumCongr σ (.refl _)))
  set μ : Fin (Fintype.card ι + 1) → ℝ := Fin.cons q (lam ∘ σ)
  have hμ : ∀ i, -1 / 2 < μ i := Fin.cases hq fun i ↦ hlam (σ i)
  have he : Sum.elim (fun k ↦ (memLp_two_rpow_restrict_Ioo (hlam k)).toLp)
      (fun _ : Unit ↦ (memLp_two_rpow_restrict_Ioo hq).toLp) ∘ e =
      fun i ↦ (memLp_two_rpow_restrict_Ioo (hμ i)).toLp := by
    ext1 i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;>
      simp only [e, μ, Function.comp_apply, Equiv.trans_apply, finSuccEquiv_zero,
        finSuccEquiv_succ, Equiv.optionEquivSumPUnit_none, Equiv.optionEquivSumPUnit_some,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_succ, Equiv.refl_apply]
  rw [← det_submatrix_equiv_self e, submatrix_gram, he, det_gram_toLp_rpow_succ hμ,
    ← det_submatrix_equiv_self σ, submatrix_gram, ← Equiv.prod_comp σ]
  simp only [μ, Fin.cons_zero, Fin.cons_succ, Function.comp_def]

/-- **The `L²` distance from a power to a span of powers.** For `q > -1/2` and distinct exponents
`λₖ > -1/2`, the squared `L²[0, 1]` distance from `x ^ q` to the span of the `x ^ λₖ` is
`(2q + 1)⁻¹ ∏ₖ ((q - λₖ) / (q + λₖ + 1)) ^ 2`. It vanishes exactly when `q` is one of the `λₖ`. -/
theorem iInf_integral_sq_rpow_sub_sum {ι : Type*} [Fintype ι] {q : ℝ} (hq : -1 / 2 < q)
    {lam : ι → ℝ} (hlam : ∀ k, -1 / 2 < lam k) (hinj : Function.Injective lam) :
    ⨅ c : ι → ℝ, ∫ x in (0 : ℝ)..1, (x ^ q - ∑ k, c k * x ^ lam k) ^ 2 =
      (2 * q + 1)⁻¹ * ∏ k, ((q - lam k) / (q + lam k + 1)) ^ 2 := by
  classical
  set v := fun k ↦ (memLp_two_rpow_restrict_Ioo (hlam k)).toLp
  have hdet : (gram ℝ v).det ≠ 0 := by
    rw [gram_toLp_rpow hlam, det_cauchy_ne_zero_iff fun i j ↦ by linarith [hlam i, hlam j]]
    exact ⟨fun i j h ↦ hinj (by simpa using h), fun i j h ↦ hinj (by simpa using h)⟩
  have hcompl := det_gram_sumElim_eq_mul_infDist_sq (𝕜 := ℝ) v (memLp_two_rpow_restrict_Ioo hq).toLp
  rw [det_gram_sumElim_toLp_rpow hq hlam, RCLike.ofReal_real_eq_id, id] at hcompl
  rw [iInf_integral_sq_rpow_sub_sum_eq_infDist_sq hq hlam]
  refine mul_left_cancel₀ hdet ?_
  rw [← hcompl]
  ring

/-- **The `L²` distance from a power to a span of powers**, as a distance in `L²(0, 1)`: for
`q > -1/2` and distinct exponents `λₖ > -1/2`, the squared distance from `x ^ q` to the span of
the `x ^ λₖ` is `(2q + 1)⁻¹ ∏ₖ ((q - λₖ) / (q + λₖ + 1)) ^ 2`. -/
theorem infDist_toLp_rpow_span_sq {ι : Type*} [Fintype ι] {q : ℝ} (hq : -1 / 2 < q)
    {lam : ι → ℝ} (hlam : ∀ k, -1 / 2 < lam k) (hinj : Function.Injective lam) :
    Metric.infDist (memLp_two_rpow_restrict_Ioo hq).toLp
        (Submodule.span ℝ (range fun k ↦ (memLp_two_rpow_restrict_Ioo (hlam k)).toLp) : Set _) ^ 2 =
      (2 * q + 1)⁻¹ * ∏ k, ((q - lam k) / (q + lam k + 1)) ^ 2 := by
  rw [← iInf_integral_sq_rpow_sub_sum_eq_infDist_sq hq hlam,
    iInf_integral_sq_rpow_sub_sum hq hlam hinj]

/-- **Approximation of a power by finitely many powers.** For `q > -1/2`, `ε > 0` and a finite set
`s` on which the exponents `λₖ` are distinct and greater than `-1/2`, some combination of the
`x ^ λₖ`, `k ∈ s`, is within `ε` of `x ^ q` in the `L²[0, 1]` seminorm if and only if
`(2q + 1)⁻¹ ∏_{k ∈ s} ((q - λₖ) / (q + λₖ + 1)) ^ 2 < ε ^ 2`. -/
theorem exists_eLpNorm_rpow_sub_lt_iff_prod {ι : Type*} {q : ℝ} (hq : -1 / 2 < q) {lam : ι → ℝ}
    {s : Finset ι} (hlam : ∀ k ∈ s, -1 / 2 < lam k) (hinj : InjOn lam s) {ε : ℝ} (hε : 0 < ε) :
    (∃ c : ι → ℝ, eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) 2
        (volume.restrict (Icc 0 1)) < ENNReal.ofReal ε) ↔
      (2 * q + 1)⁻¹ * ∏ k ∈ s, ((q - lam k) / (q + lam k + 1)) ^ 2 < ε ^ 2 := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  -- The `L²` seminorm of the error is the square root of an integral over `[0, 1]`.
  have hnorm (c : ι → ℝ) : eLpNorm (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) 2
        (volume.restrict (Ioo 0 1)) < ENNReal.ofReal ε ↔
      ∫ x in (0 : ℝ)..1, (x ^ q - ∑ k : s, c k * x ^ lam k) ^ 2 < ε ^ 2 := by
    have hF : MemLp (fun x ↦ x ^ q - ∑ k ∈ s, c k * x ^ lam k) 2 (volume.restrict (Ioo 0 1)) :=
      (memLp_two_rpow_restrict_Ioo hq).sub
        (memLp_finsetSum _ fun k hk ↦
          (memLp_two_rpow_restrict_Ioo (hlam k hk)).const_mul (c k))
    have hs (x : ℝ) := s.sum_coe_sort fun k ↦ c k * x ^ lam k
    simp_rw [hs]
    rw [← L2.norm_sq_eq_intervalIntegral_sq_of_ae_eq zero_le_one hF.coeFn_toLp,
      sq_lt_sq₀ (norm_nonneg _) hε.le,
      ← Lp.eNorm_toLp hF, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε]
  have hbdd : BddBelow (range fun c : s → ℝ ↦
      ∫ x in (0 : ℝ)..1, (x ^ q - ∑ k, c k * x ^ lam k) ^ 2) :=
    ⟨0, forall_mem_range.2 fun _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _⟩
  rw [← s.prod_coe_sort, ← iInf_integral_sq_rpow_sub_sum hq (fun k : s ↦ hlam k k.property)
    hinj.injective, ciInf_lt_iff hbdd,
    (Subtype.val_injective.surjective_comp_right (γ := ℝ)).exists]
  exact exists_congr hnorm

/-- **Coefficients of combinations of powers.** For exponents `λⱼ > -1/2`, a coefficient `cₖ` of the
combination `∑ⱼ cⱼ x ^ λⱼ` satisfies
`cₖ² (2λₖ + 1)⁻¹ ∏_{j ≠ k} ((λₖ - λⱼ) / (λₖ + λⱼ + 1)) ^ 2 ≤ ∫₀¹ (∑ⱼ cⱼ x ^ λⱼ) ^ 2`. The exponents
need not be distinct; the left side vanishes if `λₖ` is repeated. -/
theorem sq_mul_prod_le_integral_sq_sum_rpow {ι : Type*} [DecidableEq ι] {lam : ι → ℝ}
    {s : Finset ι} (hlam : ∀ j ∈ s, -1 / 2 < lam j) {k : ι} (hk : k ∈ s) (c : ι → ℝ) :
    c k ^ 2 * ((2 * lam k + 1)⁻¹ *
        ∏ j ∈ s.erase k, ((lam k - lam j) / (lam k + lam j + 1)) ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (∑ j ∈ s, c j * x ^ lam j) ^ 2 := by
  rcases eq_or_ne (c k) 0 with h0 | h0
  · rw [h0, zero_pow two_ne_zero, zero_mul]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hk' := hlam k hk
  -- Apply the distance formula to the set `T` of the other exponents, collecting equal powers.
  set T := (s.erase k).image lam
  have hT : ∀ r ∈ T, -1 / 2 < r :=
    forall_mem_image.2 fun j hj ↦ hlam j (mem_of_mem_erase hj)
  have hprod : ∏ j ∈ s.erase k, ((lam k - lam j) / (lam k + lam j + 1)) ^ 2 ≤
      ∏ r ∈ T, ((lam k - r) / (lam k + r + 1)) ^ 2 := by
    rw [prod_comp (fun r ↦ ((lam k - r) / (lam k + r + 1)) ^ 2) lam]
    refine Finset.prod_le_prod₀ (fun r _ ↦ by positivity) fun r hr ↦ ?_
    have hr' := hT r hr
    obtain ⟨j, hj, hjr⟩ := Finset.mem_image.1 hr
    refine pow_le_of_le_one (sq_nonneg _) ?_
      (card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hj, hjr⟩))
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (by linarith : 0 < lam k + r + 1),
      div_le_one (by linarith), abs_le]
    constructor <;> linarith
  have hbdd : BddBelow (range fun d : T → ℝ ↦
      ∫ x in (0 : ℝ)..1, (x ^ lam k - ∑ r, d r * x ^ (r : ℝ)) ^ 2) :=
    ⟨0, by
      rintro _ ⟨d, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _⟩
  have hle := ciInf_le hbdd fun r ↦ -((∑ j ∈ s.erase k with lam j = r, c j) / c k)
  rw [iInf_integral_sq_rpow_sub_sum hk' (lam := fun r : T ↦ (r : ℝ)) (fun r ↦ hT r r.property)
    Subtype.val_injective, prod_coe_sort T fun r ↦ ((lam k - r) / (lam k + r + 1)) ^ 2] at hle
  have h2 : 0 ≤ (2 * lam k + 1)⁻¹ := inv_nonneg.2 (by linarith)
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hprod h2).trans hle)
    (sq_nonneg _)).trans_eq ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1 with x
  have hsum : ∑ r ∈ T, (∑ j ∈ s.erase k with lam j = r, c j) * x ^ r =
      ∑ j ∈ s.erase k, c j * x ^ lam j := by
    rw [← sum_fiberwise_of_maps_to (fun j hj ↦ mem_image_of_mem lam hj)]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
  rw [← mul_pow, ← add_sum_erase s _ hk, ← hsum,
    sum_coe_sort T fun r ↦ -((∑ j ∈ s.erase k with lam j = r, c j) / c k) * x ^ r]
  simp only [neg_mul, sum_neg_distrib, sub_neg_eq_add, mul_add, mul_sum]
  congr 2
  refine sum_congr rfl fun r _ ↦ ?_
  field_simp

end TauCeti
