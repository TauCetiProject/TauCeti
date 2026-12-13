/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.BestApproximation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Polynomial.Eval.SMul
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FejerSum
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The de la Vallée Poussin mean of Chebyshev projections

For `n ≥ 1`, averaging the projections of degrees `n` through `2n - 1` retains all modes through
`n` while bounding the operator norm independently of `n`. For continuous real functions on
`[-1, 1]` this gives a polynomial of degree at most `2n - 1` with error at most four times the
best error in degree `n`.
Conversely, an error at even one point gives a lower bound for best polynomial approximation.

## Main results

* `TauCeti.norm_sum_chebyshevProj_le`: the Fejér averages are contractive on `[-1, 1]`.
* `TauCeti.valleePoussinMean_eq_sum`: the Chebyshev expansion with linearly tapered weights.
* `TauCeti.valleePoussinMean_eval_of_degree_le`: reproduction of polynomials of degree at most `n`.
* `TauCeti.norm_valleePoussinMean_le`: the uniform bound with constant `3`.
* `TauCeti.abs_sub_valleePoussinMean_le`: near-best approximation with constant `4`.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, §3.4, Exercises 3.4.5–3.4.7,
  pp. 169–170. For positivity we use `Real.fejer_cos_sum_nonneg` at the difference and the
  sum of the two angles.
-/

public section

noncomputable section

open Finset Polynomial Real MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {x M : ℝ} {n : ℕ}

/-! ## Fejér sums -/

/-- The first `n` projections sum to the Chebyshev series with triangular weights `n - j`. -/
theorem sum_chebyshevProj_eq_sum (f : ℝ → E) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, chebyshevProj f k x =
      ∑ j ∈ range n, ((n : ℝ) - j) • ((Chebyshev.T ℝ j).eval x • chebyshevCoeff f j) := by
  simp_rw [chebyshevProj_def, range_eq_Ico, ← sum_Ico_Ico_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (mem_Ico.mp hj).2.le]

-- The kernel for the sum, not the average: its mass on `[0, π]` is `n`.
private def chebyshevFejerKernel (n : ℕ) (t s : ℝ) : ℝ :=
  ∑ j ∈ range n, ((n : ℝ) - j) * cos (j * t) * ((if j = 0 then 1 else 2) / π) * cos (j * s)

private theorem chebyshevFejerKernel_nonneg (n : ℕ) (t s : ℝ) :
    0 ≤ chebyshevFejerKernel n t s := by
  cases n with
  | zero => simp [chebyshevFejerKernel]
  | succ n =>
    have heq : π * chebyshevFejerKernel (n + 1) t s =
        (n : ℝ) + 1 + ((∑ j ∈ Icc 1 n, ((n : ℝ) + 1 - j) * cos (j * (t - s))) +
          ∑ j ∈ Icc 1 n, ((n : ℝ) + 1 - j) * cos (j * (t + s))) := by
      rw [chebyshevFejerKernel, Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc n.zero_le,
        ← Icc_add_one_left_eq_Ioc, mul_add, mul_sum, ← sum_add_distrib]
      refine congrArg₂ (· + ·) (by simp; field_simp) (sum_congr rfl fun j hj ↦ ?_)
      have hj₀ : j ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hj).1
      rw [ite_eq_right hj₀, mul_sub (j : ℝ), mul_add (j : ℝ), ← mul_add,
        ← Real.two_mul_cos_mul_cos]
      push_cast
      field_simp
    apply (mul_nonneg_iff_of_pos_left pi_pos).mp
    rw [heq]
    linarith [fejer_cos_sum_nonneg n (t - s), fejer_cos_sum_nonneg n (t + s)]

private theorem sum_chebyshevProj_cos_eq_integral (hf : IntervalIntegrable
    (fun s ↦ f (cos s)) volume 0 π) (n : ℕ) (t : ℝ) :
    ∑ k ∈ range n, chebyshevProj f k (cos t) =
      ∫ s in (0 : ℝ)..π, chebyshevFejerKernel n t s • f (cos s) := by
  simp only [sum_chebyshevProj_eq_sum, Chebyshev.T_real_cos, Int.cast_natCast, chebyshevCoeff_def,
    chebyshevFejerKernel, sum_smul, mul_smul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_smul]
  · intro j _
    simp only [← mul_smul]
    exact hf.continuousOn_smul (by fun_prop)

private theorem integral_chebyshevFejerKernel (n : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..π, chebyshevFejerKernel n t s = n := by
  have h := sum_chebyshevProj_cos_eq_integral (f := fun y ↦ (1 : ℝ[X]).eval y)
    (by simp [intervalIntegrable_const]) n t
  have hproj (k : ℕ) := chebyshevProj_eval_of_degree_le (p := (1 : ℝ[X])) k (by simp)
  simp only [eval_one] at hproj
  simpa [hproj] using h.symm

/-- The unnormalized Fejér sum of `n` Chebyshev projections is bounded by `n * M` on `[-1, 1]`
when `‖f‖ ≤ M` there. Under this bound, if `f ∘ cos` is not interval integrable on `[0, π]`,
all Chebyshev coefficients vanish. -/
theorem norm_sum_chebyshevProj_le (hM : ∀ y ∈ Set.Icc (-1) 1, ‖f y‖ ≤ M)
    (n : ℕ) (hx : x ∈ Set.Icc (-1) 1) :
    ‖∑ k ∈ range n, chebyshevProj f k x‖ ≤ n * M := by
  by_cases hf : IntervalIntegrable (fun s ↦ f (cos s)) volume 0 π
  case neg =>
    -- Each cosine weight is nonzero almost everywhere, so it cannot restore measurability.
    have hzero (j : ℕ) : chebyshevCoeff f j = 0 := by
      rw [chebyshevCoeff_def, intervalIntegral.integral_undef, smul_zero]
      intro hj
      have hcos : ∀ᵐ s : ℝ, cos (j * s) ≠ 0 := by
        by_cases hj₀ : j = 0
        · simp [hj₀]
        have hjℝ : (j : ℝ) ≠ 0 := by exact_mod_cast hj₀
        exact ((countable_setOf_cos_eq 0).preimage (mul_right_injective₀ hjℝ)).ae_notMem volume
      apply hf
      refine (intervalIntegrable_const (c := M)).mono_fun' ?_
        (.of_forall fun s ↦ hM _ (cos_mem_Icc s))
      exact (aestronglyMeasurable_fun_smul_iff₀ (by fun_prop) (ae_restrict_of_ae hcos)).mp
        hj.aestronglyMeasurable_restrict_uIoc
    simpa [chebyshevProj_def, hzero] using
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ((norm_nonneg _).trans (hM x hx))
  obtain ⟨t, _, rfl⟩ := Real.surjOn_cos hx
  rw [sum_chebyshevProj_cos_eq_integral hf]
  calc
    _ ≤ ∫ s in (0 : ℝ)..π, chebyshevFejerKernel n t s * M := by
      refine intervalIntegral.norm_integral_le_of_norm_le pi_pos.le
        (Filter.Eventually.of_forall fun s _ ↦ ?_) (Continuous.intervalIntegrable ?_ _ _)
      · have hs := chebyshevFejerKernel_nonneg n t s
        rw [norm_smul, Real.norm_of_nonneg hs]
        exact mul_le_mul_of_nonneg_left (hM _ (cos_mem_Icc s)) hs
      · unfold chebyshevFejerKernel
        fun_prop
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_chebyshevFejerKernel]

/-! ## The de la Vallée Poussin mean -/

/-- The de la Vallée Poussin mean `τ_{2n-1}` of the Chebyshev series of `f`, averaging the
projections of degrees `n, …, 2n - 1`. At `n = 0` the mean is zero. As for `chebyshevProj`, it
is identically zero for incomplete `E`. -/
def valleePoussinMean (f : ℝ → E) (n : ℕ) (x : ℝ) : E :=
  (n : ℝ)⁻¹ • ∑ k ∈ Ico n (2 * n), chebyshevProj f k x

/-- The defining formula for the de la Vallée Poussin mean. -/
theorem valleePoussinMean_def (f : ℝ → E) (n : ℕ) (x : ℝ) :
    valleePoussinMean f n x = (n : ℝ)⁻¹ • ∑ k ∈ Ico n (2 * n), chebyshevProj f k x :=
  (rfl)

/-- The mean keeps the Chebyshev coefficients through degree `n` and tapers the remaining
weights linearly to zero at degree `2n`. For `n = 0` the sum is empty. -/
theorem valleePoussinMean_eq_sum (f : ℝ → E) (n : ℕ) (x : ℝ) :
    valleePoussinMean f n x = ∑ j ∈ range (2 * n),
      (if j ≤ n then 1 else (2 * (n : ℝ) - j) / n) •
        ((Chebyshev.T ℝ j).eval x • chebyshevCoeff f j) := by
  have h : n ≤ 2 * n := by omega
  rw [valleePoussinMean_def, sum_Ico_eq_sub _ h]
  simp_rw [sum_chebyshevProj_eq_sum, ← sum_range_add_sum_Ico _ h]
  push_cast
  rw [add_sub_right_comm, ← sum_sub_distrib, smul_add, smul_sum, smul_sum]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    have hjn := mem_range.mp hj
    have hn : 0 < n := by omega
    rw [ite_eq_left hjn.le, ← sub_smul, smul_smul, sub_sub_sub_cancel_right]
    simp [two_mul, hn.ne']
  · refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
    rw [smul_smul]
    rcases hlo.eq_or_lt with rfl | hjn
    · have hn : 0 < n := by omega
      simp [two_mul, hn.ne']
    · rw [ite_eq_right hjn.not_ge, div_eq_inv_mul]

/-- The empty mean is zero. -/
@[simp]
theorem valleePoussinMean_zero (f : ℝ → E) : valleePoussinMean f 0 = 0 := by
  funext x
  simp [valleePoussinMean_def]

/-- The first mean is exactly the projection onto degrees zero and one. -/
@[simp]
theorem valleePoussinMean_one (f : ℝ → E) : valleePoussinMean f 1 = chebyshevProj f 1 := by
  funext x
  simp [valleePoussinMean_def]

/-- Every mean of the zero function is zero. -/
@[simp]
theorem valleePoussinMean_zero_fun (n : ℕ) : valleePoussinMean (0 : ℝ → E) n = 0 := by
  funext x
  simp [valleePoussinMean_def]

/-- The mean depends only on the values of the function on `[-1, 1]`. -/
theorem valleePoussinMean_congr (h : Set.EqOn f g (Set.Icc (-1) 1)) (n : ℕ) :
    valleePoussinMean f n = valleePoussinMean g n := by
  funext x
  simp only [valleePoussinMean_def, chebyshevProj_congr h]

/-- The mean preserves addition for functions integrable in the cosine variable. -/
theorem valleePoussinMean_add (n : ℕ) (hf : IntervalIntegrable (fun s ↦ f (cos s)) volume 0 π)
    (hg : IntervalIntegrable (fun s ↦ g (cos s)) volume 0 π) :
    valleePoussinMean (f + g) n = valleePoussinMean f n + valleePoussinMean g n := by
  funext x
  simp [valleePoussinMean_def, chebyshevProj_add _ hf hg, sum_add_distrib, smul_add]

/-- The mean preserves subtraction for functions integrable in the cosine variable. -/
theorem valleePoussinMean_sub (n : ℕ) (hf : IntervalIntegrable (fun s ↦ f (cos s)) volume 0 π)
    (hg : IntervalIntegrable (fun s ↦ g (cos s)) volume 0 π) :
    valleePoussinMean (f - g) n = valleePoussinMean f n - valleePoussinMean g n := by
  funext x
  simp [valleePoussinMean_def, chebyshevProj_sub _ hf hg, sum_sub_distrib, smul_sub]

/-- The mean commutes with scalar multiplication by a compatible normed division ring. -/
@[simp]
theorem valleePoussinMean_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : ℝ → E) (n : ℕ) :
    valleePoussinMean (c • f) n = c • valleePoussinMean f n := by
  have := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  funext x
  simp [valleePoussinMean_def, smul_sum, smul_comm _ c]

/-- The mean commutes with negation. -/
@[simp]
theorem valleePoussinMean_neg (f : ℝ → E) (n : ℕ) :
    valleePoussinMean (-f) n = -valleePoussinMean f n := by
  funext x
  simp [valleePoussinMean_def, sum_neg_distrib]

/-- Every mean is continuous, even if the input is not. -/
@[fun_prop]
theorem continuous_valleePoussinMean (f : ℝ → E) (n : ℕ) : Continuous (valleePoussinMean f n) := by
  unfold valleePoussinMean
  fun_prop

/-- For real input the mean is a polynomial of degree at most `2n - 1`. -/
theorem exists_polynomial_valleePoussinMean (f : ℝ → ℝ) (n : ℕ) :
    ∃ p : ℝ[X], p.degree ≤ ↑(2 * n - 1) ∧ valleePoussinMean f n = fun x ↦ p.eval x := by
  choose p hp heval using exists_polynomial_chebyshevProj f
  refine ⟨(n : ℝ)⁻¹ • ∑ k ∈ Ico n (2 * n), p k, (degree_smul_le _ _).trans ?_, ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ (hp k).trans ?_)
    exact WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt (mem_Ico.mp hk).2)
  · funext x
    simp [valleePoussinMean_def, heval, eval_finsetSum]

/-- For positive `n`, the mean reproduces every polynomial of degree at most `n` on all of `ℝ`. -/
theorem valleePoussinMean_eval_of_degree_le (hn : 0 < n) {p : ℝ[X]} (hp : p.degree ≤ n) :
    valleePoussinMean (fun y ↦ p.eval y) n = fun y ↦ p.eval y := by
  funext x
  have h (k : ℕ) (hk : k ∈ Ico n (2 * n)) :
      chebyshevProj (fun y ↦ p.eval y) k x = p.eval x := by
    rw [chebyshevProj_eval_of_degree_le k (hp.trans (WithBot.coe_le_coe.mpr (mem_Ico.mp hk).1))]
  have hne : (Ico n (2 * n)).Nonempty := nonempty_Ico.mpr (by omega)
  simpa [valleePoussinMean_def, expect_eq_sum_div_card, div_eq_inv_mul, two_mul] using
    (expect_congr rfl h).trans (expect_const hne (p.eval x))

/-- A bound `M` for `‖f‖` on `[-1, 1]` gives the bound `3M` for every de la Vallée Poussin
mean there. -/
theorem norm_valleePoussinMean_le (hM : ∀ y ∈ Set.Icc (-1) 1, ‖f y‖ ≤ M)
    (n : ℕ) (hx : x ∈ Set.Icc (-1) 1) :
    ‖valleePoussinMean f n x‖ ≤ 3 * M := by
  have hM₀ := (norm_nonneg _).trans (hM x hx)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hM₀]
  -- The block sum is the difference of two unnormalized Fejér sums.
  rw [valleePoussinMean_def, sum_Ico_eq_sub _ (by omega), norm_smul,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (norm_sum_chebyshevProj_le hM (2 * n) hx) (norm_sum_chebyshevProj_le hM n hx)))
      (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

/-- The pointwise error of the de la Vallée Poussin mean of a continuous real function on
`[-1, 1]` is at most four times the best uniform error of degree `n`. -/
theorem abs_sub_valleePoussinMean_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hn : 0 < n) (hx : x ∈ Set.Icc (-1) 1) :
    |f x - valleePoussinMean f n x| ≤
      4 * bestApproxError (-1) 1 n ⟨(Set.Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩ := by
  let F : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨_, hf.domRestrict⟩
  obtain ⟨p, hp, hbest⟩ := exists_norm_sub_eq_bestApproxError (n := n) F
  let g := fun y ↦ p.eval y
  have herr (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) :
      ‖(f - g) y‖ ≤ bestApproxError (-1) 1 n F := by
    rw [← hbest]
    simpa [F, g] using (F - p.toContinuousMapOn _).norm_coe_le_norm ⟨y, hy⟩
  have hf' : IntervalIntegrable (fun s ↦ f (cos s)) volume 0 π :=
    (hf.comp_continuous continuous_cos cos_mem_Icc).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun s ↦ g (cos s)) volume 0 π := by
    unfold g
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hmean := norm_valleePoussinMean_le herr n hx
  have hid : f x - valleePoussinMean f n x = (f - g) x - valleePoussinMean (f - g) n x := by
    rw [valleePoussinMean_sub n hf' hg, valleePoussinMean_eval_of_degree_le hn
      (natDegree_le_iff_degree_le.mp hp), Pi.sub_apply, Pi.sub_apply]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  rw [hid, ← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans ((add_le_add (herr x hx) hmean).trans_eq (by ring))

end TauCeti
