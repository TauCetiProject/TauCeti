/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Semiconcavity
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Smooth concave regularization of the minimum

Convolution of absolute value with an even probability bump gives a smooth convex function
that agrees with absolute value outside the transition interval. The induced binary minimum
is smooth, concave, monotone in each argument, and agrees exactly with minimum for separated
inputs. Its two partial derivatives are nonnegative and sum to one, supporting smooth gluing
with a common upper Hessian bound.

Iteration gives a smooth concave minimum for a finite family. Its differential weights sum
to one and vanish at coordinates that lie sufficiently above the minimum.

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff NNReal Topology

namespace Real

/-- Smooth absolute value obtained from an even probability kernel of radius `δ`. -/
noncomputable def regularizedAbs (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  (ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0).normed volume ⋆[lsmul ℝ ℝ, volume] Norm.norm

/-- The regularized absolute value at `x` averages `|x - t|` against the normalized bump. -/
theorem regularizedAbs_apply (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    regularizedAbs δ hδ x = ∫ t : ℝ,
      (ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0).normed volume t * |x - t| := by
  simp only [regularizedAbs, convolution_def, lsmul_apply, smul_eq_mul, Real.norm_eq_abs]

/-- The regularized absolute value is smooth. -/
theorem contDiff_regularizedAbs (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (regularizedAbs δ hδ) := by
  exact (ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0).contDiff_normed_convolution
    continuous_norm.locallyIntegrable

/-- Regularization preserves the unit Lipschitz bound of absolute value. -/
theorem lipschitzWith_regularizedAbs (δ : ℝ) (hδ : 0 < δ) :
    LipschitzWith 1 (regularizedAbs δ hδ) := by
  simpa only [regularizedAbs] using
    (lipschitzWith_one_norm (E := ℝ)).normed_convolution
      (μ := volume) (ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0)

/-- The even mollifier preserves symmetry under negation. -/
@[simp] theorem regularizedAbs_neg (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    regularizedAbs δ hδ (-x) = regularizedAbs δ hδ x := by
  exact convolution_neg_of_neg_eq (lsmul ℝ ℝ)
    (Filter.Eventually.of_forall (ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0).normed_neg)
    (Filter.Eventually.of_forall norm_neg)

/-- Outside the transition interval the regularization agrees exactly with absolute value. -/
theorem regularizedAbs_eq_abs (δ : ℝ) (hδ : 0 < δ) {x : ℝ}
    (hx : δ ≤ |x|) : regularizedAbs δ hδ x = |x| := by
  have hpos (x : ℝ) (hx : δ ≤ x) : regularizedAbs δ hδ x = x := by
    let φ := ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0
    have heq : EqOn (Norm.norm : ℝ → ℝ) id (Metric.ball x φ.rOut) := by
      intro t ht
      have hdist : |t - x| < δ := by simpa [Metric.mem_ball, Real.dist_eq, φ] using ht
      rw [Real.norm_eq_abs]
      exact abs_of_nonneg (by linarith [neg_abs_le (t - x)])
    calc
      regularizedAbs δ hδ x = (φ.normed volume ⋆[lsmul ℝ ℝ, volume] id) x :=
        φ.normed_convolution_eq_of_eqOn heq
      _ = x := by
        simpa only [convolution_def, lsmul_apply, smul_eq_mul, id_eq] using
          φ.integral_normed_mul_sub x
  rcases le_total 0 x with hx0 | hx0
  · simpa only [abs_of_nonneg hx0] using hpos x (by simpa [abs_of_nonneg hx0] using hx)
  · rw [← regularizedAbs_neg δ hδ x, hpos (-x) (by simpa [abs_of_nonpos hx0] using hx),
      abs_of_nonpos hx0]

/-- On the positive side of the transition interval the derivative is one. -/
theorem deriv_regularizedAbs_of_le (δ : ℝ) (hδ : 0 < δ) {x : ℝ} (hx : δ ≤ x) :
    deriv (regularizedAbs δ hδ) x = 1 := by
  have hlin : HasDerivWithinAt (regularizedAbs δ hδ) 1 (Ici x) x :=
    (hasDerivAt_id x).hasDerivWithinAt.congr_of_mem (fun t ht ↦ by
      have h := hx.trans (mem_Ici.mp ht)
      simp only [regularizedAbs_eq_abs δ hδ (h.trans (le_abs_self t)),
        abs_of_nonneg (hδ.le.trans h), id_eq]) (mem_Ici.mpr le_rfl)
  have hd := ((contDiff_regularizedAbs δ hδ).differentiable (by simp) x).hasDerivAt
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
    (hlin.derivWithin (uniqueDiffWithinAt_Ici x))

/-- On the negative side of the transition interval the derivative is minus one. -/
theorem deriv_regularizedAbs_of_le_neg (δ : ℝ) (hδ : 0 < δ) {x : ℝ} (hx : x ≤ -δ) :
    deriv (regularizedAbs δ hδ) x = -1 := by
  have hd := ((contDiff_regularizedAbs δ hδ).differentiable (by simp) (-x)).hasDerivAt
  have hneg := hd.comp x (hasDerivAt_id x).neg
  have hfun : regularizedAbs δ hδ ∘ Neg.neg = regularizedAbs δ hδ :=
    funext (regularizedAbs_neg δ hδ)
  rw [hfun, deriv_regularizedAbs_of_le δ hδ (by linarith), one_mul] at hneg
  exact hneg.deriv

/-- The regularized absolute value lies above absolute value. -/
theorem abs_le_regularizedAbs (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    |x| ≤ regularizedAbs δ hδ x := by
  let φ := ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0
  calc
    |x| = |∫ t : ℝ, φ.normed volume t * (x - t)| :=
      congrArg abs (φ.integral_normed_mul_sub x).symm
    _ ≤
        ∫ t : ℝ, |φ.normed volume t * (x - t)| := abs_integral_le_integral_abs
    _ = regularizedAbs δ hδ x := by
      simp only [abs_mul, abs_of_nonneg (φ.nonneg_normed _)]
      rw [regularizedAbs_apply]

/-- The value error of regularized absolute value is at most the smoothing radius. -/
theorem regularizedAbs_le_abs_add (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    regularizedAbs δ hδ x ≤ |x| + δ := by
  have hd : dist (regularizedAbs δ hδ x) |x| ≤ δ := by
    simpa only [regularizedAbs, Real.norm_eq_abs, NNReal.coe_one, one_mul,
      ContDiffBump.rOut_shrinking, Nat.cast_zero, zero_add, div_one] using
      (lipschitzWith_one_norm (E := ℝ)).dist_normed_convolution_le (μ := volume)
        (ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0) x
  rw [Real.dist_eq] at hd
  linarith [le_abs_self (regularizedAbs δ hδ x - |x|)]

/-- The regularized absolute value is convex. -/
theorem convexOn_regularizedAbs (δ : ℝ) (hδ : 0 < δ) :
    ConvexOn ℝ univ (regularizedAbs δ hδ) := by
  let φ := ContDiffBump.shrinking (c := (0 : ℝ)) hδ 0
  have ha := convexOn_norm (E := ℝ) convex_univ
  have hn : Continuous (-(Norm.norm : ℝ → ℝ)) := continuous_norm.neg
  have hi := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (μ := volume) (lsmul ℝ ℝ) φ.continuous_normed hn.locallyIntegrable
  have hc := ha.neg.uniformConcaveOn_zero.normed_convolution (μ := volume)
    φ convex_univ (fun x _ ↦ hi x) (fun _ _ _ _ ↦ mem_univ _)
  have hneg : -(Norm.norm : ℝ → ℝ) = (-1 : ℝ) • (Norm.norm : ℝ → ℝ) := by simp
  rw [hneg, convolution_smul] at hc
  simpa only [regularizedAbs, φ, neg_smul, one_smul, neg_neg] using
    (uniformConcaveOn_zero.mp hc).neg

/-- The derivative of the smooth regularization has magnitude at most one. -/
theorem abs_deriv_regularizedAbs_le_one (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    |deriv (regularizedAbs δ hδ) x| ≤ 1 := by
  simpa only [Real.norm_eq_abs, NNReal.coe_one] using
    norm_deriv_le_of_lipschitz (x₀ := x) (lipschitzWith_regularizedAbs δ hδ)

/-- The derivative of the regularized absolute value gives a nonnegative left weight. -/
theorem one_sub_deriv_regularizedAbs_div_two_nonneg (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ (1 - deriv (regularizedAbs δ hδ) x) / 2 :=
  div_nonneg (sub_nonneg.mpr (abs_le.mp (abs_deriv_regularizedAbs_le_one δ hδ x)).2) zero_le_two

/-- The derivative of the regularized absolute value gives a nonnegative right weight. -/
theorem one_add_deriv_regularizedAbs_div_two_nonneg (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ (1 + deriv (regularizedAbs δ hδ) x) / 2 :=
  div_nonneg (by
    linarith only [(abs_le.mp (abs_deriv_regularizedAbs_le_one δ hδ x)).1]) zero_le_two

/-- The second derivative of `regularizedAbs` is nonnegative. -/
theorem deriv2_regularizedAbs_nonneg (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ deriv (deriv (regularizedAbs δ hδ)) x := by
  have hm := (convexOn_regularizedAbs δ hδ).monotoneOn_deriv
    (fun x _ ↦ (contDiff_regularizedAbs δ hδ).differentiable (by simp) x)
  have hmono : Monotone (deriv (regularizedAbs δ hδ)) :=
    fun x y hxy ↦ hm (mem_univ x) (mem_univ y) hxy
  exact hmono.deriv_nonneg

/-- Smooth minimum with transition width `δ`, lying below the actual minimum. -/
noncomputable def regularizedMin (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) : ℝ :=
  (x + y - regularizedAbs δ hδ (x - y)) / 2

/-- The regularized minimum is expressed by the regularized absolute value of the difference. -/
theorem regularizedMin_def (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    regularizedMin δ hδ x y = (x + y - regularizedAbs δ hδ (x - y)) / 2 := by
  rw [regularizedMin]

/-- The binary regularized minimum is jointly smooth in its two inputs. -/
theorem contDiff_regularizedMin (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ regularizedMin δ hδ p.1 p.2) :=
  ((contDiff_fst.add contDiff_snd).sub
    ((contDiff_regularizedAbs δ hδ).comp (contDiff_fst.sub contDiff_snd))).div_const 2

/-- Interchanging the inputs leaves the regularized minimum unchanged. -/
theorem regularizedMin_comm (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    regularizedMin δ hδ x y = regularizedMin δ hδ y x := by
  unfold regularizedMin
  rw [← neg_sub x y, regularizedAbs_neg]
  ring

/-- A common additive constant passes through the regularized minimum. -/
theorem regularizedMin_add_add_right (δ : ℝ) (hδ : 0 < δ) (x y t : ℝ) :
    regularizedMin δ hδ (x + t) (y + t) = regularizedMin δ hδ x y + t := by
  unfold regularizedMin
  rw [add_sub_add_right_eq_sub]
  ring

/-- The regularized minimum lies below the actual binary minimum. -/
theorem regularizedMin_le_min (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    regularizedMin δ hδ x y ≤ min x y := by
  rw [inf_eq_half_smul_add_sub_abs_sub' ℝ x y, abs_sub_comm y x]
  simp only [smul_eq_mul]
  unfold regularizedMin
  linarith [abs_le_regularizedAbs δ hδ (x - y)]

/-- Its lower error from the binary minimum is at most half the transition width. -/
theorem min_sub_le_regularizedMin (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    min x y - δ / 2 ≤ regularizedMin δ hδ x y := by
  rw [inf_eq_half_smul_add_sub_abs_sub' ℝ x y, abs_sub_comm y x]
  simp only [smul_eq_mul]
  unfold regularizedMin
  linarith [regularizedAbs_le_abs_add δ hδ (x - y)]

/-- Separated inputs select the smaller input exactly. -/
theorem regularizedMin_eq_min (δ : ℝ) (hδ : 0 < δ) {x y : ℝ}
    (hxy : δ ≤ |x - y|) : regularizedMin δ hδ x y = min x y := by
  rw [regularizedMin, regularizedAbs_eq_abs δ hδ hxy,
    inf_eq_half_smul_add_sub_abs_sub' ℝ x y, abs_sub_comm y x]
  simp only [smul_eq_mul]
  ring

/-- The partial derivative in the first input of the regularized minimum. -/
theorem hasDerivAt_regularizedMin_left (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    HasDerivAt (fun t ↦ regularizedMin δ hδ t y)
      ((1 - deriv (regularizedAbs δ hδ) (x - y)) / 2) x := by
  have ha := ((contDiff_regularizedAbs δ hδ).differentiable (by simp) (x - y)).hasDerivAt
  have h := (((hasDerivAt_id x).add_const y).sub
    (ha.comp x ((hasDerivAt_id x).sub_const y))).div_const 2
  simpa only [regularizedMin_def, Function.comp_def, Pi.sub_apply, id_eq] using
    h.congr_deriv (by ring :
      (1 - deriv (regularizedAbs δ hδ) (x - y) * 1) / 2 =
        (1 - deriv (regularizedAbs δ hδ) (x - y)) / 2)

/-- The partial derivative in the second input of the regularized minimum. -/
theorem hasDerivAt_regularizedMin_right (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    HasDerivAt (regularizedMin δ hδ x)
      ((1 + deriv (regularizedAbs δ hδ) (x - y)) / 2) y := by
  have ha := ((contDiff_regularizedAbs δ hδ).differentiable (by simp) (x - y)).hasDerivAt
  have h := (((hasDerivAt_id y).const_add x).sub
    (ha.comp y ((hasDerivAt_id y).const_sub x))).div_const 2
  -- The derivative goal uses a partial application, so rewrite the function before
  -- simplifying the pointwise expression from the chain rule.
  have hfun : regularizedMin δ hδ x = fun t ↦ (x + t - regularizedAbs δ hδ (x - t)) / 2 :=
    funext (regularizedMin_def δ hδ x)
  rw [hfun]
  simpa only [Function.comp_def, Pi.sub_apply, id_eq] using
    h.congr_deriv (by ring :
      (1 - deriv (regularizedAbs δ hδ) (x - y) * -1) / 2 =
        (1 + deriv (regularizedAbs δ hδ) (x - y)) / 2)

/-- The partial derivative in the first input is nonnegative. -/
theorem deriv_regularizedMin_left_nonneg (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    0 ≤ deriv (fun t ↦ regularizedMin δ hδ t y) x := by
  rw [(hasDerivAt_regularizedMin_left δ hδ x y).deriv]
  exact one_sub_deriv_regularizedAbs_div_two_nonneg δ hδ (x - y)

/-- The partial derivative in the second input is nonnegative. -/
theorem deriv_regularizedMin_right_nonneg (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    0 ≤ deriv (regularizedMin δ hδ x) y := by
  rw [(hasDerivAt_regularizedMin_right δ hδ x y).deriv]
  exact one_add_deriv_regularizedAbs_div_two_nonneg δ hδ (x - y)

/-- The partial derivative in the first input vanishes above the transition interval. -/
theorem deriv_regularizedMin_left_eq_zero_of_le (δ : ℝ) (hδ : 0 < δ) {x y : ℝ}
    (hxy : y + δ ≤ x) : deriv (fun t ↦ regularizedMin δ hδ t y) x = 0 := by
  rw [(hasDerivAt_regularizedMin_left δ hδ x y).deriv,
    deriv_regularizedAbs_of_le δ hδ (by linarith), sub_self, zero_div]

/-- The partial derivative in the second input vanishes above the transition interval. -/
theorem deriv_regularizedMin_right_eq_zero_of_le (δ : ℝ) (hδ : 0 < δ) {x y : ℝ}
    (hxy : x + δ ≤ y) : deriv (regularizedMin δ hδ x) y = 0 := by
  rw [(hasDerivAt_regularizedMin_right δ hδ x y).deriv,
    deriv_regularizedAbs_of_le_neg δ hδ (by linarith), add_neg_cancel, zero_div]

/-- The partial derivatives of the regularized minimum sum to one. -/
theorem deriv_regularizedMin_left_add_deriv_regularizedMin_right (δ : ℝ) (hδ : 0 < δ) (x y : ℝ) :
    deriv (fun t ↦ regularizedMin δ hδ t y) x +
      deriv (regularizedMin δ hδ x) y = 1 := by
  rw [(hasDerivAt_regularizedMin_left δ hδ x y).deriv,
    (hasDerivAt_regularizedMin_right δ hδ x y).deriv]
  ring

/-- The regularized minimum is monotone in its first input. -/
theorem monotone_regularizedMin_left (δ : ℝ) (hδ : 0 < δ) (y : ℝ) :
    Monotone (fun x ↦ regularizedMin δ hδ x y) :=
  monotone_of_deriv_nonneg
    (fun x ↦ (hasDerivAt_regularizedMin_left δ hδ x y).differentiableAt)
    (fun x ↦ deriv_regularizedMin_left_nonneg δ hδ x y)

/-- The regularized minimum is monotone in its second input. -/
theorem monotone_regularizedMin_right (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    Monotone (regularizedMin δ hδ x) :=
  monotone_of_deriv_nonneg
    (fun y ↦ (hasDerivAt_regularizedMin_right δ hδ x y).differentiableAt)
    (fun y ↦ deriv_regularizedMin_right_nonneg δ hδ x y)

/-- The binary regularized minimum is jointly concave. -/
theorem concaveOn_regularizedMin (δ : ℝ) (hδ : 0 < δ) :
    ConcaveOn ℝ univ (fun p : ℝ × ℝ ↦ regularizedMin δ hδ p.1 p.2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := (convexOn_regularizedAbs δ hδ).2
    (mem_univ (x.1 - x.2)) (mem_univ (y.1 - y.2)) ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, regularizedMin] at h ⊢
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  nlinarith


/-- A smooth, concave, monotone lower approximation to the minimum of `n + 1` reals,
within `n * δ / 2` of the minimum. Each step applies `regularizedMin` to the first input
and the regularized minimum of the remaining inputs. -/
noncomputable def finiteRegularizedMin (δ : ℝ) (hδ : 0 < δ) :
    (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => regularizedMin δ hδ (f 0) (finiteRegularizedMin δ hδ n (Fin.tail f))

/-- With a single input, the regularized minimum is its value. -/
@[simp] theorem finiteRegularizedMin_zero (δ : ℝ) (hδ : 0 < δ) (f : Fin 1 → ℝ) :
    finiteRegularizedMin δ hδ 0 f = f 0 :=
  (rfl)

/-- The successor step regularizes the first input and the minimum of the remaining inputs. -/
theorem finiteRegularizedMin_succ (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (f : Fin (n + 2) → ℝ) :
    finiteRegularizedMin δ hδ (n + 1) f =
      regularizedMin δ hδ (f 0) (finiteRegularizedMin δ hδ n (Fin.tail f)) :=
  (rfl)

/-- The finite regularized minimum is jointly smooth in all inputs. -/
theorem contDiff_finiteRegularizedMin (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ContDiff ℝ ∞ (finiteRegularizedMin δ hδ n) := by
  induction n with
  | zero => exact contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0
  | succ n ih =>
    have hhead : ContDiff ℝ ∞ (fun f : Fin (n + 2) → ℝ ↦ f 0) :=
      contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) 0
    have htail : ContDiff ℝ ∞ (fun f : Fin (n + 2) → ℝ ↦ Fin.tail f) :=
      contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) i.succ
    exact (contDiff_regularizedMin δ hδ).comp (hhead.prodMk (ih.comp htail))

/-- The smooth minimum lies below each input coordinate. -/
theorem finiteRegularizedMin_le (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : finiteRegularizedMin δ hδ n f ≤ f i := by
  induction n with
  | zero => simp only [finiteRegularizedMin_zero, Fin.fin_one_eq_zero i, le_refl]
  | succ n ih =>
    rw [finiteRegularizedMin_succ]
    have h := regularizedMin_le_min δ hδ (f 0) (finiteRegularizedMin δ hδ n (Fin.tail f))
    refine Fin.cases (h.trans (min_le_left _ _)) (fun i ↦ ?_) i
    exact h.trans ((min_le_right _ _).trans (ih (Fin.tail f) i))

/-- The smooth minimum lies below the actual finite minimum. -/
theorem finiteRegularizedMin_le_iInf (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) : finiteRegularizedMin δ hδ n f ≤ ⨅ i, f i :=
  le_ciInf (finiteRegularizedMin_le δ hδ n f)

/-- Each extra input incurs at most half the transition width in lower error. -/
theorem sub_le_finiteRegularizedMin (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) {c : ℝ} (hc : ∀ i, c ≤ f i) :
    c - n * δ / 2 ≤ finiteRegularizedMin δ hδ n f := by
  induction n with
  | zero =>
    simpa only [finiteRegularizedMin_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero] using hc 0
  | succ n ih =>
    have htail := ih (Fin.tail f) (fun i ↦ hc i.succ)
    have hhead : c - n * δ / 2 ≤ f 0 := by
      have hn : 0 ≤ (n : ℝ) * δ / 2 := by positivity
      linarith [hc 0]
    have hm := le_min hhead htail
    have hs := min_sub_le_regularizedMin δ hδ (f 0)
      (finiteRegularizedMin δ hδ n (Fin.tail f))
    simp only [finiteRegularizedMin_succ, Nat.cast_succ]
    linarith

/-- The total lower error from the finite minimum is at most `n * δ / 2`. -/
theorem iInf_sub_le_finiteRegularizedMin (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) :
    (⨅ i, f i) - n * δ / 2 ≤ finiteRegularizedMin δ hδ n f :=
  sub_le_finiteRegularizedMin δ hδ n f (ciInf_le (Finite.bddBelow_range f))

/-- Increasing every input cannot decrease the smooth minimum. -/
theorem monotone_finiteRegularizedMin (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    Monotone (finiteRegularizedMin δ hδ n) := by
  induction n with
  | zero => exact fun _ _ h ↦ h 0
  | succ n ih =>
    intro f g h
    exact ((monotone_regularizedMin_left δ hδ _) (h 0)).trans
      ((monotone_regularizedMin_right δ hδ _) (ih (fun i ↦ h i.succ)))

/-- Adding a common constant translates the smooth minimum by that constant. -/
theorem finiteRegularizedMin_add_const (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) (t : ℝ) :
    finiteRegularizedMin δ hδ n (fun i ↦ f i + t) = finiteRegularizedMin δ hδ n f + t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finiteRegularizedMin_succ, Fin.tail_def, ih, regularizedMin_add_add_right]

/-- The finite smooth minimum is concave in its full vector of inputs. -/
theorem concaveOn_finiteRegularizedMin (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ConcaveOn ℝ univ (finiteRegularizedMin δ hδ n) := by
  induction n with
  | zero => exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩
  | succ n ih =>
    refine ⟨convex_univ, ?_⟩
    intro f _ g _ a b ha hb hab
    have htail := ih.2 (mem_univ (Fin.tail f)) (mem_univ (Fin.tail g)) ha hb hab
    have hbin := (concaveOn_regularizedMin δ hδ).2
      (mem_univ (f 0, finiteRegularizedMin δ hδ n (Fin.tail f)))
      (mem_univ (g 0, finiteRegularizedMin δ hδ n (Fin.tail g))) ha hb hab
    apply hbin.trans
    exact (monotone_regularizedMin_right δ hδ _) htail


/-- Explicit weights obtained by differentiating the fixed binary recursion. -/
noncomputable def finiteRegularizedMinWeight (δ : ℝ) (hδ : 0 < δ) :
    (n : ℕ) → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  | 0, _ => fun _ ↦ 1
  | n + 1, f =>
    let d := deriv (regularizedAbs δ hδ) (f 0 - finiteRegularizedMin δ hδ n (Fin.tail f))
    Fin.cases ((1 - d) / 2)
      (fun i ↦ ((1 + d) / 2) * finiteRegularizedMinWeight δ hδ n (Fin.tail f) i)

/-- The only input has weight one. -/
@[simp] theorem finiteRegularizedMinWeight_zero (δ : ℝ) (hδ : 0 < δ) (f : Fin 1 → ℝ)
    (i : Fin 1) : finiteRegularizedMinWeight δ hδ 0 f i = 1 :=
  (rfl)

/-- The first input has the left binary derivative weight. -/
theorem finiteRegularizedMinWeight_succ_zero (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 2) → ℝ) :
    finiteRegularizedMinWeight δ hδ (n + 1) f 0 =
      (1 - deriv (regularizedAbs δ hδ) (f 0 - finiteRegularizedMin δ hδ n (Fin.tail f))) / 2 :=
  (rfl)

/-- Each tail weight is multiplied by the right binary derivative weight. -/
theorem finiteRegularizedMinWeight_succ_succ (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    finiteRegularizedMinWeight δ hδ (n + 1) f i.succ =
      (1 + deriv (regularizedAbs δ hδ) (f 0 - finiteRegularizedMin δ hδ n (Fin.tail f))) / 2 *
        finiteRegularizedMinWeight δ hδ n (Fin.tail f) i :=
  (rfl)

/-- Every coefficient of the differential is nonnegative. -/
theorem finiteRegularizedMinWeight_nonneg (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : 0 ≤ finiteRegularizedMinWeight δ hδ n f i := by
  induction n with
  | zero => rw [finiteRegularizedMinWeight_zero]; exact zero_le_one
  | succ n ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [finiteRegularizedMinWeight_succ_zero]
      exact one_sub_deriv_regularizedAbs_div_two_nonneg δ hδ _
    · rw [finiteRegularizedMinWeight_succ_succ]
      exact mul_nonneg (one_add_deriv_regularizedAbs_div_two_nonneg δ hδ _) (ih (Fin.tail f) i)

/-- The differential weights form a partition of unity. -/
@[simp]
theorem sum_finiteRegularizedMinWeight (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) : ∑ i, finiteRegularizedMinWeight δ hδ n f i = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [finiteRegularizedMinWeight_succ_zero, finiteRegularizedMinWeight_succ_succ]
    rw [← Finset.mul_sum, ih, mul_one]
    ring

/-- Along differentiable inputs, the derivative is their weighted derivative sum. -/
theorem hasDerivAt_finiteRegularizedMin (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (u : Fin (n + 1) → ℝ → ℝ) (v : Fin (n + 1) → ℝ) (x : ℝ)
    (hu : ∀ i, HasDerivAt (u i) (v i) x) :
    HasDerivAt (fun t ↦ finiteRegularizedMin δ hδ n (fun i ↦ u i t))
      (∑ i, finiteRegularizedMinWeight δ hδ n (fun i ↦ u i x) i * v i) x := by
  induction n with
  | zero => simpa using hu 0
  | succ n ih =>
    have ht := ih (fun i ↦ u i.succ) (fun i ↦ v i.succ) (fun i ↦ hu i.succ)
    let d := deriv (regularizedAbs δ hδ)
      (u 0 x - finiteRegularizedMin δ hδ n (fun i ↦ u i.succ x))
    have ha : HasDerivAt (regularizedAbs δ hδ) d
        (u 0 x - finiteRegularizedMin δ hδ n (fun i ↦ u i.succ x)) :=
      ((contDiff_regularizedAbs δ hδ).differentiable (by simp) _).hasDerivAt
    have heq : (∑ i, finiteRegularizedMinWeight δ hδ (n + 1) (fun i ↦ u i x) i * v i) =
        (v 0 + (∑ i, finiteRegularizedMinWeight δ hδ n (fun i ↦ u i.succ x) i * v i.succ) -
          d * (v 0 - (∑ i, finiteRegularizedMinWeight δ hδ n
            (fun i ↦ u i.succ x) i * v i.succ))) / 2 := by
      rw [Fin.sum_univ_succ]
      simp only [finiteRegularizedMinWeight_succ_zero, finiteRegularizedMinWeight_succ_succ,
        Fin.tail_def]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      dsimp only [d]
      ring
    have h := (((hu 0).add ht).sub (ha.comp x ((hu 0).sub ht))).div_const 2
    simpa only [finiteRegularizedMin_succ, regularizedMin_def, Fin.tail_def,
      Function.comp_def, Pi.add_apply, Pi.sub_apply] using h.congr_deriv heq.symm

/-- The actual Frechet derivative is the convex weighted sum of coordinates. -/
theorem fderiv_finiteRegularizedMin_apply (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f v : Fin (n + 1) → ℝ) :
    fderiv ℝ (finiteRegularizedMin δ hδ n) f v =
      ∑ i, finiteRegularizedMinWeight δ hδ n f i * v i := by
  have h := hasDerivAt_finiteRegularizedMin δ hδ n
    (fun i t ↦ f i + t * v i) v 0 (fun i ↦ by
      have hi := ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (f i)
      exact hi.congr_deriv (one_mul (v i)))
  have hd := (contDiff_finiteRegularizedMin δ hδ n).differentiable (by simp) f
  refine hd.fderiv_apply_eq_of_hasDerivAt_add_smul (c := 0)
    (g := fun t ↦ finiteRegularizedMin δ hδ n (fun i ↦ f i + t * v i)) ?_ ?_
  · simpa only [zero_mul, add_zero] using h
  · exact Eventually.of_forall fun t ↦ by
      simp only [zero_add, Pi.add_def, Pi.smul_def, smul_eq_mul]

/-- Each recursively defined weight is the derivative in that coordinate direction. -/
theorem finiteRegularizedMinWeight_eq_fderiv (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    finiteRegularizedMinWeight δ hδ n f i =
      fderiv ℝ (finiteRegularizedMin δ hδ n) f (Pi.single i 1) := by
  rw [fderiv_finiteRegularizedMin_apply]
  simp [Pi.single_apply]

/-- The actual second differential has a nonpositive quadratic form. -/
theorem fderiv_fderiv_finiteRegularizedMin_self_nonpos (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (f v : Fin (n + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ (finiteRegularizedMin δ hδ n)) f v v ≤ 0 := by
  have hconc := strongConcaveOn_zero.2 (concaveOn_finiteRegularizedMin δ hδ n)
  have hd := contDiff_finiteRegularizedMin δ hδ n
  simpa only [neg_zero, zero_mul] using hconc.fderiv_fderiv_self_le Filter.univ_mem
    (Eventually.of_forall fun x ↦ hd.differentiable (by simp) x)
    ((hd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) f) v

/-- An input more than `2 * n * δ` above the smooth minimum has zero weight. -/
theorem finiteRegularizedMinWeight_eq_zero_of_value_gap
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (f : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (hi : finiteRegularizedMin δ hδ n f + 2 * n * δ < f i) :
    finiteRegularizedMinWeight δ hδ n f i = 0 := by
  induction n with
  | zero =>
    simp only [finiteRegularizedMin_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Fin.fin_one_eq_zero i, lt_self_iff_false] at hi
  | succ n ih =>
    let t := finiteRegularizedMin δ hδ n (Fin.tail f)
    have hlow := min_sub_le_regularizedMin δ hδ (f 0) t
    refine Fin.cases (fun hi ↦ ?_) (fun i hi ↦ ?_) i hi
    · rw [finiteRegularizedMinWeight_succ_zero,
        ← (hasDerivAt_regularizedMin_left δ hδ (f 0) t).deriv]
      apply deriv_regularizedMin_left_eq_zero_of_le
      have hn : 0 ≤ (n : ℝ) * δ := by positivity
      simp only [finiteRegularizedMin_succ, Nat.cast_succ] at hi
      by_contra! hsep
      have hm : f 0 - δ ≤ min (f 0) t := le_min (by linarith) (by linarith)
      linarith only [hi, hlow, hm, hn, hδ]
    · rw [finiteRegularizedMinWeight_succ_succ]
      by_cases hsep : f 0 + δ ≤ t
      · rw [← (hasDerivAt_regularizedMin_right δ hδ (f 0) t).deriv,
          deriv_regularizedMin_right_eq_zero_of_le δ hδ hsep, zero_mul]
      · rw [ih (Fin.tail f) i (by
          have hm : t - δ ≤ min (f 0) t := le_min (by linarith) (by linarith)
          push_cast at hi
          simp only [finiteRegularizedMin_succ] at hi
          dsimp only [Fin.tail] at *
          linarith only [hi, hlow, hm, hδ]), mul_zero]

/-- An input sufficiently above the actual finite minimum has zero weight. -/
theorem finiteRegularizedMinWeight_eq_zero_of_iInf_gap
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (f : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (hi : (⨅ j, f j) + 2 * n * δ < f i) :
    finiteRegularizedMinWeight δ hδ n f i = 0 := by
  apply finiteRegularizedMinWeight_eq_zero_of_value_gap
  have h := finiteRegularizedMin_le_iInf δ hδ n f
  linarith

/-- Varying one coordinate differentiates to its actual smooth-minimum weight. -/
theorem hasDerivAt_finiteRegularizedMin_update
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (f : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ finiteRegularizedMin δ hδ n (Function.update f i s))
      (finiteRegularizedMinWeight δ hδ n (Function.update f i t) i) t := by
  rw [finiteRegularizedMinWeight_eq_fderiv]
  exact ((contDiff_finiteRegularizedMin δ hδ n).differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivAt t (hasDerivAt_update f i t)

/-- Replacing a coordinate leaves the finite regularized minimum unchanged if another input
lies more than `2 * n * δ` below both its old and new values. -/
theorem finiteRegularizedMin_update_eq
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (f : Fin (n + 1) → ℝ) (i j : Fin (n + 1))
    (hji : j ≠ i) (t : ℝ)
    (hi : f j + 2 * n * δ < f i) (ht : f j + 2 * n * δ < t) :
    finiteRegularizedMin δ hδ n (Function.update f i t) = finiteRegularizedMin δ hδ n f := by
  have hconst := (isOpen_Ioi : IsOpen (Ioi (f j + 2 * n * δ))).is_const_of_deriv_eq_zero
    isPreconnected_Ioi
    (fun s _ ↦
      (hasDerivAt_finiteRegularizedMin_update δ hδ n f i s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_) ht hi
  · simpa only [Function.update_eq_self] using hconst
  · rw [(hasDerivAt_finiteRegularizedMin_update δ hδ n f i s).deriv]
    apply finiteRegularizedMinWeight_eq_zero_of_value_gap
    have hle := finiteRegularizedMin_le δ hδ n (Function.update f i s) j
    simp only [Function.update_of_ne hji] at hle
    simp only [Function.update_self]
    simp only [mem_Ioi] at hs
    linarith

/-- Near a strictly inactive input, freezing that coordinate gives the same function. -/
theorem finiteRegularizedMin_update_eventuallyEq
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (f : Fin (n + 1) → ℝ) (i : Fin (n + 1))
    (hi : (⨅ j, f j) + 2 * n * δ < f i) :
    (fun g ↦ finiteRegularizedMin δ hδ n (Function.update g i (f i))) =ᶠ[𝓝 f]
      finiteRegularizedMin δ hδ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := f)
  have hgap : f j + 2 * n * δ < f i := by simpa only [hj] using hi
  have hji : j ≠ i := by
    intro h
    subst j
    have hn : 0 ≤ 2 * (n : ℝ) * δ := by positivity
    linarith
  have hc : Continuous (fun g : Fin (n + 1) → ℝ ↦ g j + 2 * n * δ) := by fun_prop
  have hci : Continuous (fun g : Fin (n + 1) → ℝ ↦ g i) := continuous_apply i
  have hfirst : ∀ᶠ g : Fin (n + 1) → ℝ in 𝓝 f, g j + 2 * n * δ < g i :=
    hc.continuousAt.eventually_lt hci.continuousAt hgap
  have hsecond : ∀ᶠ g : Fin (n + 1) → ℝ in 𝓝 f, g j + 2 * n * δ < f i :=
    hc.continuousAt.eventually_lt continuousAt_const hgap
  filter_upwards [hfirst, hsecond] with g hgi hgt
  exact finiteRegularizedMin_update_eq δ hδ n g i j hji (f i) hgi hgt


end Real
