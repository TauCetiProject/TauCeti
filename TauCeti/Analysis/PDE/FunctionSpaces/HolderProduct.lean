/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.One
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Product estimate for bounded `C¹,α` functions

The mean value inequality gives `C1HolderSpace.toHolderSpace`. The Fréchet product rule
and `ContinuousLinearMap.compHolder₂` then give the first-order Leibniz bound
`C1HolderSpace.norm_mul_le` and joint continuity `C1HolderSpace.continuous_mul`.
-/

public section

noncomputable section

open scoped NNReal BoundedContinuousFunction

namespace TauCeti.C1HolderSpace

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Point evaluations are bounded by the pinned maximum `C¹,α` norm. -/
theorem norm_apply_le (f : C1HolderSpace α E F) (x : E) : ‖f x‖ ≤ ‖f‖ := by
  rw [← toBoundedContinuousFunction_apply]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
    f.norm_toBoundedContinuousFunction_le

/-- A bounded `C¹,α` function is itself `α`-Hölder. Above exponent one, boundedness
forces the function to be constant. -/
theorem holderWith (f : C1HolderSpace α E F) : HolderWith (2 * ‖f‖₊) α f := by
  by_cases hα : α ≤ 1
  · have hbound (x : E) : ‖f x‖₊ ≤ ‖f‖₊ := by
      exact_mod_cast f.norm_apply_le x
    have hderiv (x : E) : ‖_root_.fderiv ℝ (f : E → F) x‖₊ ≤ ‖f‖₊ := by
      rw [f.fderiv_eq x]
      exact_mod_cast (HolderSpace.norm_apply_le f.fderiv x).trans f.norm_fderiv_le
    have hlip := lipschitzWith_of_nnNorm_fderiv_le f.differentiable hderiv
    exact ((holderWith_zero_of_nnnorm_le hbound).of_le_of_le hlip.holderWith
      zero_le hα).mono (max_le le_rfl (by simp [two_mul]))
  · let D := f.fderiv 0
    have hD (x : E) : f.fderiv x = D :=
      (f.fderiv.holderWith.holderOnWith Set.univ).eq_of_one_lt (lt_of_not_ge hα)
        isOpen_univ isPreconnected_univ (Set.mem_univ x) (Set.mem_univ 0)
    have hsub (x : E) : HasFDerivAt ((f : E → F) - (D : E → F)) (0 : E →L[ℝ] F) x := by
      simpa only [hD, sub_self] using (f.hasFDerivAt x).sub D.hasFDerivAt
    have haff (x : E) : f x - D x = f 0 := by
      simpa only [Pi.sub_apply, ContinuousLinearMap.map_zero, sub_zero] using
        is_const_of_fderiv_eq_zero (fun y ↦ (hsub y).differentiableAt)
          (fun y ↦ (hsub y).fderiv) x 0
    have hzero (x : E) : D x = 0 := by
      by_contra hne
      have hp : 0 < ‖D x‖ := norm_pos_iff.mpr hne
      let c := (2 * ‖f‖ + 1) / ‖D x‖
      have hc : 0 ≤ c := by dsimp [c]; positivity
      have heq : D (c • x) = f (c • x) - f 0 := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact (sub_eq_iff_eq_add.mp (haff (c • x))).symm
      have hlarge : ‖D (c • x)‖ = 2 * ‖f‖ + 1 := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg hc, div_mul_cancel₀ _ hp.ne']
      have hsmall : ‖D (c • x)‖ ≤ ‖f‖ + ‖f‖ := by
        rw [heq]
        exact (norm_sub_le _ _).trans (add_le_add (f.norm_apply_le _) (f.norm_apply_le _))
      linarith
    have hf (x : E) : f x = f 0 := by simpa only [hzero x, sub_zero] using haff x
    intro x y
    rw [hf x, hf y, edist_self]
    exact zero_le

/-- Forget the derivative of a bounded `C¹,α` function to obtain a bounded `α`-Hölder function. -/
def toHolderSpace (f : C1HolderSpace α E F) : HolderSpace α E F :=
  HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
    (Eq.mpr (congrArg (MemHolder α) (funext f.toBoundedContinuousFunction_apply))
      f.holderWith.memHolder)

/-- The forgetful map to `HolderSpace` preserves pointwise values. -/
@[simp]
theorem toHolderSpace_apply (f : C1HolderSpace α E F) (x : E) : f.toHolderSpace x = f x := by
  rw [toHolderSpace, HolderSpace.ofBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_apply]

/-- The supremum-plus-Hölder norm is at most three times the `C¹,α` norm. -/
theorem norm_toHolderSpace_le (f : C1HolderSpace α E F) :
    ‖f.toHolderSpace‖ ≤ 3 * ‖f‖ := by
  have h (x : E) : ‖f.toHolderSpace x‖ ≤ ‖f‖ := by
    rw [toHolderSpace_apply]
    exact f.norm_apply_le x
  have hh : HolderWith (2 * ‖f‖₊) α f.toHolderSpace := by
    intro x y
    simpa only [toHolderSpace_apply] using f.holderWith x y
  calc
    ‖f.toHolderSpace‖ ≤ ‖f‖ + (↑(2 * ‖f‖₊) : ℝ) :=
      HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg _) h hh
    _ = 3 * ‖f‖ := by push_cast; ring

/-- The two terms of the Fréchet product rule, formed using the `HolderSpace` bilinear lift. -/
private def mulFDeriv (f g : C1HolderSpace α E ℝ) :
    HolderSpace α E (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (f.toHolderSpace) g.fderiv +
    (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ (g.toHolderSpace) f.fderiv

/-- Evaluating `mulFDeriv` gives the two terms of the product rule. -/
@[simp]
private theorem mulFDeriv_apply (f g : C1HolderSpace α E ℝ) (x : E) :
    mulFDeriv f g x = f x • g.fderiv x + g x • f.fderiv x := by
  simp only [mulFDeriv, HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.lsmul_apply, toHolderSpace_apply]

/-- Pointwise multiplication of bounded real-valued `C¹,α` functions. -/
def mul (f g : C1HolderSpace α E ℝ) : C1HolderSpace α E ℝ :=
  C1HolderSpace.mk (f.toBoundedContinuousFunction * g.toBoundedContinuousFunction)
    (mulFDeriv f g) (by
      intro x
      have hcoe : ((f.toBoundedContinuousFunction * g.toBoundedContinuousFunction :
          E →ᵇ ℝ) : E → ℝ) = (f : E → ℝ) * (g : E → ℝ) := by
        funext y
        simp only [_root_.mul_apply, toBoundedContinuousFunction_apply, Pi.mul_apply]
      rw [hcoe]
      rw [mulFDeriv_apply]
      exact (f.hasFDerivAt x).mul (g.hasFDerivAt x))

/-- Multiplication on `C1HolderSpace` is pointwise. -/
@[simp]
theorem mul_apply (f g : C1HolderSpace α E ℝ) (x : E) :
    f.mul g x = f x * g x := by
  rw [← toBoundedContinuousFunction_apply, mul, toBoundedContinuousFunction_mk]
  simp only [_root_.mul_apply, toBoundedContinuousFunction_apply]

/-- The recorded derivative of a product satisfies the Fréchet product rule. -/
@[simp]
theorem fderiv_mul_apply (f g : C1HolderSpace α E ℝ) (x : E) :
    (f.mul g).fderiv x = f x • g.fderiv x + g x • f.fderiv x := by
  rw [mul, fderiv_mk, mulFDeriv_apply]

/-- The first-order Leibniz estimate for the pinned maximum `C¹,α` norm. -/
theorem norm_mul_le (f g : C1HolderSpace α E ℝ) :
    ‖f.mul g‖ ≤ 6 * ‖f‖ * ‖g‖ := by
  have hterm (u v : C1HolderSpace α E ℝ) :
      ‖(ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂ u.toHolderSpace v.fderiv‖ ≤
        3 * ‖u‖ * ‖v‖ := by
    refine (ContinuousLinearMap.norm_compHolder₂_apply_le _ _ _).trans ?_
    calc
      _ ≤ 1 * (3 * ‖u‖) * ‖v‖ := by
        gcongr
        · exact ContinuousLinearMap.opNorm_lsmul_le
        · exact u.norm_toHolderSpace_le
        · exact v.norm_fderiv_le
      _ = _ := by rw [one_mul]
  rw [norm_eq_max, mul, toBoundedContinuousFunction_mk, fderiv_mk, max_le_iff]
  refine ⟨(_root_.norm_mul_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩
  · calc
      _ ≤ 1 * ‖f‖ * ‖g‖ := by
        rw [one_mul]
        gcongr <;> exact norm_toBoundedContinuousFunction_le _
      _ ≤ _ := by gcongr; norm_num
  · calc
      _ ≤ 3 * ‖f‖ * ‖g‖ + 3 * ‖g‖ * ‖f‖ := add_le_add (hterm f g) (hterm g f)
      _ = _ := by ring

/-- Pointwise multiplication as a continuous real bilinear map on `C1HolderSpace`. -/
def mulCLM :
    C1HolderSpace α E ℝ →L[ℝ] C1HolderSpace α E ℝ →L[ℝ] C1HolderSpace α E ℝ :=
  (LinearMap.mk₂ ℝ mul
    (fun _ _ _ ↦ ext fun _ ↦ by simp only [mul_apply, add_apply, add_mul])
    (fun _ _ _ ↦ ext fun _ ↦ by simp only [mul_apply, smul_apply, smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ ext fun _ ↦ by simp only [mul_apply, add_apply, mul_add])
    (fun _ _ _ ↦ ext fun _ ↦ by simp only [mul_apply, smul_apply, smul_eq_mul, mul_left_comm])
  ).mkContinuous₂ 6 norm_mul_le

/-- Evaluating the continuous bilinear map gives the product in `C1HolderSpace`. -/
@[simp]
theorem mulCLM_apply (f g : C1HolderSpace α E ℝ) :
    mulCLM f g = f.mul g := by rfl

/-- Pointwise multiplication is jointly continuous in the `C1HolderSpace` norm. -/
theorem continuous_mul :
    Continuous (fun p : C1HolderSpace α E ℝ × C1HolderSpace α E ℝ ↦ p.1.mul p.2) := by
  simpa only [Function.uncurry_def, mulCLM_apply] using
    (mulCLM : C1HolderSpace α E ℝ →L[ℝ] C1HolderSpace α E ℝ →L[ℝ]
      C1HolderSpace α E ℝ).continuous₂

end TauCeti.C1HolderSpace
