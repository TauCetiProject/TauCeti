/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Geometry.Lie.SchwartzFunction.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Lie.SchwartzFunction.Operations

/-!
# A Schwartz function on `ℝˣ` without compact support

On the multiplicative group `ℝˣ` with the symmetric height `H t = 1 + |t| + |t⁻¹|`, the function
`t ↦ exp (-π (t² + t⁻²))` is a Schwartz function (`TauCeti.UnitsGaussian.gaussian`). It vanishes
nowhere, so it does not have compact support, and its maximum is `exp (-2π)`, attained at `t = ±1`.

The invariant derivatives are multiples of `t d/dt`, which preserves the span of the functions
`t ^ k * exp (-π (t² + t⁻²))` for integers `k`; each of these decreases faster than every power of
`H`, because `t² + t⁻² = (|t| + |t⁻¹|)² - 2`.
-/

public section

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.UnitsGaussian

/-- The symmetric height `t ↦ 1 + |t| + |t⁻¹|` on `ℝˣ`. -/
def height : GroupHeight ℝˣ :=
  .ofMonoidHom (Units.coeHom ℝ) Units.continuous_val

theorem height_apply (t : ℝˣ) : height t = 1 + |(t : ℝ)| + |(t : ℝ)⁻¹| :=
  (GroupHeight.ofMonoidHom_apply (Units.coeHom ℝ) Units.continuous_val t).trans (by simp)

/-- The function `t ^ k * exp (-π (t² + t⁻²))` on the real line. -/
private def F (k : ℤ) (t : ℝ) : ℝ :=
  t ^ k * Real.exp (-Real.pi * (t ^ (2 : ℤ) + t ^ (-2 : ℤ)))

private theorem contDiffAt_F (k : ℤ) {t : ℝ} (ht : t ≠ 0) : ContDiffAt ℝ ∞ (F k) t := by
  have h (m : ℤ) : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ m) t := (analyticAt_id.zpow ht).contDiffAt
  exact (h k).mul (contDiffAt_const.mul ((h 2).add (h (-2)))).exp

/-- `t d/dt` maps `F k` to `k F k - 2π F (k + 2) + 2π F (k - 2)`. -/
private theorem mul_deriv_F (k : ℤ) {t : ℝ} (ht : t ≠ 0) :
    t * deriv (F k) t = k * F k t - 2 * Real.pi * F (k + 2) t + 2 * Real.pi * F (k - 2) t := by
  have h (m : ℤ) := hasDerivAt_zpow m t (.inl ht)
  have hF : HasDerivAt (F k) _ t :=
    (h k).mul (((h 2).add (h (-2))).const_mul (-Real.pi)).exp
  rw [hF.deriv]
  simp only [F, Pi.add_apply, zpow_add₀ ht, zpow_sub₀ ht, zpow_neg]
  push_cast
  field_simp
  ring

/-- The function `t ^ k * exp (-π (t² + t⁻²))` on `ℝˣ`. -/
private def f (k : ℤ) : C^∞⟮𝓘(ℝ, ℝ), ℝˣ; 𝓘(ℝ, ℂ), ℂ⟯ where
  val := fun t ↦ (F k t : ℂ)
  property := fun t ↦ (Complex.ofRealCLM.contDiff.contDiffAt.comp (t : ℝ)
    (contDiffAt_F k t.ne_zero)).contMDiffAt.comp t (Units.contMDiff_val (n := ∞) t)

private theorem f_apply (k : ℤ) (t : ℝˣ) : f k t = (F k t : ℂ) :=
  rfl

/-- The invariant vector field of `X` on `ℝˣ` is `c t d/dt`, with `c` the image of `X` in `ℝ`. -/
private theorem mvfderiv_val_mulInvariantVectorField (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (t : ℝˣ) :
    mvfderiv 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) t (mulInvariantVectorField X t) =
      t * mvfderiv 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) 1 X := by
  have hval : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) :=
    (Units.contMDiff_val (n := ∞)).mdifferentiable (by simp)
  have h := mvfderiv_comp_apply_of_eq (1 : ℝˣ) (hval t)
    (mdifferentiableAt_mul_left (I := 𝓘(ℝ, ℝ)) (a := t) (b := 1)) (mul_one t) X
  have hfun : (Units.val : ℝˣ → ℝ) ∘ (t * ·) =
      ((t : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘ Units.val := funext fun x ↦ by simp
  rw [hfun, ContinuousLinearMap.mvfderiv_comp_apply _ (hval 1)] at h
  exact h.symm

private theorem mulRightInvariantVectorField_eq (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    mulRightInvariantVectorField X = mulInvariantVectorField X := by
  funext t
  rw [Lie.mulInvariantVectorField_eq_mulRightInvariantVectorField_adjoint,
    Lie.adjointContinuousLinearMap_apply_of_isMulCommutative]

private theorem smoothRightDeriv_f (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (k : ℤ) :
    ∃ c : ℂ, smoothRightDeriv X (f k) =
      c • ((k : ℂ) • f k - (2 * Real.pi : ℂ) • f (k + 2) + (2 * Real.pi : ℂ) • f (k - 2)) := by
  refine ⟨(mvfderiv 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) 1 X : ℝ), ContMDiffMap.ext fun t ↦ ?_⟩
  have hval : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) t :=
    (Units.contMDiff_val (n := ∞)).mdifferentiable (by simp) t
  have hF : DifferentiableAt ℝ (F k) t := (contDiffAt_F k t.ne_zero).differentiableAt (by simp)
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (F k ∘ Units.val) t :=
    hF.mdifferentiableAt.comp t hval
  -- The derivative of `Units.val`, whose values lie in the tangent space of `ℝ`, as a real number.
  have hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) t (mulInvariantVectorField X t) =
      (t * mvfderiv 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) 1 X : ℝ) :=
    mvfderiv_val_mulInvariantVectorField X t
  have hd : mvfderiv 𝓘(ℝ, ℝ) (F k) (t : ℝ)
      (t * mvfderiv 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) 1 X : ℝ) =
        mvfderiv 𝓘(ℝ, ℝ) (Units.val : ℝˣ → ℝ) 1 X *
          (k * F k t - 2 * Real.pi * F (k + 2) t + 2 * Real.pi * F (k - 2) t) := by
    have hr (a b c : ℝ) : (a * c) • b = c * (a * b) := by
      rw [smul_eq_mul]
      ring
    rw [mvfderiv_eq_fderiv, ← mul_deriv_F k t.ne_zero]
    exact (fderiv_eq_smul_deriv (𝕜 := ℝ) (f := F k) (x := (t : ℝ)) _).trans (hr _ _ _)
  have hf : ⇑(f k) = Complex.ofRealCLM ∘ (F k ∘ Units.val) := rfl
  rw [coe_smoothRightDeriv, frameDeriv_apply, hf, ContinuousLinearMap.mvfderiv_comp_apply _ h₁,
    mvfderiv_comp_apply t hF.mdifferentiableAt hval, hv, hd]
  simp only [ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    Pi.add_apply, Pi.sub_apply, f_apply, Complex.ofRealCLM_apply]
  push_cast
  rfl

private theorem smoothLeftDeriv_eq (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)
    (φ : C^∞⟮𝓘(ℝ, ℝ), ℝˣ; 𝓘(ℝ, ℂ), ℂ⟯) : smoothLeftDeriv X φ = smoothRightDeriv X φ :=
  ContMDiffMap.ext fun t ↦ by
    rw [coe_smoothLeftDeriv, coe_smoothRightDeriv, frameDeriv_apply, frameDeriv_apply,
      mulRightInvariantVectorField_eq]

/-- The functions `f k` decrease faster than every power of the height. -/
private theorem exists_bound (k : ℤ) (r : ℕ) : ∃ C : ℝ, ∀ t : ℝˣ, height t ^ r * ‖f k t‖ ≤ C := by
  refine ⟨(r + k.natAbs).factorial * Real.exp (2 + 2 * Real.pi), fun t ↦ ?_⟩
  set s : ℝ := |(t : ℝ)| + |(t : ℝ)⁻¹| with hs
  have ht : |(t : ℝ)| * |(t : ℝ)⁻¹| = 1 := by
    rw [← abs_mul, mul_inv_cancel₀ t.ne_zero, abs_one]
  have hsq : (t : ℝ) ^ (2 : ℤ) + (t : ℝ) ^ (-2 : ℤ) = s ^ 2 - 2 := by
    have h2 : (t : ℝ) ^ (-2 : ℤ) = |(t : ℝ)⁻¹| ^ 2 := by
      rw [sq_abs, zpow_neg, inv_pow]
      rfl
    have h1 : (t : ℝ) ^ (2 : ℤ) = |(t : ℝ)| ^ 2 := by
      rw [sq_abs]
      rfl
    rw [h1, h2, hs]
    linear_combination -2 * ht
  have hk : |(t : ℝ) ^ k| ≤ (1 + s) ^ k.natAbs := by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, abs_pow, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg ((t : ℝ)⁻¹)]) n
    · rw [zpow_neg, zpow_natCast, ← inv_pow, abs_pow, Int.natAbs_neg, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (t : ℝ)]) n
  have hH : height t = 1 + s := by rw [height_apply, hs, add_assoc]
  calc height t ^ r * ‖f k t‖
      = (1 + s) ^ r * (|(t : ℝ) ^ k| * Real.exp (-Real.pi * (s ^ 2 - 2))) := by
        rw [hH, f_apply, Complex.norm_real, Real.norm_eq_abs, F, abs_mul, Real.abs_exp, hsq]
    _ ≤ (1 + s) ^ r * ((1 + s) ^ k.natAbs * Real.exp (-Real.pi * (s ^ 2 - 2))) := by gcongr
    _ = (1 + s) ^ (r + k.natAbs) * Real.exp (-Real.pi * (s ^ 2 - 2)) := by ring
    _ ≤ ((r + k.natAbs).factorial * Real.exp (1 + s)) * Real.exp (-Real.pi * (s ^ 2 - 2)) := by
        gcongr
        rw [← div_le_iff₀' (by positivity)]
        exact Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = (r + k.natAbs).factorial * Real.exp (1 + s - Real.pi * (s ^ 2 - 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ (r + k.natAbs).factorial * Real.exp (2 + 2 * Real.pi) := by
        gcongr
        nlinarith [Real.two_le_pi, sq_nonneg (s - 1),
          mul_nonneg (sub_nonneg.2 Real.two_le_pi) (sq_nonneg s)]

private theorem f_mem (k : ℤ) : f k ∈ schwartzSubmodule 𝓘(ℝ, ℝ) height := by
  have hR (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (φ) (hφ : φ ∈ Submodule.span ℂ (range f)) :
      smoothRightDeriv X φ ∈ Submodule.span ℂ (range f) := by
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨k, rfl⟩ := hφ
      obtain ⟨c, hc⟩ := smoothRightDeriv_f X k
      have h (k : ℤ) (z : ℂ) : z • f k ∈ Submodule.span ℂ (range f) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))
      rw [hc]
      exact Submodule.smul_mem _ _ (add_mem (sub_mem (h _ _) (h _ _)) (h _ _))
    | zero => simp
    | add φ ψ _ _ hφ hψ => simpa using add_mem hφ hψ
    | smul c φ _ hφ => simpa using Submodule.smul_mem _ c hφ
  refine subset_schwartzSubmodule (S := Submodule.span ℂ (range f))
    (fun X φ hφ ↦ by rw [smoothLeftDeriv_eq]; exact hR X φ hφ) hR (fun φ hφ r ↦ ?_)
    (Submodule.subset_span (mem_range_self k))
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨k, rfl⟩ := hφ
    exact exists_bound k r
  | zero => exact ⟨0, fun t ↦ by simp⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨A, hA⟩ := hφ
    obtain ⟨B, hB⟩ := hψ
    refine ⟨A + B, fun t ↦ ?_⟩
    have h0 : 0 ≤ height t ^ r := pow_nonneg (height.nonneg t) r
    calc height t ^ r * ‖(φ + ψ) t‖ ≤ height t ^ r * (‖φ t‖ + ‖ψ t‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) h0
      _ ≤ A + B := by
          rw [mul_add]
          exact add_le_add (hA t) (hB t)
  | smul c φ _ hφ =>
    obtain ⟨A, hA⟩ := hφ
    refine ⟨‖c‖ * A, fun t ↦ ?_⟩
    rw [ContMDiffMap.complex_smul_apply, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA t) (norm_nonneg c)

/-- **The Gaussian `t ↦ exp (-π (t² + t⁻²))`** as a Schwartz function on `ℝˣ`. -/
def gaussian : LieSchwartzFunction 𝓘(ℝ, ℝ) height :=
  .ofContMDiffMap (f 0) (f_mem 0)

theorem gaussian_apply (t : ℝˣ) :
    gaussian t = Real.exp (-Real.pi * ((t : ℝ) ^ 2 + ((t : ℝ) ^ 2)⁻¹)) := by
  have h : gaussian t = (F 0 t : ℂ) :=
    (congrFun (LieSchwartzFunction.coe_ofContMDiffMap _ (f_mem 0)) t).trans (f_apply 0 t)
  rw [h, F, zpow_zero, one_mul, zpow_neg]
  rfl

/-- The Gaussian on `ℝˣ` does not have compact support: it vanishes nowhere, and `ℝˣ` is not
compact. -/
theorem not_hasCompactSupport_gaussian : ¬ HasCompactSupport gaussian := fun h ↦ by
  have hu : tsupport gaussian = univ := by
    refine eq_univ_of_forall fun t ↦ subset_tsupport _ ?_
    rw [mem_support, gaussian_apply]
    exact_mod_cast (Real.exp_pos _).ne'
  have hc : IsCompact (univ : Set ℝˣ) := hu ▸ h.isCompact
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn Units.continuous_val.continuousOn
  have h := hC (Units.mk0 (|C| + 1) (by positivity)) (mem_univ _)
  rw [Units.val_mk0, Real.norm_of_nonneg (by positivity)] at h
  linarith [le_abs_self C]

/-- The maximum of the Gaussian on `ℝˣ` is `exp (-2π)`. -/
theorem norm_gaussian_le (t : ℝˣ) : ‖gaussian t‖ ≤ Real.exp (-2 * Real.pi) := by
  rw [gaussian_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have ht : 0 < (t : ℝ) ^ 2 := by
    have := t.ne_zero
    positivity
  have h : 2 ≤ (t : ℝ) ^ 2 + ((t : ℝ) ^ 2)⁻¹ := by
    have := mul_inv_cancel₀ ht.ne'
    nlinarith [sq_nonneg ((t : ℝ) ^ 2 - 1), inv_pos.2 ht]
  nlinarith [Real.pi_pos]

/-- The maximum of the Gaussian on `ℝˣ` is attained at `1` and `-1`. -/
theorem gaussian_one_and_neg_one :
    gaussian 1 = Real.exp (-2 * Real.pi) ∧ gaussian (-1) = Real.exp (-2 * Real.pi) := by
  constructor <;> rw [gaussian_apply] <;> norm_num <;> ring_nf

end TauCeti.UnitsGaussian
