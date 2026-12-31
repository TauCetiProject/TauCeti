/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.Jump.Generator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Checks for the generator of a stochastic differential equation with jumps

* **The compensated Poisson process.** For `dX = dÑ` on the line, with jumps `1` of rate `1`, the
  generator is `L f(x) = f(x + 1) - f(x) - f'(x)`
  (`TauCeti.Examples.JumpGenerator.jumpGenerator_compensatedPoisson`).
* **Infinitely many small jumps.** Take the intensity `ν(dz) = z⁻² dz` on `(0, 1]`, which is
  infinite, and the jumps `F(x, z) = z x`, which are unbounded in `x`. The Lipschitz condition
  holds with constant `1` (`TauCeti.Examples.JumpGenerator.isJumpLipschitz_smul`), so `L f` is
  bounded for `f` of class `C²` with compact support
  (`TauCeti.Examples.JumpGenerator.isBounded_range_jumpGenerator_smul`).
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.JumpGenerator

/-- The generator of the compensated Poisson process of rate `1` on the line:
`L f(x) = f(x + 1) - f(x) - f'(x)`. -/
theorem jumpGenerator_compensatedPoisson {g : ℝ → ℝ} (x : EuclideanSpace ℝ (Fin 1))
    (hg : DifferentiableAt ℝ g (x 0)) :
    jumpGenerator (Measure.dirac ()) 0 (0 : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 0) ℝ)
      (fun _ _ ↦ EuclideanSpace.single 0 1) (fun y ↦ g (y 0)) x =
        g (x 0 + 1) - g (x 0) - deriv g (x 0) := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (deriv g (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    hg.hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  simp [jumpGenerator_apply, h.fderiv]

/-- The intensity `z⁻² dz` on `(0, 1]`. -/
def smallJumps : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity fun z ↦ ENNReal.ofReal (z ^ 2)⁻¹

/-- Unfolding `smallJumps`. -/
theorem smallJumps_def :
    smallJumps = (volume.restrict (Ioc 0 1)).withDensity fun z ↦ ENNReal.ofReal (z ^ 2)⁻¹ :=
  (rfl)

/-- The intensity `z⁻² dz` on `(0, 1]` is σ-finite. -/
instance : SigmaFinite smallJumps :=
  SigmaFinite.withDensity_ofReal _

/-- The intensity `z⁻² dz` on `(0, 1]` is infinite. -/
@[simp]
theorem smallJumps_univ : smallJumps univ = ∞ := by
  by_contra h
  rw [smallJumps, withDensity_apply _ .univ, Measure.restrict_univ] at h
  have hi : IntegrableOn (fun z : ℝ ↦ z ^ (-2 : ℝ)) (Ioo 0 1) := by
    refine IntegrableOn.mono_set ⟨by fun_prop, ?_⟩ Ioo_subset_Ioc_self
    refine (setLIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_).trans_lt (lt_top_iff_ne_top.2 h)
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg hz.1.le _), Real.rpow_neg hz.1.le, Real.rpow_two]
  exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 hi) (by norm_num)

/-- The second moment of the intensity `z⁻² dz` on `(0, 1]` is `1`. -/
@[simp]
theorem lintegral_sq_smallJumps : ∫⁻ z, ‖z‖ₑ ^ 2 ∂smallJumps = 1 := by
  rw [smallJumps, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  calc _ = ∫⁻ _ in Ioc (0 : ℝ) 1, 1 := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
        have hz0 : 0 < z := hz.1
        rw [Pi.mul_apply, Real.eNorm_of_nonneg hz0.le, ← ENNReal.ofReal_pow hz0.le,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one]
    _ = 1 := by simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The jumps `F(x, z) = z x` satisfy the Lipschitz condition with constant `1` for the infinite
intensity `z⁻² dz` on `(0, 1]`. -/
theorem isJumpLipschitz_smul :
    IsJumpLipschitz smallJumps univ (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (0 : EuclideanSpace ℝ ι → Matrix ι κ ℝ) (fun x z ↦ z • x) 1 := by
  refine isJumpLipschitz_iff.2 fun x y ↦ le_of_eq ?_
  simp only [← smul_sub, eNorm_smul, mul_pow, Measure.restrict_univ]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_sq_smallJumps, one_mul, one_mul,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp

/-- For the jumps `F(x, z) = z x` with the infinite intensity `z⁻² dz` on `(0, 1]`, the generator
maps functions of class `C²` with compact support to bounded functions. -/
theorem isBounded_range_jumpGenerator_smul [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    Bornology.IsBounded (range (jumpGenerator smallJumps 0 (0 : EuclideanSpace ℝ ι → Matrix ι κ ℝ)
      (fun x z ↦ z • x) f)) :=
  isJumpLipschitz_smul.isBounded_range_jumpGenerator (by simp) (by simp) hf hfc

end TauCeti.Examples.JumpGenerator
