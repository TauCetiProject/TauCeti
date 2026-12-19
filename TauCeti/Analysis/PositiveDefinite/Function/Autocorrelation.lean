/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Positive definiteness of autocorrelations

Convolving a real square-integrable function with its reflection gives a positive-definite
function. This supplies positive-definite test functions with controlled support. Translation
invariance expresses the subtraction kernel as an integral of rank-one matrices, to which
we apply `TauCeti.posSemidef_integral`.
-/

public section

open MeasureTheory Matrix
open scoped ComplexOrder Convolution

/-- The value of the autocorrelation `f ⋆ f(-·)` at a difference `a - b` is the integral of the
product of the translates `f(· + a)` and `f(· + b)`. -/
theorem TauCeti.convolution_comp_neg_sub_eq_integral
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {μ : Measure G} [μ.IsAddRightInvariant] (f : G → ℝ) (a b : G) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fun t ↦ f (-t)) (a - b) =
      ∫ s, f (s + a) * f (s + b) ∂μ := by
  rw [convolution_def, ← integral_add_right_eq_self _ a]
  congr 1 with s
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  congr 2
  abel

/-- The autocorrelation of a real square-integrable function is positive definite for any
translation-invariant measure on an additive commutative group. -/
theorem MeasureTheory.MemLp.isPositiveDefiniteSub_convolution_neg
    {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {μ : Measure G} [μ.IsAddRightInvariant] {f : G → ℝ} (hf : MemLp f 2 μ) :
    TauCeti.IsPositiveDefiniteSub fun x ↦
      ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun t ↦ f (-t))) x : ℂ) := by
  let v (t i : G) : ℂ := f (t + i)
  have h (i : G) : MemLp (fun t ↦ f (t + i)) 2 μ :=
    hf.comp_measurePreserving (measurePreserving_add_right μ i)
  have entry (t i j : G) :
      vecMulVec (v t) (star (v t)) i j = ((f (t + i) * f (t + j) : ℝ) : ℂ) := by
    simp [vecMulVec_apply, v]
  have hi (i j : G) : Integrable (fun t ↦ vecMulVec (v t) (star (v t)) i j) μ := by
    simp_rw [entry]
    exact Complex.ofRealCLM.integrable_comp ((h i).integrable_mul (h j))
  apply TauCeti.IsPositiveDefiniteSub.of_posSemidef
  refine (congrArg PosSemidef ?_).mp
    (TauCeti.posSemidef_integral (ae_of_all μ fun t ↦ posSemidef_vecMulVec_self_star (v t)) hi)
  ext i j
  rw [of_apply, convolution_lsmul, ← integral_complex_ofReal]
  conv_rhs => rw [← integral_add_right_eq_self _ i]
  simp only [entry, smul_eq_mul, neg_sub, add_sub_assoc, sub_sub_cancel]
