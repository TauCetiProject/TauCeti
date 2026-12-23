/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported
public import TauCeti.Probability.Malliavin.Isonormal
public import TauCeti.Probability.RandomField.TestFunction

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Examples of linear random fields indexed by test functions

* A locally integrable function `h` on `ℝ^d` gives the deterministic field `T_f = ∫ f h`, whose
  finite-dimensional laws are Dirac measures.
* White noise on `ℝ^d`, the composition of an isonormal Gaussian process on `L²(ℝ^d)` with the
  inclusion of the test functions, is a linear random field with `E[T_f T_g] = ∫ f g`.
* The family `T_f = |∫ f|` is not a linear random field: `T_{-f} = T_f`, whereas a linear random
  field has `T_{-f} = -T_f` almost surely.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped CompactlySupported

namespace TauCeti.Examples.RandomField

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Integration of test functions against a locally integrable density. -/
def densityFunctional {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LocallyIntegrable h) :
    C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x * h x
  map_add' f g := by
    have hint (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : Integrable fun x ↦ f x * h x :=
      hh.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport
    simp_rw [CompactlySupportedContinuousMap.add_apply, add_mul]
    exact integral_add (hint f) (hint g)
  map_smul' c f := by
    simp [mul_assoc, integral_const_mul]

/-- The value of `densityFunctional` at a test function `f` is `∫ f h`. -/
@[simp]
theorem densityFunctional_apply {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LocallyIntegrable h)
    (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) : densityFunctional hh f = ∫ x, f x * h x :=
  (rfl)

/-- The deterministic field `T_f = ∫ f h` of a locally integrable function `h`. -/
theorem isLinearRandomField_integral_mul {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LocallyIntegrable h) : IsLinearRandomField
      (fun (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (_ : Ω) ↦ ∫ x, f x * h x) P := by
  simpa only [densityFunctional_apply] using (densityFunctional hh).isLinearRandomField_const P

/-- The finite-dimensional laws of a deterministic field are Dirac measures. -/
theorem map_restrict_integral_mul [IsProbabilityMeasure P] (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Finset C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    P.map (fun _ ↦ I.restrict fun f : C_c(EuclideanSpace ℝ (Fin d), ℝ) ↦ ∫ x, f x * h x) =
      Measure.dirac fun f : I ↦ ∫ x, f.val x * h x := by
  rw [Measure.map_const, measure_univ, one_smul, Finset.restrict_def]

/-- **White noise.** For an isonormal process `W` on `L²(ℝ^d)`, the family `T_f = W(f)` indexed by
test functions is a linear random field. -/
theorem isLinearRandomField_whiteNoise
    {W : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) → Ω → ℝ}
    (hW : IsIsonormal W P) :
    IsLinearRandomField (fun f ↦ W (CompactlySupportedContinuousMap.toLp 2 volume ℝ f)) P :=
  hW.isLinearRandomField.comp_linearMap (CompactlySupportedContinuousMap.toLp 2 volume ℝ)

/-- The covariance of white noise is `E[T_f T_g] = ∫ f g`. -/
theorem integral_whiteNoise_mul {W : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) → Ω → ℝ}
    (hW : IsIsonormal W P) (f g : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∫ ω, W (CompactlySupportedContinuousMap.toLp 2 volume ℝ f) ω *
      W (CompactlySupportedContinuousMap.toLp 2 volume ℝ g) ω ∂P = ∫ x, f x * g x := by
  rw [hW.integral_mul, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (μ := volume) ℝ,
    g.coeFn_toLp (p := 2) (μ := volume) ℝ] with x hf hg
  simp [hf, hg, mul_comm]

/-- The family `T_f = |∫ f|` is not a linear random field. -/
theorem not_isLinearRandomField_abs_integral [NeZero P] :
    ¬ IsLinearRandomField (fun (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (_ : Ω) ↦ |∫ x, f x|) P := by
  intro H
  -- A bump function has positive integral.
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨⟨b, b.continuous⟩, b.hasCompactSupport⟩
  have hf : 0 < ∫ x, f x := by simpa [f] using b.integral_pos
  obtain ⟨_, hω⟩ := (H.apply_neg f).exists
  simp only [CompactlySupportedContinuousMap.neg_apply, integral_neg, abs_neg, Pi.neg_apply,
    abs_of_pos hf] at hω
  linarith

end TauCeti.Examples.RandomField
