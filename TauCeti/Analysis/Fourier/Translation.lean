/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Extracting a Fourier mode by averaging translates

For `1 ≤ p < ∞`, the Fourier coefficients of the translation orbit of an `Lᵖ` function
on the circle are its individual Fourier modes. A closed translation-invariant subspace
contains every character that occurs with nonzero coefficient in one of its elements.
This isolates the rotation weights in circle models of group representations.
-/

public section

open MeasureTheory AddCircle
open scoped ENNReal

variable {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti

/-- The `n`-th coefficient of the `Lᵖ`-valued orbit `θ ↦ f(· + θ)` is the `n`-th Fourier
mode of `f`, including its amplitude. -/
theorem fourierCoeff_translateLp (hp : p ≠ ∞) (f : Lp ℂ p (haarAddCircle (T := T))) (n : ℤ) :
    AddCircle.fourierCoeff (fun θ ↦ Measure.translateLp haarAddCircle p θ f) n =
      AddCircle.fourierCoeff f n • AddCircle.fourierLp p n := by
  have hi := (Measure.continuous_translateLp hp f).integrable_of_hasCompactSupport
    (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _)
  refine Lp.ext (((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable Fact.out) fun m ↦ ?_)
  rw [← fourierCoeffCLM_apply, ← ContinuousLinearMap.fourierCoeff_comp _ hi,
    ← fourierCoeffCLM_apply, map_smul, fourierCoeffCLM_apply, fourierCoeff_fourierLp]
  have hshift (θ : AddCircle T) :
      fourierCoeffCLM p m (Measure.translateLp haarAddCircle p θ f) =
        AddCircle.fourierCoeff f m * AddCircle.fourier m θ := by
    rw [fourierCoeffCLM_apply, AddCircle.fourierCoeff_congr_ae (Measure.coeFn_translateLp θ f),
      Function.comp_def, fourierCoeff_comp_add_right, smul_eq_mul, mul_comm]
  simp only [hshift, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier,
    Pi.single_apply, smul_eq_mul]
  by_cases h : m = n
  · simp [h]
  · simp [h, Ne.symm h]

end TauCeti

/-- A closed translation-invariant subspace contains the character at every frequency
with nonzero coefficient in a member of the subspace. -/
theorem Submodule.fourierLp_mem_of_translateLp_mem (V : Submodule ℂ
    (Lp ℂ p (haarAddCircle (T := T))))
    (hV : IsClosed (V : Set (Lp ℂ p (haarAddCircle (T := T)))))
    (hp : p ≠ ∞) {f : Lp ℂ p (haarAddCircle (T := T))}
    (hf : ∀ θ, Measure.translateLp haarAddCircle p θ f ∈ V) {n : ℤ}
    (hn : AddCircle.fourierCoeff f n ≠ 0) : AddCircle.fourierLp p n ∈ V := by
  rw [← V.smul_mem_iff hn, ← TauCeti.fourierCoeff_translateLp hp, AddCircle.fourierCoeff]
  refine integral_mem_of_isClosed hV ?_ (.of_forall fun θ ↦ V.smul_mem _ (hf θ))
  exact ((Measure.continuous_translateLp hp f).integrable_of_hasCompactSupport
    (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _)).fourier_smul _
