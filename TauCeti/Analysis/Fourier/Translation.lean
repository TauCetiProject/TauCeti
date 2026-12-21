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

For `1 ≤ p < ∞`, the Fourier coefficients of the translation orbit of a Banach-valued
`Lᵖ` function on the circle are its individual Fourier modes. In the scalar case, a closed
translation-invariant subspace contains every character that occurs with nonzero coefficient
in one of its elements, and a function whose translates are its multiples by a character is a
multiple of that character.
This isolates the rotation weights in circle models of group representations.
-/

public section

open MeasureTheory AddCircle
open scoped ENNReal

variable {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti

/-- The `n`-th coefficient of the `Lᵖ`-valued orbit `θ ↦ f(· + θ)` is the `n`-th Fourier
mode of `f`, including its amplitude. -/
theorem fourierCoeff_translateLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hp : p ≠ ∞) (f : Lp E p (haarAddCircle (T := T))) (n : ℤ) :
    AddCircle.fourierCoeff (fun θ ↦ Measure.translateLp haarAddCircle p θ f) n =
      fourierModeLp p n (AddCircle.fourierCoeff f n) := by
  have hi := (Measure.continuous_translateLp hp f).integrable_of_hasCompactSupport
    (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _)
  refine Lp.ext (((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable Fact.out) fun m ↦ ?_)
  rw [← fourierCoeffCLM_apply, ← ContinuousLinearMap.fourierCoeff_comp _ hi,
    fourierCoeff_fourierModeLp]
  have hshift (θ : AddCircle T) :
      fourierCoeffCLM p m (Measure.translateLp haarAddCircle p θ f) =
        AddCircle.fourier m θ • AddCircle.fourierCoeff f m := by
    rw [fourierCoeffCLM_apply, AddCircle.fourierCoeff_congr_ae (Measure.coeFn_translateLp θ f),
      Function.comp_def, fourierCoeff_comp_add_right]
  simp only [hshift]
  rw [← AddCircle.fourierCoeff_congr_ae (coeFn_fourierModeLp (p := p) m
    (AddCircle.fourierCoeff f m)), fourierCoeff_fourierModeLp]
  by_cases h : m = n
  · simp [h]
  · simp [h, Ne.symm h]

/-- The scalar Fourier mode of amplitude `c` is the multiple `c • e_n` of the `Lᵖ` monomial. -/
theorem fourierModeLp_eq_smul_fourierLp (n : ℤ) (c : ℂ) :
    fourierModeLp (T := T) p n c = c • AddCircle.fourierLp p n := by
  simpa only [fourierModeLp_apply, ContinuousLinearMap.id_compLpL,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.compLpL_apply] using
    ContinuousLinearMap.compLpL_toSpanSingleton (ContinuousLinearMap.id ℂ ℂ) c
      (AddCircle.fourierLp (T := T) p n)

/-- **Joint eigenvectors of the translations.** For `1 ≤ p < ∞`, an `Lᵖ` function whose
translates are its multiples by the character of index `n`, `f(· + θ) = e_n(θ) f` for every
`θ`, is the multiple `f̂(n) e_n` of that character. -/
theorem eq_fourierCoeff_smul_fourierLp_of_translateLp_eq (hp : p ≠ ∞)
    {f : Lp ℂ p (haarAddCircle (T := T))} {n : ℤ}
    (hf : ∀ θ, Measure.translateLp haarAddCircle p θ f = AddCircle.fourier n θ • f) :
    f = AddCircle.fourierCoeff f n • AddCircle.fourierLp p n := by
  have h := fourierCoeff_translateLp hp f n
  rw [funext hf, fourierModeLp_eq_smul_fourierLp, AddCircle.fourierCoeff] at h
  simp only [smul_smul, fourier_neg_mul_fourier, one_smul, integral_const, probReal_univ] at h
  exact (one_smul ℝ f).symm.trans h

end TauCeti

/-- A closed translation-invariant subspace contains the character at every frequency
with nonzero coefficient in a member of the subspace. -/
theorem Submodule.fourierLp_mem_of_translateLp_mem (V : Submodule ℂ
    (Lp ℂ p (haarAddCircle (T := T))))
    (hV : IsClosed (V : Set (Lp ℂ p (haarAddCircle (T := T)))))
    (hp : p ≠ ∞) {f : Lp ℂ p (haarAddCircle (T := T))}
    (hf : ∀ θ, Measure.translateLp haarAddCircle p θ f ∈ V) {n : ℤ}
    (hn : AddCircle.fourierCoeff f n ≠ 0) : AddCircle.fourierLp p n ∈ V := by
  rw [← V.smul_mem_iff hn, ← TauCeti.fourierModeLp_eq_smul_fourierLp,
    ← TauCeti.fourierCoeff_translateLp hp, AddCircle.fourierCoeff]
  refine integral_mem_of_isClosed hV ?_ (.of_forall fun θ ↦ V.smul_mem _ (hf θ))
  exact ((Measure.continuous_translateLp hp f).integrable_of_hasCompactSupport
    (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _)).fourier_smul _
