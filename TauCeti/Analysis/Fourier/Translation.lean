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
in one of its elements. A function on which every translation acts as multiplication by the
value of a character is the corresponding Fourier mode.
This isolates the rotation weights in circle models of group representations.
-/

public section

open MeasureTheory AddCircle
open scoped ENNReal

variable {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti

/-- The scalar Fourier mode of amplitude `c` is the multiple `c e_n` of the character. -/
theorem fourierModeLp_eq_smul_fourierLp (n : ℤ) (c : ℂ) :
    fourierModeLp (T := T) p n c = c • AddCircle.fourierLp p n := by
  simpa only [fourierModeLp_apply, ContinuousLinearMap.id_compLpL,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.compLpL_apply] using
    ContinuousLinearMap.compLpL_toSpanSingleton (ContinuousLinearMap.id ℂ ℂ)
      c (AddCircle.fourierLp (T := T) p n)

/-- Translation by `θ` multiplies the `n`-th Fourier coefficient of an `Lᵖ` function on the circle
by `e_n(θ)`. -/
theorem fourierCoeff_coeFn_translateLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (θ : AddCircle T) (f : Lp E p (haarAddCircle (T := T)))
    (n : ℤ) :
    AddCircle.fourierCoeff (Measure.translateLp haarAddCircle p θ f) n =
      AddCircle.fourier n θ • AddCircle.fourierCoeff f n := by
  rw [AddCircle.fourierCoeff_congr_ae (Measure.coeFn_translateLp θ f), Function.comp_def,
    fourierCoeff_comp_add_right]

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
  simp only [fourierCoeffCLM_apply, fourierCoeff_coeFn_translateLp]
  rw [← AddCircle.fourierCoeff_congr_ae (coeFn_fourierModeLp (p := p) m
    (AddCircle.fourierCoeff f m)), fourierCoeff_fourierModeLp]
  by_cases h : m = n
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Weight vectors of translations.** If every translation by `θ` multiplies an `Lᵖ` function on
the circle by `e_n(θ)`, then the function is its `n`-th Fourier mode. -/
theorem eq_fourierModeLp_of_forall_translateLp_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : Lp E p (haarAddCircle (T := T))} {n : ℤ}
    (hf : ∀ θ, Measure.translateLp haarAddCircle p θ f = AddCircle.fourier n θ • f) :
    f = fourierModeLp p n (AddCircle.fourierCoeff f n) := by
  refine Lp.ext (((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable Fact.out) fun m ↦ ?_)
  rw [fourierCoeff_fourierModeLp]
  split_ifs with hmn
  · rw [hmn]
  -- A nonzero coefficient of index `m` forces the characters `e_m` and `e_n` to agree.
  by_contra hm
  have hchar : AddCircle.fourier (T := T) m = AddCircle.fourier n := ContinuousMap.ext fun θ ↦ by
    refine smul_left_injective ℂ hm ?_
    have h := congrArg (fourierCoeffCLM p m) (hf θ)
    rwa [map_smul, fourierCoeffCLM_apply, fourierCoeffCLM_apply,
      fourierCoeff_coeFn_translateLp] at h
  have hcoeff := fourierCoeff_fourierLp (T := T) p n m
  rw [AddCircle.fourierLp, ← hchar, ← AddCircle.fourierLp, fourierCoeff_fourierLp, ite_eq_left rfl,
    ite_eq_right hmn] at hcoeff
  exact one_ne_zero hcoeff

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
