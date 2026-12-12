/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
public import TauCeti.Probability.Martingale.FiniteDimensional
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher

/-!
# Finite representability and one-sided randomized martingale bounds

Each upper or lower randomized martingale bound on a finite sample space passes separately
to a finitely representable Banach space, with the same constant. The filtration and atom
masses are arbitrary. Quantifying these estimates over finite probability models gives
stability of the two one-sided finite UMD tests, without identifying them with dyadic tests.

The randomized norm uses independent fair real signs, also for complex fibres. The
unrandomized sum of differences is the terminal value minus the initial value. No assumption
on the initial value is needed, and all extended exponents and constants are allowed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 307–309.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 E F Ω : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [CompleteSpace F]
  [Finite Ω] [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {n : ℕ} {ℱ : Filtration (Fin (n + 1)) ‹MeasurableSpace Ω›}
  {f : Fin (n + 1) → Ω → E} {p C : ℝ≥0∞}

/-- An upper randomized difference bound on a finite filtered measure space passes to every
finitely representable Banach space without increasing the constant. In particular this
applies to finite probability filtrations with arbitrary atom masses. -/
theorem FinitelyRepresentable.martingale_randomized_upper_bound
    (h : FinitelyRepresentable 𝕜 E F) (hf : Martingale f ℱ μ)
    (hF : ∀ g : Fin (n + 1) → Ω → F, Martingale g ℱ μ →
      rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ g k.succ ω - g k.castSucc ω) p μ ≤
        C * eLpNorm (fun ω ↦ g (Fin.last n) ω - g 0 ω) p μ) :
    rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ f k.succ ω - f k.castSucc ω) p μ ≤
      C * eLpNorm (fun ω ↦ f (Fin.last n) ω - f 0 ω) p μ := by
  obtain ⟨S, hS, g, hg, hgf⟩ := hf.exists_finiteDimensional (𝕜 := 𝕜)
  let := hS
  let d : Fin n → Ω → S := fun k ω ↦ g k.succ ω - g k.castSucc ω
  have hd (k : Fin n) : AEStronglyMeasurable (d k) μ :=
    (hg.integrable k.succ).aestronglyMeasurable.sub
      (hg.integrable k.castSucc).aestronglyMeasurable
  have hsum := aestronglyMeasurable_sum_units_smul_prod d μ hd
  have ht := (hg.integrable (Fin.last n)).aestronglyMeasurable.sub
    (hg.integrable 0).aestronglyMeasurable
  have hb := (h.submodule S).eLpNorm_le_of_forall_comp (p := p) (q := p) (C := C)
    hsum ht (fun T ↦ ?_)
  · rw [← rademacherELpNorm_eq_eLpNorm_prod d p μ hd,
      ← S.subtypeₗᵢ.rademacherELpNorm_comp d p μ,
      ← S.subtypeₗᵢ.eLpNorm_comp (g (Fin.last n) - g 0) p μ] at hb
    simpa [d, hgf] using hb
  · have hT := hF (fun i ω ↦ T (g i ω)) ((T.restrictScalars ℝ).martingale_comp hg)
    simp only [← map_sub] at hT
    rw [rademacherELpNorm_eq_eLpNorm_prod _ p μ (fun k ↦
      T.continuous.comp_aestronglyMeasurable (hd k))] at hT
    simpa only [Function.comp_def, d, Pi.sub_apply, map_sub, map_sum, Units.smul_def,
      map_zsmul] using hT

/-- A lower randomized difference bound on a finite filtered measure space passes to every
finitely representable Banach space without increasing the constant. This is independent of
any upper randomized bound. -/
theorem FinitelyRepresentable.martingale_randomized_lower_bound
    (h : FinitelyRepresentable 𝕜 E F) (hf : Martingale f ℱ μ)
    (hF : ∀ g : Fin (n + 1) → Ω → F, Martingale g ℱ μ →
      eLpNorm (fun ω ↦ g (Fin.last n) ω - g 0 ω) p μ ≤
        C * rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ g k.succ ω - g k.castSucc ω) p μ) :
    eLpNorm (fun ω ↦ f (Fin.last n) ω - f 0 ω) p μ ≤
      C * rademacherELpNorm (fun k : Fin n ↦ fun ω ↦ f k.succ ω - f k.castSucc ω) p μ := by
  obtain ⟨S, hS, g, hg, hgf⟩ := hf.exists_finiteDimensional (𝕜 := 𝕜)
  let := hS
  let d : Fin n → Ω → S := fun k ω ↦ g k.succ ω - g k.castSucc ω
  have hd (k : Fin n) : AEStronglyMeasurable (d k) μ :=
    (hg.integrable k.succ).aestronglyMeasurable.sub
      (hg.integrable k.castSucc).aestronglyMeasurable
  have hsum := aestronglyMeasurable_sum_units_smul_prod d μ hd
  have ht := (hg.integrable (Fin.last n)).aestronglyMeasurable.sub
    (hg.integrable 0).aestronglyMeasurable
  have hb := (h.submodule S).eLpNorm_le_of_forall_comp (p := p) (q := p) (C := C)
    ht hsum (fun T ↦ ?_)
  · rw [← rademacherELpNorm_eq_eLpNorm_prod d p μ hd,
      ← S.subtypeₗᵢ.rademacherELpNorm_comp d p μ,
      ← S.subtypeₗᵢ.eLpNorm_comp (g (Fin.last n) - g 0) p μ] at hb
    simpa [d, hgf] using hb
  · have hT := hF (fun i ω ↦ T (g i ω)) ((T.restrictScalars ℝ).martingale_comp hg)
    simp only [← map_sub] at hT
    rw [rademacherELpNorm_eq_eLpNorm_prod _ p μ (fun k ↦
      T.continuous.comp_aestronglyMeasurable (hd k))] at hT
    simpa only [Function.comp_def, d, Pi.sub_apply, map_sub, map_sum, Units.smul_def,
      map_zsmul] using hT

end TauCeti
