/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
public import TauCeti.Probability.Martingale.TypeCotype.OnCover
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Martingale.TypeCotype.Matrix

/-!
# Finite representability preserves martingale type and cotype

Martingale type and cotype at matching inner and outer exponents pass to finitely
representable Banach spaces with exactly the same constants. These are the local
stability statements used to pass from reflexivity consequences of martingale type
and cotype to the corresponding superreflexivity consequences.

Each finite test lies in a finite-dimensional subspace. Expressing the jump norm as
a single Lᵖ norm on the product with counting measure lets the finite-representability
comparison theorem transfer the inequality. The initial value is included among the
differences, and the finite probability spaces may have arbitrary atom masses.
The transfer works for every positive exponent, over both real and complex scalars.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, Theorem 4.3.5 and pp. 307–309.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
  [IsScalarTower ℝ 𝕜 G] [CompleteSpace G]

private theorem finiteDimensional_type_transfer [FiniteDimensional 𝕜 E]
    (h : FinitelyRepresentable 𝕜 E G) {q : ℝ} (hq : 0 < q) {C : ℝ≥0}
    (hG : MartingaleTypeBound G q q C) {N : ℕ} {ν : Measure (Fin N)}
    [IsProbabilityMeasure ν] {F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))}
    {f : ℕ → Fin N → E} (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (f n) (.ofReal q) ν ≤ C * eLpNorm (jumpNorm f n q) (.ofReal q) ν := by
  rw [eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff f n hq]
  apply h.eLpNorm_le_of_forall_comp (hf.integrable n).aestronglyMeasurable .of_discrete
  intro T
  have ht := hG.eLpNorm_le ((T.restrictScalars ℝ).martingale_comp hf) n
  rw [eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff _ n hq] at ht
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', jumpDiff_def, map_sub,
    apply_ite, map_zero] using ht

private theorem finiteDimensional_cotype_transfer [FiniteDimensional 𝕜 E]
    (h : FinitelyRepresentable 𝕜 E G) {q : ℝ} (hq : 0 < q) {C : ℝ≥0}
    (hG : MartingaleCotypeBound G q q C) {N : ℕ} {ν : Measure (Fin N)}
    [IsProbabilityMeasure ν] {F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))}
    {f : ℕ → Fin N → E} (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (jumpNorm f n q) (.ofReal q) ν ≤ C * eLpNorm (f n) (.ofReal q) ν := by
  rw [eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff f n hq]
  apply h.eLpNorm_le_of_forall_comp .of_discrete (hf.integrable n).aestronglyMeasurable
  intro T
  have ht := hG.eLpNorm_jumpNorm_le ((T.restrictScalars ℝ).martingale_comp hf) n
  rw [eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff _ n hq] at ht
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', jumpDiff_def, map_sub,
    apply_ite, map_zero] using ht

private theorem finite_test_reduction {N : ℕ} {ν : Measure (Fin N)}
    [IsProbabilityMeasure ν] {F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))}
    {f : ℕ → Fin N → E} (hf : Martingale f F ν) (n : ℕ) (q : ℝ) :
    ∃ (S : Submodule 𝕜 E) (_ : FiniteDimensional 𝕜 S) (g : ℕ → Fin N → S),
      Martingale g F ν ∧
      eLpNorm (g n) (.ofReal q) ν = eLpNorm (f n) (.ofReal q) ν ∧
      jumpNorm g n q = jumpNorm f n q := by
  obtain ⟨S, hS, g, hg, hgf⟩ := hf.exists_finiteDimensional_martingale_up_to (𝕜 := 𝕜) n
  refine ⟨S, hS, g, hg, ?_, ?_⟩
  · rw [← S.subtypeₗᵢ.eLpNorm_comp (g n) (.ofReal q) ν]
    congr 1
    exact funext (hgf n le_rfl)
  · rw [← S.subtypeₗᵢ.jumpNorm_comp g n q]
    exact funext fun ω ↦ jumpNorm_congr (fun j hj ↦ hgf j hj ω) q

/-- Martingale type at matching positive exponents passes to every finitely representable
Banach space without increasing the constant. Finite representability may be over either
real or complex scalars. -/
theorem MartingaleTypeBound.finitelyRepresentable {q : ℝ} {C : ℝ≥0}
    (hG : MartingaleTypeBound G q q C) (h : FinitelyRepresentable 𝕜 E G) (hq : 0 < q) :
    MartingaleTypeBound E q q C := by
  apply martingaleTypeBound_iff_fin.mpr
  intro N ν _ F f hf n
  obtain ⟨S, hS, g, hg, he, hj⟩ := finite_test_reduction (𝕜 := 𝕜) hf n q
  let := hS
  have ht := finiteDimensional_type_transfer (h.submodule S) hq hG hg n
  rwa [he, hj] at ht

/-- Martingale cotype at matching positive exponents passes to every finitely representable
Banach space with the same constant, over real or complex scalars. -/
theorem MartingaleCotypeBound.finitelyRepresentable {q : ℝ} {C : ℝ≥0}
    (hG : MartingaleCotypeBound G q q C) (h : FinitelyRepresentable 𝕜 E G) (hq : 0 < q) :
    MartingaleCotypeBound E q q C := by
  apply martingaleCotypeBound_iff_fin.mpr
  intro N ν _ F f hf n
  obtain ⟨S, hS, g, hg, he, hj⟩ := finite_test_reduction (𝕜 := 𝕜) hf n q
  let := hS
  have ht := finiteDimensional_cotype_transfer (h.submodule S) hq hG hg n
  rwa [he, hj] at ht

end TauCeti
