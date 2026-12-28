/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Distortion
public import TauCeti.Probability.Martingale.TypeCotype.OnCover
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Martingale.Basic

/-!
# Finite representability preserves martingale type and cotype

Martingale type and cotype pass to finitely representable Banach spaces with exactly
the same constants. The inner exponent of the jump norm may differ from the outer
exponent of the probability space. Finite tests include the initial value and allow
arbitrary atom masses.

Each finite test lies in a finite-dimensional subspace. Pulling back the estimate by
a linear embedding costs at most its distortion, by
`TauCeti.MartingaleTypeBound.of_antilipschitz` and
`TauCeti.MartingaleCotypeBound.of_antilipschitz`. Finite representability lets this
distortion approach one over either real or complex scalars.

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

private theorem finite_test_reduction {N : ℕ} {ν : Measure (Fin N)}
    [IsProbabilityMeasure ν] {F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))}
    {f : ℕ → Fin N → E} (hf : Martingale f F ν) (n : ℕ) (q r : ℝ) :
    ∃ (S : Submodule 𝕜 E) (_ : FiniteDimensional 𝕜 S) (g : ℕ → Fin N → S),
      Martingale g F ν ∧
      eLpNorm (g n) (.ofReal r) ν = eLpNorm (f n) (.ofReal r) ν ∧
      jumpNorm g n q = jumpNorm f n q := by
  obtain ⟨S, hS, g, hg, hgf⟩ := hf.exists_finiteDimensional_martingale_up_to (𝕜 := 𝕜) n
  refine ⟨S, hS, g, hg, ?_, ?_⟩
  · rw [← S.subtypeₗᵢ.eLpNorm_comp (g n) (.ofReal r) ν]
    congr 1
    exact funext (hgf n le_rfl)
  · rw [← S.subtypeₗᵢ.jumpNorm_comp g n q]
    exact funext fun ω ↦ jumpNorm_congr (fun j hj ↦ hgf j hj ω) q

/-- Martingale type with a positive inner exponent passes to finitely representable Banach
spaces over either real or complex scalars, preserving both exponents and the constant. -/
theorem MartingaleTypeBound.finitelyRepresentable {t r : ℝ} {C : ℝ≥0}
    (hG : MartingaleTypeBound G t r C) (h : FinitelyRepresentable 𝕜 E G) (ht : 0 < t) :
    MartingaleTypeBound E t r C := by
  apply martingaleTypeBound_iff_fin.mpr
  intro N ν _ F f hf n
  obtain ⟨S, hS, g, hg, he, hj⟩ := finite_test_reduction (𝕜 := 𝕜) hf n t r
  let := hS
  rw [← he, ← hj]
  refine h.le_of_forall_antilipschitz S fun T K hT ↦ ?_
  have hb := (hG.of_antilipschitz ht (T.restrictScalars ℝ) hT).eLpNorm_le hg n
  refine hb.trans_eq ?_
  simp only [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← ofReal_norm,
    ContinuousLinearMap.norm_restrictScalars]
  ac_rfl

/-- Martingale cotype with a positive inner exponent passes to finitely representable Banach
spaces over either real or complex scalars, preserving both exponents and the constant. -/
theorem MartingaleCotypeBound.finitelyRepresentable {q r : ℝ} {C : ℝ≥0}
    (hG : MartingaleCotypeBound G q r C) (h : FinitelyRepresentable 𝕜 E G) (hq : 0 < q) :
    MartingaleCotypeBound E q r C := by
  apply martingaleCotypeBound_iff_fin.mpr
  intro N ν _ F f hf n
  obtain ⟨S, hS, g, hg, he, hj⟩ := finite_test_reduction (𝕜 := 𝕜) hf n q r
  let := hS
  rw [← he, ← hj]
  refine h.le_of_forall_antilipschitz S fun T K hT ↦ ?_
  have hb := (hG.of_antilipschitz hq (T.restrictScalars ℝ) hT).eLpNorm_jumpNorm_le hg n
  refine hb.trans_eq ?_
  simp only [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← ofReal_norm,
    ContinuousLinearMap.norm_restrictScalars]
  ac_rfl

end TauCeti
