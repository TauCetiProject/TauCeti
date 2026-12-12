/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Randomized bounds on finite probability filtrations

`TauCeti.UMD.RandomBound` tests either direction of the comparison between a finite
martingale difference sum and its independent real-sign randomization. The underlying finite
probability space has arbitrary atom masses; these tests are distinct from the one-sided
dyadic tests. Each bound passes separately to finitely representable spaces with exactly the
same constant, without assuming the other direction of the comparison.

Real linear finite representability suffices, so the results also apply to the underlying
real spaces of complex Banach spaces. These are finite-probability tests; no transfer to
arbitrary filtrations is asserted here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 282–286, and §4.3, pp. 307–309.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.UMD

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An upper (`true`) or lower (`false`) randomized bound on a Banach space, tested on all finite
probability filtrations with arbitrary atom masses. Randomization uses independent fair real
signs. -/
def RandomBound (upper : Bool) (p C : ℝ≥0∞) : Prop :=
  ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
    (d : Fin n → Fin N → E), LpDifferences μ F p d →
    if upper then rademacherELpNorm d p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ
    else eLpNorm (fun ω ↦ ∑ i, d i ω) p μ ≤ C * rademacherELpNorm d p μ

variable {E}

/-- Characterization of the finite-probability randomized test. -/
theorem randomBound_iff (upper : Bool) (p C : ℝ≥0∞) : RandomBound E upper p C ↔
    ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
      (d : Fin n → Fin N → E), LpDifferences μ F p d →
      if upper then rademacherELpNorm d p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ
      else eLpNorm (fun ω ↦ ∑ i, d i ω) p μ ≤ C * rademacherELpNorm d p μ := Iff.rfl

/-- Increasing the constant preserves either randomized bound. -/
theorem RandomBound.mono {upper : Bool} {p C D : ℝ≥0∞}
    (h : RandomBound E upper p C) (hCD : C ≤ D) : RandomBound E upper p D := by
  intro N μ _ F n d hd
  have htest := h N μ F n d hd
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at htest ⊢ <;>
    exact htest.trans (mul_le_mul_left hCD _)

/-- Each finite-probability randomized bound passes to real finitely representable spaces,
with the same constant. This applies separately to the upper and lower bounds. -/
theorem RandomBound.finitelyRepresentable {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {upper : Bool} {p C : ℝ≥0∞}
    (hG : RandomBound G upper p C) (h : FinitelyRepresentable ℝ E G) :
    RandomBound E upper p C := by
  intro N μ _ F n d hd
  let S := Submodule.span ℝ (Set.range (fun z : Fin n × Fin N ↦ d z.1 z.2))
  let := FiniteDimensional.span_of_finite ℝ (Set.finite_range (fun z : Fin n × Fin N ↦ d z.1 z.2))
  let w : Fin n → Fin N → S := fun i ω ↦ ⟨d i ω, Submodule.subset_span ⟨(i, ω), rfl⟩⟩
  have hw (i : Fin n) (ω : Fin N) : (w i ω : E) = d i ω := rfl
  -- A bounded retraction onto the span preserves adaptedness and centering.
  have hw' : LpDifferences μ F p w := by
    obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
    have hd' : LpDifferences μ F p (fun i ω ↦ (w i ω : E)) := by simpa only [hw] using hd
    simpa only [hP] using hd'.map P
  let plain : Fin N → S := fun ω ↦ ∑ i, w i ω
  let rand : (Fin n → ℤˣ) × Fin N → S := fun z ↦ ∑ i, z.1 i • w i z.2
  have hplain : eLpNorm plain p μ = eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
    apply eLpNorm_congr_norm_ae .of_discrete .of_discrete
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [← Submodule.norm_coe]
      simp [plain, hw]
  have hrand : eLpNorm rand p ((uniformOn Set.univ).prod μ) = rademacherELpNorm d p μ := by
    rw [rademacherELpNorm_eq_eLpNorm_prod d p μ (fun _ ↦ .of_discrete)]
    apply eLpNorm_congr_norm_ae .of_discrete .of_discrete
    exact Filter.Eventually.of_forall fun z ↦ by
      rw [← Submodule.norm_coe]
      simp [rand, hw]
  have htest (T : S →L[ℝ] G) := hG N μ F n (fun i ω ↦ T (w i ω)) (hw'.map T)
  have hnorm (T : S →L[ℝ] G) :
      rademacherELpNorm (fun i ω ↦ T (w i ω)) p μ =
        eLpNorm (T ∘ rand) p ((uniformOn Set.univ).prod μ) := by
    rw [rademacherELpNorm_eq_eLpNorm_prod _ p μ (fun _ ↦ .of_discrete)]
    congr 1
    funext z
    simp [rand, map_sum]
  have hplainT (T : S →L[ℝ] G) :
      (fun ω ↦ ∑ i, T (w i ω)) = T ∘ plain := by
    funext ω
    simp [plain]
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at htest ⊢
  · rw [← hplain, ← hrand]
    exact (h.submodule S).eLpNorm_le_of_forall_comp .of_discrete .of_discrete
      (fun T ↦ by simpa only [hnorm, hplainT] using htest T)
  · rw [← hplain, ← hrand]
    exact (h.submodule S).eLpNorm_le_of_forall_comp .of_discrete .of_discrete
      (fun T ↦ by simpa only [hnorm, hplainT] using htest T)

end TauCeti.UMD
