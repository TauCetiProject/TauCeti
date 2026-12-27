/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Randomized bounds on finite probability filtrations

`TauCeti.UMD.RandomBound` tests either direction of the comparison between a finite
martingale difference sum and its independent real-sign randomization. The underlying finite
probability space has arbitrary atom masses; these tests are distinct from the one-sided
dyadic tests. Each bound pulls back along a linear embedding at the cost of its distortion
and passes to finitely representable spaces with the same constant. Neither transfer assumes
the other direction of the comparison.

On a nonzero space, a one-step test forces either bound to be at least one at every nonzero
exponent. Real linear finite representability suffices, so the results also apply to the underlying
real spaces of complex Banach spaces. These are finite-probability tests; no transfer to
arbitrary filtrations is asserted here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 282–286, and §4.3, pp. 307–309.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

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

/-- A nonzero one-step difference forces either randomized bound to be at least one, at any
nonzero exponent. -/
theorem RandomBound.one_le [Nontrivial E] {upper : Bool} {p K : ℝ≥0∞}
    (h : RandomBound E upper p K) (hp : p ≠ 0) : 1 ≤ K := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let μ : Measure (Fin 2) := uniformOn Set.univ
  let F : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    { seq := fun k ↦ if k = 0 then ⊥ else inferInstance
      mono' := by
        intro i j hij
        by_cases hi : i = 0
        · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun k ↦ by split <;> simp }
  have hF (k : ℕ) : F k = if k = 0 then ⊥ else
      (inferInstance : MeasurableSpace (Fin 2)) := (rfl)
  let f : Fin 2 → E := fun ω ↦ if ω = 0 then x else -x
  have hd : LpDifferences μ F p (fun _ : Fin 1 ↦ f) := by
    rw [lpDifferences_iff]
    intro i
    have hi : i.val = 0 := by omega
    refine ⟨?_, .of_discrete, fun A hA _ ↦ ⟨IntegrableOn.of_finite (Set.toFinite _), ?_⟩⟩
    · rw [hi, hF, ite_eq_right (by omega)]
      exact .of_discrete
    · have hA' : MeasurableSet[⊥] A := by rwa [hi, hF, ite_eq_left rfl] at hA
      rcases MeasurableSpace.measurableSet_bot_iff.mp hA' with rfl | rfl
      · simp
      · simp [μ, Probability.integral_uniformOn_univ, f, Fin.sum_univ_two]
  have hnorm : eLpNorm f p μ = (‖x‖₊ : ℝ≥0∞) := by
    have heq : eLpNorm f p μ = eLpNorm (fun _ : Fin 2 ↦ x) p μ :=
      eLpNorm_congr_norm_ae .of_discrete .of_discrete
        (.of_forall fun ω ↦ by simp only [f]; split_ifs <;> simp)
    rw [heq]
    simp [eLpNorm_const, hp, μ, eNorm_eq_nnNorm]
  have htest := (randomBound_iff upper p K).mp h 2 μ F 1 (fun _ ↦ f) hd
  have hrandom : rademacherELpNorm (fun _ : Fin 1 ↦ f) p μ = eLpNorm f p μ :=
    rademacherELpNorm_of_unique _ _ _ .of_discrete
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, hrandom,
    Fin.sum_univ_one, hnorm] at htest
  all_goals
    exact (ENNReal.mul_le_mul_iff_left (by simpa using hx) ENNReal.coe_ne_top).mp
      (by simpa using htest : (1 : ℝ≥0∞) * ‖x‖₊ ≤ K * ‖x‖₊)

/-- A function of nonzero Lᵖ seminorm witnesses that the space is nontrivial, so either
randomized bound has a nonzero constant at a nonzero exponent. -/
theorem RandomBound.ne_zero_of_eLpNorm_ne_zero {upper : Bool} {p K : ℝ≥0∞}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → E}
    (h : RandomBound E upper p K) (hp : p ≠ 0) (hg : eLpNorm g p μ ≠ 0) : K ≠ 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim g 0] at hg
  exact (zero_lt_one.trans_le (h.one_le hp)).ne'

/-- Either randomized bound pulls back along a continuous linear embedding with loss
at most the operator norm times a Lipschitz constant of the inverse on the range. -/
theorem RandomBound.of_antilipschitz {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {upper : Bool} {p C : ℝ≥0∞}
    (h : RandomBound G upper p C) (T : E →L[ℝ] G)
    {K : ℝ≥0} (hT : AntilipschitzWith K T) :
    RandomBound E upper p (K * C * ‖T‖ₑ) := by
  rw [randomBound_iff]
  intro N μ _ F n d hd
  have hpull {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
      [Finite Ω] [MeasurableSingletonClass Ω] {ν : Measure Ω} {ν' : Measure Ω'}
      {f : Ω → E} {g : Ω' → E}
      (ht : eLpNorm (fun ω ↦ T (f ω)) p ν ≤ C * eLpNorm (fun ω ↦ T (g ω)) p ν') :
      eLpNorm f p ν ≤ K * C * ‖T‖ₑ * eLpNorm g p ν' := by
    have hlo := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := ν) (f := f)
      (g := fun ω ↦ T (f ω)) .of_discrete
      (.of_forall fun ω ↦ T.bound_of_antilipschitz hT (f ω)) p
    rw [ENNReal.ofReal_coe_nnreal] at hlo
    rw [mul_assoc, mul_assoc]
    exact hlo.trans (mul_le_mul_right (ht.trans (mul_le_mul_right T.eLpNorm_comp_le _)) _)
  have ht := (randomBound_iff upper p C).mp h N μ F n _ (hd.map T)
  rw [rademacherELpNorm_eq_eLpNorm_prod _ p μ (fun _ ↦ .of_discrete)] at ht ⊢
  simp only [Units.smul_def] at ht ⊢
  simp only [← map_sum, ← map_zsmul] at ht
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> exact hpull ht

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
