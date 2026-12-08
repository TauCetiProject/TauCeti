/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Energy
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Geometry.Manifold.Riemannian.Distance.Energy
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Holder

/-!
# Reduced action bounds and compactness of paths

A scalar-curvature lower bound controls the negative potential in Perelman's square-time
reduced action. Comparison with a fixed Riemannian metric then bounds the reference kinetic
energy. The reference norm is supplied by `RiemannianBundle`, and
`IsRiemannianManifold` ties its length distance to the ambient distance. The comparison
hypothesis explicitly relates this reference norm to the evolving metric. This gives a common
square-root modulus for continuous paths which are `C¹` only in the interior of their interval.
On a complete reference manifold, a sequence with fixed endpoints, bounded action, these
curvature and metric comparisons, and integrable action density has a subsequence converging
uniformly on the closed interval with the same Hölder bound.

The limit retains prescribed endpoints. Lower semicontinuity and regularity of a minimizing
limit are separate steps in the direct method.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 7.2.
* Formalization references: https://github.com/frenzymath/lean-eval-submissions and
  https://github.com/frenzymath/PoincareConjecture.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  [T2Space M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- A lower bound for scalar curvature bounds the square-time scalar potential on a
compact interval. Only the scalar values along the specified path enter the estimate. -/
private theorem neg_two_mul_max_sq_mul_le_two_mul_sq_mul_scalarCurvature
    {α : ℝ → M} {a b T K s : ℝ} (hK : 0 ≤ K) (hs : s ∈ Icc a b)
    (hR : -K ≤ (g (T - s ^ 2)).scalarCurvature (α s)) :
    -(2 * max (a ^ 2) (b ^ 2) * K) ≤ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s) := by
  have hsq : s ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
    have h := pow_le_pow_left₀ (abs_nonneg s) (abs_le_max_abs_abs hs.1 hs.2) 2
    simpa only [max_pow_of_nonneg (abs_nonneg a) (abs_nonneg b), sq_abs] using h
  have h₁ := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * s ^ 2)
  have h₂ := mul_le_mul_of_nonneg_right hsq hK
  nlinarith

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- An almost-everywhere comparison with the evolving kinetic density makes the measurable
reference kinetic density integrable and gives a curvature-corrected reference-energy bound. -/
theorem intervalIntegrable_sq_norm_curveVelocity_and_energy_le_of_kinetic_comparison
    {α : ℝ → M} {a b T K Q : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hL : IntervalIntegrable (fun s ↦ (g (T - s ^ 2)).inner (α s)
      (curveVelocity I α s) (curveVelocity I α s) / 2 +
      2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s)) volume a b)
    (hR : ∀ᵐ s ∂(volume.restrict (Ioo a b)), -K ≤ (g (T - s ^ 2)).scalarCurvature (α s))
    (hcompare : ∀ᵐ s ∂(volume.restrict (Ioo a b)), ‖curveVelocity I α s‖ ^ 2 ≤
      Q * (g (T - s ^ 2)).inner (α s) (curveVelocity I α s)
        (curveVelocity I α s))
    (hmeas : AEStronglyMeasurable (fun s ↦ ‖curveVelocity I α s‖ ^ 2)
      (volume.restrict (uIoc a b))) :
    IntervalIntegrable (fun s ↦ ‖curveVelocity I α s‖ ^ 2) volume a b ∧
      energy I α a b ≤ Q *
        (regularizedReducedAction I g T α a b + 2 * max (a ^ 2) (b ^ 2) * K * (b - a)) := by
  let L : ℝ → ℝ := fun s ↦ (g (T - s ^ 2)).inner (α s)
    (curveVelocity I α s) (curveVelocity I α s) / 2 +
    2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s)
  let B := 2 * max (a ^ 2) (b ^ 2) * K
  have hLint : IntervalIntegrable L volume a b := hL
  have hmajor : IntervalIntegrable (fun s ↦ (2 * Q) * (L s + B)) volume a b :=
    (hLint.add intervalIntegrable_const).const_mul _
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioo a b)),
      ‖curveVelocity I α s‖ ^ 2 ≤ (2 * Q) * (L s + B) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hR, hcompare] with s hs hRs hcomp
    have hpot := neg_two_mul_max_sq_mul_le_two_mul_sq_mul_scalarCurvature hK
      (Ioo_subset_Icc_self hs) hRs
    have hnonneg : 0 ≤ 2 * Q := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hpot hnonneg
    dsimp only [L, B]
    nlinarith only [hcomp, hscaled]
  have hE : IntervalIntegrable (fun s ↦ ‖curveVelocity I α s‖ ^ 2) volume a b := by
    apply hmajor.mono_fun' hmeas
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hbound] with s hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖curveVelocity I α s‖)] using hs
  have href := intervalIntegral.integral_mono_ae_restrict hab hE hmajor
    (by rwa [← restrict_Ioo_eq_restrict_Icc])
  have haction : regularizedReducedAction I g T α a b = ∫ s in a..b, L s :=
    regularizedReducedAction_def I g T α a b
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hLint intervalIntegrable_const, ← haction,
    intervalIntegral.integral_const, smul_eq_mul] at href
  refine ⟨hE, ?_⟩
  rw [energy_def]
  dsimp only [B] at href
  nlinarith only [href]

/-- A reduced-action bound with integrable density, lower scalar curvature and a reference metric
comparison gives a square-root Hölder bound on the closed interval. -/
theorem holderOnWith_of_regularizedReducedAction_le {α : ℝ → M} {a b T K Q A : ℝ}
    (hα : ContinuousOn α (Icc a b)) (hreg : ContMDiffOn 𝓘(ℝ, ℝ) I 1 α (Ioo a b))
    (hL : IntervalIntegrable (fun s ↦ (g (T - s ^ 2)).inner (α s)
      (curveVelocity I α s) (curveVelocity I α s) / 2 +
      2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s)) volume a b)
    (hR : ∀ᵐ s ∂(volume.restrict (Ioo a b)), -K ≤ (g (T - s ^ 2)).scalarCurvature (α s))
    (hcompare : ∀ᵐ s ∂(volume.restrict (Ioo a b)), ‖curveVelocity I α s‖ ^ 2 ≤
      Q * (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s))
    (hA : regularizedReducedAction I g T α a b ≤ A) :
    HolderOnWith
      (Real.sqrt (2 * max Q 0 * (A + 2 * max (a ^ 2) (b ^ 2) * max K 0 * (b - a)))).toNNReal
      (1 / 2) α (Icc a b) := by
  by_cases hab : a ≤ b
  swap
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    exact holderOnWith_empty _ _ _
  have hmeas : AEStronglyMeasurable (fun s ↦ ‖curveVelocity I α s‖ ^ 2)
      (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    have hnorm : ContinuousOn (fun s ↦ ‖curveVelocity I α s‖ ^ 2) (Ioo a b) :=
      (hreg.continuousOn_norm_curveVelocity isOpen_Ioo).fun_pow 2
    exact hnorm.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨hE, hbound⟩ :=
    intervalIntegrable_sq_norm_curveVelocity_and_energy_le_of_kinetic_comparison
      hab (le_max_right K 0) (le_max_right Q 0)
      hL (hR.mono fun _ hs ↦ (neg_le_neg (le_max_left K 0)).trans hs)
      (hcompare.mono fun s hs ↦ hs.trans
        (mul_le_mul_of_nonneg_right (le_max_left Q 0)
          ((g (T - s ^ 2)).toRiemannianMetric.inner_self_nonneg _ _))) hmeas
  exact TauCeti.IsRiemannianManifold.holderOnWith_of_two_mul_energy_le hα hreg hE
    (by nlinarith [mul_le_mul_of_nonneg_left hA (le_max_right Q 0)])

end TauCeti.Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- On a complete reference manifold, paths with fixed endpoints, a uniform scalar-curvature
lower bound, a uniform reference/evolving metric comparison, integrable action densities,
and uniformly bounded reduced action have a continuous uniform limit along a subsequence.
The limit retains the common square-root Hölder bound. -/
theorem exists_tendstoUniformlyOn_subseq_of_regularizedReducedAction_le
    {α : ℕ → ℝ → M} {a b T K Q A : ℝ} (hab : a ≤ b) (p q : M)
    (hα : ∀ n, ContinuousOn (α n) (Icc a b))
    (hreg : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (α n) (Ioo a b))
    (hL : ∀ n, IntervalIntegrable (fun s ↦ (g (T - s ^ 2)).inner (α n s)
      (curveVelocity I (α n) s) (curveVelocity I (α n) s) / 2 +
      2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α n s)) volume a b)
    (hR : ∀ n, ∀ᵐ s ∂(volume.restrict (Ioo a b)), -K ≤ (g (T - s ^ 2)).scalarCurvature (α n s))
    (hcompare : ∀ n, ∀ᵐ s ∂(volume.restrict (Ioo a b)), ‖curveVelocity I (α n) s‖ ^ 2 ≤
      Q * (g (T - s ^ 2)).inner (α n s) (curveVelocity I (α n) s) (curveVelocity I (α n) s))
    (hA : ∀ n, regularizedReducedAction I g T (α n) a b ≤ A)
    (hp : ∀ n, α n a = p) (hq : ∀ n, α n b = q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ → M,
      Continuous γ ∧ γ a = p ∧ γ b = q ∧
        HolderOnWith (Real.sqrt
          (2 * max Q 0 * (A + 2 * max (a ^ 2) (b ^ 2) * max K 0 * (b - a)))).toNNReal
          (1 / 2) γ (Icc a b) ∧
        TendstoUniformlyOn (fun n ↦ α (φ n)) γ atTop (Icc a b) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let C :=
    (Real.sqrt (2 * max Q 0 * (A + 2 * max (a ^ 2) (b ^ 2) * max K 0 * (b - a)))).toNNReal
  have hmod (n : ℕ) : HolderOnWith C (1 / 2) (α n) (Icc a b) :=
    holderOnWith_of_regularizedReducedAction_le (hα n) (hreg n) (hL n)
      (hR n) (hcompare n) (hA n)
  have hf : Equicontinuous (fun n ↦ (Icc a b).domRestrict (α n)) :=
    (equicontinuousOn_univ _).mp (equicontinuousOn_of_forall_holderOnWith
      (by norm_num : 0 < (1 / 2 : NNReal))
      (fun _ _ ↦ ⟨C, univ, univ_mem, fun n ↦ holderOnWith_univ.mpr (hmod n).holderWith⟩))
  obtain ⟨φ, hφ, γ, hγ, ha, hb, hlim⟩ :=
    hf.exists_tendstoUniformlyOn_Icc_subseq_of_fixed_endpoints hab isPreconnected_Icc hp hq
  exact ⟨φ, hφ, γ, hγ, ha, hb,
    HolderOnWith.of_tendsto (fun s hs ↦ hlim.tendsto_at hs)
      (Eventually.of_forall fun n ↦ hmod (φ n)), hlim⟩
end TauCeti.Manifold
