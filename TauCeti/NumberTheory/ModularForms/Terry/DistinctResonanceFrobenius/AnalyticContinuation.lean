/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.ODE.Complex.System
public import TauCeti.Analysis.ODE.Gronwall.Uniqueness
public import TauCeti.Analysis.Complex.Conformal.GlobalBranch
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import TauCeti.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
/-!
# Analytic continuation for complex matrix systems

This file develops local existence, uniqueness, continuation along paths, and globalization on a
simply connected coefficient domain for analytic finite-dimensional complex matrix systems.
These results supply the analytic-continuation layer used by the distinct-resonance construction.
-/
public noncomputable section
open Complex Matrix
open scoped Matrix Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
namespace TauCeti
namespace DistinctResonanceFrobenius
/-! ## Analytic continuation of matrix-system solution germs -/
section SystemContinuation
variable {d : ℕ} {U : Set ℂ} {A : ℂ → Matrix (Fin d) (Fin d) ℂ}
/-- Derivative into the standard norm topology on a finite complex vector. -/
abbrev FinHasDerivAt (f : ℂ → Fin d → ℂ) (f' : Fin d → ℂ) (z : ℂ) : Prop :=
  @HasDerivAt ℂ _ (Fin d → ℂ) Pi.normedAddCommGroup.toAddCommGroup
    Pi.normedSpace.toModule
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f f' z
/-- A local analytic matrix solution, expressed by vanishing of the first-derivative residual.
This germ formulation is stable under analytic continuation. -/
structure IsMatrixSolutionGerm (A : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (U : Set ℂ) (a : ℂ) (Y : ℂ → Matrix (Fin d) (Fin d) ℂ) : Prop where
  mem : a ∈ U
  analyticAt : AnalyticAt ℂ Y a
  residual :
    (fun z => iteratedDeriv 1 Y z - A z * Y z) =ᶠ[nhds a] 0
/-- Enlarge the recorded coefficient domain of a solution germ. -/
theorem IsMatrixSolutionGerm.mono {V : Set ℂ} {a : ℂ}
    {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : IsMatrixSolutionGerm A U a Y) (hUV : U ⊆ V) :
    IsMatrixSolutionGerm A V a Y :=
  ⟨hUV hY.mem, hY.analyticAt, hY.residual⟩
/-- The solution-germ predicate depends only on the germ of the matrix function. -/
theorem IsMatrixSolutionGerm.congr {a : ℂ} {Y Z : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : IsMatrixSolutionGerm A U a Y) (hYZ : Y =ᶠ[nhds a] Z) :
    IsMatrixSolutionGerm A U a Z := by
  refine ⟨hY.mem, hY.analyticAt.congr hYZ, ?_⟩
  filter_upwards [hY.residual, hYZ, hYZ.eventuallyEq_nhds] with z hz hvalue hlocal
  simpa only [hlocal.iteratedDeriv_eq 1, ← hvalue] using hz
/-- Apply a matrix-valued derivative to a fixed vector on the right. -/
theorem _root_.HasDerivAt.mulVec_const {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    {Y' : Matrix (Fin d) (Fin d) ℂ} {z : ℂ} (hY : HasDerivAt Y Y' z)
    (c : Fin d → ℂ) :
    FinHasDerivAt (fun w => Y w *ᵥ c) (Y' *ᵥ c) z := by
  let L := (Matrix.isBoundedBilinearMap_mulVec (𝕜 := ℂ) (α := ℂ)
    (m := Fin d) (n := Fin d)).toContinuousLinearMap.flip c
  exact L.hasFDerivAt.comp_hasDerivAt z hY

/-- Project a matrix-valued derivative to one fixed column. -/
theorem _root_.HasDerivAt.matrixColumn {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    {Y' : Matrix (Fin d) (Fin d) ℂ} {z : ℂ} (hY : HasDerivAt Y Y' z) (j : Fin d) :
    FinHasDerivAt (fun w i => Y w i j) (fun i => Y' i j) z := by
  change FinHasDerivAt (fun w => (Y w).col j) (Y'.col j) z
  simpa only [Matrix.mulVec_single_one] using HasDerivAt.mulVec_const hY (Pi.single j 1)
/-- The residual formulation gives the actual differential equation eventually near the germ
point. -/
theorem IsMatrixSolutionGerm.eventually_hasDerivAt
    {a : ℂ} {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : IsMatrixSolutionGerm A U a Y) :
    ∀ᶠ z in nhds a, HasDerivAt Y (A z * Y z) z := by
  filter_upwards [hY.analyticAt.eventually_analyticAt, hY.residual] with z hYan hz
  have hd := hYan.differentiableAt.hasDerivAt
  convert hd using 1
  simpa [iteratedDeriv_eq_iterate] using (sub_eq_zero.mp hz).symm
/-- Local uniqueness for analytic matrix-system solution germs with the same initial value. -/
theorem IsMatrixSolutionGerm.eventuallyEq_of_eq
    (hUo : IsOpen U) (hA : AnalyticOnNhd ℂ A U)
    {a : ℂ} {Y Z : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : IsMatrixSolutionGerm A U a Y) (hZ : IsMatrixSolutionGerm A U a Z)
    (hYZ : Y a = Z a) : Y =ᶠ[nhds a] Z := by
  have hevent : ∀ᶠ z in nhds a,
      HasDerivAt Y (A z * Y z) z ∧ HasDerivAt Z (A z * Z z) z ∧ z ∈ U :=
    hY.eventually_hasDerivAt.and (hZ.eventually_hasDerivAt.and (hUo.mem_nhds hY.mem))
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.mp hevent
  let L : ℂ → Matrix (Fin d) (Fin d) ℂ →L[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    ContinuousLinearMap.mul ℂ _ ∘ A
  have hL : ContinuousOn L (Metric.eball a r) :=
    (ContinuousLinearMap.mul ℂ _).continuous.comp_continuousOn
      (hA.continuousOn.mono fun _ hz ↦ (hball hz).2.2)
  have hEq : Set.EqOn Y Z (Metric.eball a r) :=
    Metric.isOpen_eball.eqOn_of_hasDerivAt_clm_apply (convex_eball a r).isPreconnected hL
      (fun z hz ↦ (hball hz).1) (fun z hz ↦ (hball hz).2.1)
      (Metric.mem_eball_self hr) hYZ
  filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr)] with z hz
  exact hEq hz

/-- Initial-value existence on an exact ball, constructed from the convergent propagator series. -/
theorem exists_matrix_solution_on_ball {a : ℂ} {r : ℝ}
    (hAdiff : DifferentiableOn ℂ A (Metric.ball a r))
    (V : Matrix (Fin d) (Fin d) ℂ) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y (Metric.ball a r) ∧
      (∀ z ∈ Metric.ball a r, HasDerivAt Y (A z * Y z) z) ∧ Y a = V := by
  refine ⟨fun z ↦ propagatorSeries A a z * V, ?_, ?_, by simp⟩
  · intro z hz
    exact (analyticOnNhd_propagatorSeries_ball hAdiff z hz).mul analyticAt_const
  · intro z hz
    simpa only [Matrix.mul_assoc] using
      (hasDerivAt_propagatorSeries_of_mem_ball hAdiff hz).mul_const V

/-- An analytic solution on an open set determines a solution germ at each point. -/
theorem isMatrixSolutionGerm_of_hasDerivAt
    (hUo : IsOpen U) {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hYan : AnalyticOnNhd ℂ Y U)
    (hY : ∀ z ∈ U, HasDerivAt Y (A z * Y z) z) {a : ℂ} (ha : a ∈ U) :
    IsMatrixSolutionGerm A U a Y := by
  refine ⟨ha, hYan a ha, ?_⟩
  filter_upwards [hUo.mem_nhds ha] with z hz
  have hd := (hY z hz).deriv
  rw [iteratedDeriv_one]
  exact sub_eq_zero.mpr hd
/-- Near every point of the analytic coefficient domain, all matrix-system solution germs extend
to a common disc.  This is the local input of both the path continuation and the globalization
below. -/
private theorem exists_nhds_forall_exists_isMatrixSolutionGerm
    (hUo : IsOpen U) (hA : AnalyticOnNhd ℂ A U) {z : ℂ} (hz : z ∈ U) :
    ∃ V ∈ nhds z, ∀ w ∈ V, ∀ f, IsMatrixSolutionGerm A U w f →
      ∃ g, g =ᶠ[nhds w] f ∧ ∀ w' ∈ V, IsMatrixSolutionGerm A U w' g := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hz
  refine ⟨Metric.ball z (r / 3), Metric.ball_mem_nhds z (by positivity), ?_⟩
  intro w hw f hf
  have hw' := Metric.mem_ball.mp hw
  have hsmall : Metric.ball w (2 * r / 3) ⊆ U := by
    refine (Metric.ball_subset_ball' ?_).trans hball
    linarith
  have hcover : Metric.ball z (r / 3) ⊆ Metric.ball w (2 * r / 3) := by
    intro v hv
    rw [Metric.mem_ball] at hv ⊢
    linarith [dist_triangle v z w, dist_comm z w]
  have hAdiff : DifferentiableOn ℂ A (Metric.ball w (2 * r / 3)) :=
    fun v hv ↦ (hA v (hsmall hv)).differentiableAt.differentiableWithinAt
  obtain ⟨g, hgan, hgode, hgf⟩ := exists_matrix_solution_on_ball hAdiff (f w)
  have hg (v) (hv : v ∈ Metric.ball w (2 * r / 3)) : IsMatrixSolutionGerm A U v g :=
    (isMatrixSolutionGerm_of_hasDerivAt Metric.isOpen_ball hgan hgode hv).mono hsmall
  exact ⟨g, (hg w (hcover hw)).eventuallyEq_of_eq hUo hA hf hgf, fun v hv ↦ hg v (hcover hv)⟩

/-- A local matrix-system solution continues along every path in the analytic coefficient domain,
remaining a solution germ throughout the path. -/
theorem IsMatrixSolutionGerm.exists_isAnalyticContinuationAlong
    (hUo : IsOpen U) (hA : AnalyticOnNhd ℂ A U)
    {γ : unitInterval → ℂ} {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : IsMatrixSolutionGerm A U (γ 0) Y)
    (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ U) :
    ∃ F : unitInterval → ℂ → Matrix (Fin d) (Fin d) ℂ,
      IsAnalyticContinuationAlong F γ Set.univ ∧
      F 0 =ᶠ[nhds (γ 0)] Y ∧
      ∀ t, IsMatrixSolutionGerm A U (γ t) (F t) :=
  exists_isAnalyticContinuationAlong_of_forall_exists_nhds
    (P := IsMatrixSolutionGerm A U) (U := U) (fun _ _ h ↦ h.analyticAt)
    (fun _ ↦ exists_nhds_forall_exists_isMatrixSolutionGerm hUo hA) hγ hγU hY
/-- Global analytic matrix solution on a simply connected domain, constructed only from an
analytic coefficient matrix and one local solution germ.  This instantiates the landed global
branch theorem at the solution-germ predicate. -/
theorem IsMatrixSolutionGerm.exists_global
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hA : AnalyticOnNhd ℂ A U)
    {a : ℂ} {Y₀ : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY₀ : IsMatrixSolutionGerm A U a Y₀) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y U ∧
      (∀ z ∈ U, iteratedDeriv 1 Y z = A z * Y z) ∧
      Y =ᶠ[nhds a] Y₀ := by
  obtain ⟨Y, hY, hYY₀, hP⟩ := exists_analyticOnNhd_of_forall_exists_nhds
    (P := IsMatrixSolutionGerm A U) hUo hUc (fun _ _ h ↦ h.analyticAt)
    (fun _ _ _ h hf ↦ hf.congr h)
    (fun _ ↦ exists_nhds_forall_exists_isMatrixSolutionGerm hUo hA) hY₀.mem hY₀
  refine ⟨Y, hY, fun z hz ↦ sub_eq_zero.mp ?_, hYY₀⟩
  simpa using (hP z hz).residual.self_of_nhds
/-- Local initial-value existence for matrix-valued systems.  This is the analytic input used at
each step of path continuation. -/
theorem exists_local_matrix_solution
    (hUo : IsOpen U) (hA : AnalyticOnNhd ℂ A U) {a : ℂ} (ha : a ∈ U)
    (V : Matrix (Fin d) (Fin d) ℂ) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ U ∧
      ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
        AnalyticOnNhd ℂ Y (Metric.ball a r) ∧
        (∀ z ∈ Metric.ball a r, HasDerivAt Y (A z * Y z) z) ∧
        Y a = V := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo a ha
  have hAdiff : DifferentiableOn ℂ A (Metric.ball a r) :=
    fun z hz => (hA z (hrU hz)).differentiableAt.differentiableWithinAt
  exact ⟨r, hr, hrU, exists_matrix_solution_on_ball hAdiff V⟩
/-- **Unique constant coordinates.** On an open preconnected set with continuous coefficient
entries, a matrix solution that is nonsingular at one point of the set represents every vector
solution by a unique constant coordinate vector.  This is the single uniqueness argument behind
the coordinate theorems of this development. -/
theorem exists_unique_mulVec_coordinates
    (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hA : ∀ i j, ContinuousOn (fun z => A z i j) U)
    {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : ∀ z ∈ U, HasDerivAt Y (A z * Y z) z)
    {a : ℂ} (ha : a ∈ U) (hdet : IsUnit (Y a).det)
    (y : ℂ → Fin d → ℂ) (hy : ∀ z ∈ U, HasDerivAt y (A z *ᵥ y z) z) :
    ∃! c : Fin d → ℂ, ∀ z ∈ U, y z = Y z *ᵥ c := by
  set c : Fin d → ℂ := (Y a)⁻¹ *ᵥ y a
  have hbase : y a = Y a *ᵥ c :=
    (Matrix.mulVec_nonsing_inv_mulVec hdet (y a)).symm
  have hcomb : ∀ z ∈ U, HasDerivAt (fun w => Y w *ᵥ c) (A z *ᵥ (Y z *ᵥ c)) z := by
    intro z hz
    simpa only [Matrix.mulVec_mulVec] using HasDerivAt.mulVec_const (d := d) (hY z hz) c
  have heq : Set.EqOn y (fun z => Y z *ᵥ c) U :=
    hUo.eqOn_of_hasDerivAt_mulVec hUc hA hy hcomb ha hbase
  refine ⟨c, fun z hz => heq hz, fun c' hc' => ?_⟩
  exact (Matrix.mulVec_injective_of_det_ne_zero (isUnit_iff_ne_zero.mp hdet)
    ((heq ha).symm.trans (hc' a ha))).symm
end SystemContinuation
end DistinctResonanceFrobenius
end TauCeti
