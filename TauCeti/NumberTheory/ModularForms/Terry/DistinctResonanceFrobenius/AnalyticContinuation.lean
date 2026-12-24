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
/-- Right application by a fixed vector, as a continuous linear map for the operator norm. -/
private def matrixMulVecRightCLM (c : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℂ] (Fin d → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun M => M *ᵥ c
      map_add' := fun M N => Matrix.add_mulVec M N c
      map_smul' := fun a M => Matrix.smul_mulVec a M c }
    ‖c‖ fun M => by
      change ‖M *ᵥ c‖ ≤ ‖c‖ * ‖M‖
      simpa only [mul_comm] using Matrix.linfty_opNorm_mulVec M c
/-- Apply a matrix-valued derivative to a fixed vector on the right. -/
theorem _root_.HasDerivAt.mulVec_const {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    {Y' : Matrix (Fin d) (Fin d) ℂ} {z : ℂ} (hY : HasDerivAt Y Y' z)
    (c : Fin d → ℂ) :
    FinHasDerivAt (fun w => Y w *ᵥ c) (Y' *ᵥ c) z := by
  have h := (matrixMulVecRightCLM c).hasFDerivAt.comp_hasDerivAt z hY
  change FinHasDerivAt (fun w => Y w *ᵥ c) (Y' *ᵥ c) z at h
  exact h
/-- Project a matrix-valued derivative to one fixed column. -/
theorem _root_.HasDerivAt.matrixColumn {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    {Y' : Matrix (Fin d) (Fin d) ℂ} {z : ℂ} (hY : HasDerivAt Y Y' z) (j : Fin d) :
    FinHasDerivAt (fun w i => Y w i j) (fun i => Y' i j) z := by
  change FinHasDerivAt (fun w => (Y w).col j) (Y'.col j) z
  simpa only [Matrix.mulVec_single_one] using HasDerivAt.mulVec_const hY (Pi.single j 1)
/-- Read one entry of an operator-norm analytic matrix curve. -/
private theorem analyticAt_matrixEntry {B : ℂ → Matrix (Fin d) (Fin d) ℂ} {z : ℂ}
    (hB : AnalyticAt ℂ B z) (i j : Fin d) : AnalyticAt ℂ (fun w => B w i j) z := by
  have hp := ((Matrix.ofContinuousLinearEquiv ℂ).symm.analyticAt _).comp hB
  simp only [Function.comp_def, Matrix.coe_ofContinuousLinearEquiv_symm] at hp
  simpa only [Matrix.of_symm_apply] using
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp i) j
/-- Assemble an operator-norm analytic matrix curve from all of its entries. -/
private theorem analyticAt_matrix_of_entries {B : ℂ → Matrix (Fin d) (Fin d) ℂ} {z : ℂ}
    (hB : ∀ i j, AnalyticAt ℂ (fun w => B w i j) z) : AnalyticAt ℂ B z := by
  have hp : AnalyticAt ℂ (fun w i j => B w i j) z :=
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => hB i j
  have ho := ((Matrix.ofContinuousLinearEquiv ℂ).analyticAt _).comp hp
  simp only [Function.comp_def, Matrix.coe_ofContinuousLinearEquiv] at ho
  exact ho.congr (Filter.Eventually.of_forall fun x => by ext; rfl)
/-- Matrix multiplication is analytic entrywise, independently of the chosen finite matrix norm. -/
private theorem analyticAt_matrix_mul {B C : ℂ → Matrix (Fin d) (Fin d) ℂ} {z : ℂ}
    (hB : AnalyticAt ℂ B z) (hC : AnalyticAt ℂ C z) :
    AnalyticAt ℂ (fun w => B w * C w) z := by
  apply analyticAt_matrix_of_entries; intro i j
  have hs : ∀ s : Finset (Fin d), AnalyticAt ℂ
      (fun w => ∑ k ∈ s, B w i k * C w k j) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact analyticAt_const
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact ((analyticAt_matrixEntry hB i k).mul
        (analyticAt_matrixEntry hC k j)).add ih
  simpa [Matrix.mul_apply] using hs Finset.univ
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
/-- Each fixed column eventually solves the associated vector system. -/
theorem IsMatrixSolutionGerm.eventually_hasDerivAt_column
    {a : ℂ} {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : IsMatrixSolutionGerm A U a Y) (j : Fin d) :
    ∀ᶠ z in nhds a,
      FinHasDerivAt (fun w i => Y w i j) (A z *ᵥ fun i => Y z i j) z := by
  filter_upwards [hY.eventually_hasDerivAt] with z hz
  have hcol := HasDerivAt.matrixColumn hz j
  change FinHasDerivAt (fun w => (Y w).col j) (A z *ᵥ (Y z).col j) z
  rw [← Matrix.col_mul_eq_mulVec_col]
  exact hcol
/-- Local uniqueness for analytic matrix-system solution germs with the same value.  The proof
uses one common small ball and applies vector Grönwall uniqueness to every matrix column. -/
theorem IsMatrixSolutionGerm.eventuallyEq_of_eq
    (hUo : IsOpen U) (hA : AnalyticOnNhd ℂ A U)
    {a : ℂ} {Y Z : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : IsMatrixSolutionGerm A U a Y) (hZ : IsMatrixSolutionGerm A U a Z)
    (hYZ : Y a = Z a) : Y =ᶠ[nhds a] Z := by
  have hevent : ∀ᶠ z in nhds a,
      HasDerivAt Y (A z * Y z) z ∧
      HasDerivAt Z (A z * Z z) z ∧ z ∈ U :=
    hY.eventually_hasDerivAt.and (hZ.eventually_hasDerivAt.and (hUo.mem_nhds hY.mem))
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.mp hevent
  have hAcont : ∀ i k : Fin d,
      ContinuousOn (fun z => A z i k) (Metric.eball a r) := by
    intro i k z hz
    exact (analyticAt_matrixEntry (hA z (hball hz).2.2) i k).continuousAt.continuousWithinAt
  have hcol (j : Fin d) :
      Set.EqOn (fun z i => Y z i j) (fun z i => Z z i j) (Metric.eball a r) := by
    apply Metric.isOpen_eball.eqOn_of_hasDerivAt_clm_apply (convex_eball a r).isPreconnected
      (Matrix.continuousOn_mulVecCLM hAcont)
    · intro z hz
      have hcol := HasDerivAt.matrixColumn (hball hz).1 j
      change FinHasDerivAt (fun w => (Y w).col j) ((A z * Y z).col j) z at hcol
      rw [Matrix.col_mul_eq_mulVec_col] at hcol
      change FinHasDerivAt (fun w i => Y w i j) (A z *ᵥ fun i => Y z i j) z at hcol
      simpa only [FinHasDerivAt, Matrix.mulVecCLM_apply] using hcol
    · intro z hz
      have hcol := HasDerivAt.matrixColumn (hball hz).2.1 j
      change FinHasDerivAt (fun w => (Z w).col j) ((A z * Z z).col j) z at hcol
      rw [Matrix.col_mul_eq_mulVec_col] at hcol
      change FinHasDerivAt (fun w i => Z w i j) (A z *ᵥ fun i => Z z i j) z at hcol
      simpa only [FinHasDerivAt, Matrix.mulVecCLM_apply] using hcol
    · exact Metric.mem_eball_self hr
    · funext i
      exact congrFun (congrFun hYZ i) j
  have hmatrix : Set.EqOn Y Z (Metric.eball a r) := by
    intro z hz
    ext i j
    exact congrFun (hcol j hz) i
  filter_upwards [EMetric.mem_nhds_iff.mpr ⟨r, hr, fun _ h => h⟩] with z hz
  exact hmatrix hz
/-- Initial-value existence on an exact ball, constructed from the convergent propagator series. -/
theorem exists_matrix_solution_on_ball {a : ℂ} {r : ℝ}
    (hAdiff : DifferentiableOn ℂ A (Metric.ball a r))
    (V : Matrix (Fin d) (Fin d) ℂ) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y (Metric.ball a r) ∧
      (∀ z ∈ Metric.ball a r, HasDerivAt Y (A z * Y z) z) ∧ Y a = V := by
  have hentry (i j : Fin d) :
      DifferentiableOn ℂ (fun z => A z i j) (Metric.ball a r) := by
    intro z hz
    exact differentiableAt_pi.1 (differentiableAt_pi.1
      ((hAdiff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)) i) j
      |>.differentiableWithinAt
  have hcolumn (j : Fin d) : ∃ y : ℂ → Fin d → ℂ,
      AnalyticOnNhd ℂ y (Metric.ball a r) ∧
      (∀ z ∈ Metric.ball a r, HasDerivAt y (A z *ᵥ y z) z) ∧
      y a = fun i => V i j :=
    let ⟨y, hyan, hyode, hybase, _⟩ :=
      exists_analyticOnNhd_ball_hasDerivAt_mulVec hentry (fun i => V i j)
    ⟨y, hyan, hyode, hybase⟩
  choose y hyan hyode hybase using hcolumn
  let Y : ℂ → Matrix (Fin d) (Fin d) ℂ := fun z i j => y j z i
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro z hz
    apply analyticAt_matrix_of_entries; intro i j
    exact analyticAt_pi_iff.1 (hyan j z hz) i
  · intro z hz
    have hp : HasDerivAt (fun w i j => y j w i)
        (fun i j => (A z * Y z) i j) z := hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
      change HasDerivAt (fun w => y j w i) ((fun k => A z i k) ⬝ᵥ y j z) z
      exact hasDerivAt_pi.1 (hyode j z hz) i
    have ho := (Matrix.ofContinuousLinearEquiv ℂ).hasFDerivAt.comp_hasDerivAt z hp
    simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      Matrix.coe_ofContinuousLinearEquiv] at ho
    convert ho using 1 <;> ext <;> rfl
  · ext i j
    exact congrFun (hybase j) i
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
/-- Geometry used in path subdivision: the half-radius ball stays in the original ball. -/
theorem ball_half_subset_of_mem_quarter_ball {x c : ℂ} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball c (r / 4)) :
    Metric.ball x (r / 2) ⊆ Metric.ball c r := by
  intro z hz
  rw [Metric.mem_ball] at hx hz ⊢
  calc
    dist z c ≤ dist z x + dist x c := dist_triangle _ _ _
    _ < r / 2 + r / 4 := add_lt_add hz hx
    _ < r := by linarith
/-- Two points in one quarter-radius chart are less than a half-radius apart. -/
theorem dist_lt_half_of_mem_quarter_ball {x y c : ℂ} {r : ℝ}
    (hx : x ∈ Metric.ball c (r / 4)) (hy : y ∈ Metric.ball c (r / 4)) :
    dist x y < r / 2 := by
  rw [Metric.mem_ball] at hx hy
  calc
    dist x y ≤ dist x c + dist c y := dist_triangle _ _ _
    _ = dist x c + dist y c := by rw [dist_comm c y]
    _ < r / 4 + r / 4 := add_lt_add hx hy
    _ = r / 2 := by ring
/-- Extend a continuation across one interval once a single local matrix solution covers that
interval. -/
private theorem matrixContinuationStep {γ : unitInterval → ℂ} (hγ : Continuous γ)
    {a b : unitInterval} (hab : a ≤ b) {F : unitInterval → ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hF : IsAnalyticContinuationAlong F γ (Set.Iic a))
    (hsol : ∀ t ≤ a, IsMatrixSolutionGerm A U (γ t) (F t))
    {g : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hg : ∀ t ∈ Set.Icc a b, IsMatrixSolutionGerm A U (γ t) g)
    (hga : g =ᶠ[nhds (γ a)] F a) :
    ∃ G : unitInterval → ℂ → Matrix (Fin d) (Fin d) ℂ,
      IsAnalyticContinuationAlong G γ (Set.Iic b) ∧
      (∀ t ≤ b, IsMatrixSolutionGerm A U (γ t) (G t)) ∧ G 0 = F 0 := by
  let G : unitInterval → ℂ → Matrix (Fin d) (Fin d) ℂ := fun t => if t ≤ a then F t else g
  have hleft : IsAnalyticContinuationAlong G γ (Set.Iic a) :=
    hF.congr fun t ht => by simp [G, Set.mem_Iic.mp ht]
  have hright : IsAnalyticContinuationAlong G γ (Set.Icc a b) := by
    apply (IsAnalyticContinuationAlong.const hγ.continuousOn
      (fun t ht => (hg t ht).analyticAt)).congr
    intro t ht
    by_cases hta : t ≤ a
    · have hta' : t = a := le_antisymm hta ht.1
      subst t
      simpa only [G, ite_eq_left le_rfl] using hga.symm
    · simp [G, hta]
  refine ⟨G, ?_, ?_, by simp [G]⟩
  · simpa only [Set.Iic_union_Icc_eq_Iic hab] using
      hleft.union hright isClosed_Iic isClosed_Icc
  · intro t ht
    dsimp only [G]
    split_ifs with hta
    · exact hsol t hta
    · exact hg t ⟨le_of_not_ge hta, ht⟩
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
      ∀ t, IsMatrixSolutionGerm A U (γ t) (F t) := by
  choose r hr hball using fun t => Metric.isOpen_iff.mp hUo (γ t) (hγU t)
  obtain ⟨t, ht0, htmono, ⟨m, hm⟩, htsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => Metric.isOpen_ball.preimage hγ)
      (fun u _ => Set.mem_iUnion.mpr
        ⟨u, Metric.mem_ball_self (by linarith [hr u] : 0 < r u / 4)⟩)
  have hind : ∀ k, ∃ F : unitInterval → ℂ → Matrix (Fin d) (Fin d) ℂ,
      IsAnalyticContinuationAlong F γ (Set.Iic (t k)) ∧
      (∀ u ≤ t k, IsMatrixSolutionGerm A U (γ u) (F u)) ∧
      F 0 =ᶠ[nhds (γ 0)] Y := by
    intro k
    induction k with
    | zero =>
      rw [ht0]
      have hlocal : ∀ u ≤ (0 : unitInterval), IsMatrixSolutionGerm A U (γ u) Y := by
        intro u hu
        obtain rfl : u = 0 := le_antisymm hu unitInterval.nonneg'
        exact hY
      exact ⟨fun _ => Y, IsAnalyticContinuationAlong.const hγ.continuousOn
        (fun u hu => (hlocal u hu).analyticAt), hlocal, .rfl⟩
    | succ k ih =>
      obtain ⟨F, hF, hsol, hF0⟩ := ih
      obtain ⟨i, hi⟩ := htsub k
      have hak := hi ⟨le_rfl, htmono k.le_succ⟩
      have hhalf : Metric.ball (γ (t k)) (r i / 2) ⊆ U :=
        (ball_half_subset_of_mem_quarter_ball (hr i) hak).trans (hball i)
      have hAdiff : DifferentiableOn ℂ A (Metric.ball (γ (t k)) (r i / 2)) :=
        fun z hz => (hA z (hhalf hz)).differentiableAt.differentiableWithinAt
      obtain ⟨g, hgan, hgode, hgbase⟩ :=
        exists_matrix_solution_on_ball hAdiff (F (t k) (γ (t k)))
      have hgerm : ∀ u ∈ Set.Icc (t k) (t (k + 1)),
          IsMatrixSolutionGerm A U (γ u) g := by
        intro u hu
        have hu_chart := hi hu
        have hu_half : γ u ∈ Metric.ball (γ (t k)) (r i / 2) := by
          rw [Metric.mem_ball]
          exact dist_lt_half_of_mem_quarter_ball hu_chart hak
        exact (isMatrixSolutionGerm_of_hasDerivAt Metric.isOpen_ball hgan hgode hu_half).mono
          hhalf
      have hga : g =ᶠ[nhds (γ (t k))] F (t k) := by
        apply (hgerm (t k) ⟨le_rfl, htmono k.le_succ⟩).eventuallyEq_of_eq hUo hA
          (hsol (t k) le_rfl)
        exact hgbase
      obtain ⟨G, hG, hGsol, hG0⟩ := matrixContinuationStep hγ (htmono k.le_succ)
        hF hsol hgerm hga
      exact ⟨G, hG, hGsol, hG0 ▸ hF0⟩
  obtain ⟨F, hF, hsol, hF0⟩ := hind m
  rw [hm m le_rfl] at hF hsol
  have hIic : Set.Iic (1 : unitInterval) = Set.univ :=
    Set.eq_univ_of_forall fun _ => unitInterval.le_one'
  rw [hIic] at hF
  exact ⟨F, hF, hF0, fun u => hsol u unitInterval.le_one'⟩
/-- Every matrix-system solution germ continues inside its analytic coefficient domain. -/
theorem IsMatrixSolutionGerm.continuesInside
    (hUo : IsOpen U) (hA : AnalyticOnNhd ℂ A U)
    {a : ℂ} {Y : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY : IsMatrixSolutionGerm A U a Y) : ContinuesInside Y U a := by
  apply ContinuesInside.of_forall
  intro γ hγ hγU hγ0
  obtain ⟨F, hF, hF0, -⟩ :=
    (hγ0 ▸ hY).exists_isAnalyticContinuationAlong hUo hA hγ hγU
  exact continuesAlong_iff_exists.mpr ⟨F, hF, hF0⟩
/-- Assemble a global solution from an already established continuation property. -/
theorem IsMatrixSolutionGerm.exists_global_of_continuesInside
    {a : ℂ} {Y₀ : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hA : AnalyticOnNhd ℂ A U)
    (hY₀ : IsMatrixSolutionGerm A U a Y₀) (H : ContinuesInside Y₀ U a) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y U ∧
      (∀ z ∈ U, iteratedDeriv 1 Y z = A z * Y z) ∧
      Y =ᶠ[nhds a] Y₀ := by
  obtain ⟨Y, hYan, hYY₀⟩ := H.exists_analyticOnNhd hUo hUc hY₀.mem
  have hYbase : IsMatrixSolutionGerm A U a Y := hY₀.congr hYY₀.symm
  let residual : ℂ → Matrix (Fin d) (Fin d) ℂ := fun z =>
    iteratedDeriv 1 Y z - A z * Y z
  have hresidual : AnalyticOnNhd ℂ residual U := by
    intro z hz
    have hd : AnalyticAt ℂ (iteratedDeriv 1 Y) z := by
      simpa only [iteratedDeriv_eq_iterate] using (hYan z hz).iterated_deriv 1
    change AnalyticAt ℂ (fun w => iteratedDeriv 1 Y w - A w * Y w) z
    exact hd.sub (analyticAt_matrix_mul (hA z hz) (hYan z hz))
  have hzero : Set.EqOn residual 0 U :=
    hresidual.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hUc.isPathConnected.isConnected.isPreconnected hY₀.mem hYbase.residual
  refine ⟨Y, hYan, fun z hz => ?_, hYY₀⟩
  exact sub_eq_zero.mp (hzero hz)
/-- Global analytic matrix solution on a simply connected domain, constructed only from an
analytic coefficient matrix and one local solution germ. -/
theorem IsMatrixSolutionGerm.exists_global
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hA : AnalyticOnNhd ℂ A U)
    {a : ℂ} {Y₀ : ℂ → Matrix (Fin d) (Fin d) ℂ}
    (hY₀ : IsMatrixSolutionGerm A U a Y₀) :
    ∃ Y : ℂ → Matrix (Fin d) (Fin d) ℂ,
      AnalyticOnNhd ℂ Y U ∧
      (∀ z ∈ U, iteratedDeriv 1 Y z = A z * Y z) ∧
      Y =ᶠ[nhds a] Y₀ :=
  hY₀.exists_global_of_continuesInside hUo hUc hA
    (hY₀.continuesInside hUo hA)
/-- Analytic continuation preserves the matrix differential equation.  This is the vector-valued
counterpart of the scalar continuation lemma used by `LinearEquation`: the residual itself is
analytically continued, so its zero germ propagates across a preconnected parameter set. -/
theorem IsAnalyticContinuationAlong.isMatrixSolutionGerm
    {X : Type*} [TopologicalSpace X] {F : X → ℂ → Matrix (Fin d) (Fin d) ℂ}
    {γ : X → ℂ} {s : Set X}
    (hF : IsAnalyticContinuationAlong F γ s) (hs : IsPreconnected s)
    (hγU : Set.MapsTo γ s U) (hA : AnalyticOnNhd ℂ A U)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s)
    (hsol : IsMatrixSolutionGerm A U (γ a) (F a)) :
    IsMatrixSolutionGerm A U (γ b) (F b) := by
  let residual : X → ℂ → Matrix (Fin d) (Fin d) ℂ := fun t z =>
    iteratedDeriv 1 (F t) z - A z * F t z
  have hderiv (t : X) (ht : t ∈ s) :
      AnalyticAt ℂ (iteratedDeriv 1 (F t)) (γ t) := by
    simpa only [iteratedDeriv_eq_iterate] using (hF.analyticAt t ht).iterated_deriv 1
  have hresidual : IsAnalyticContinuationAlong residual γ s := by
    refine ⟨hF.continuousOn, ?_, ?_⟩
    · intro t ht
      exact (hderiv t ht).sub (analyticAt_matrix_mul (hA _ (hγU ht)) (hF.analyticAt t ht))
    · intro t ht
      filter_upwards [hF.locallyEq t ht] with u hu
      filter_upwards [hu.eventuallyEq_nhds] with z hz
      simp only [residual, hz.iteratedDeriv_eq, hz.eq_of_nhds]
  have hzero : residual b =ᶠ[nhds (γ b)] 0 :=
    hresidual.eventuallyEq
      (IsAnalyticContinuationAlong.const hF.continuousOn fun _ _ => analyticAt_const)
      hs ha hb hsol.residual
  exact ⟨hγU hb, hF.analyticAt b hb, hzero⟩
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
end SystemContinuation
end DistinctResonanceFrobenius
end TauCeti
