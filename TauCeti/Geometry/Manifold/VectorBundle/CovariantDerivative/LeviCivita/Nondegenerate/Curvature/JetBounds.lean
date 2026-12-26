/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.JetBounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.JetBounds
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Curvature derivative bounds in coordinates

Metric derivatives through order `q + 2` and a positive ellipticity constant bound the
coordinate derivatives through order `q` of the actual Levi-Civita curvature tensor.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 3–4.
* The Ricci-flow coordinate estimates in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open Bundle ContinuousLinearMap Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normed additive group of continuous bilinear maps. -/
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance

/-- The real normed space of continuous bilinear maps. -/
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

/-- The normed additive group of metric bilinear forms. -/
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- The real normed space of metric bilinear forms. -/
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- Combine the derivative and quadratic terms of curvature at a single point. -/
private theorem norm_iteratedFDeriv_curvature_expression_le
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {z : E} (j : ℕ) (hΓ : ContDiffAt ℝ (j + 1) Γ z)
    {C : ℝ}
    (hJets : ∀ i ≤ j + 1, ‖iteratedFDeriv ℝ i Γ z‖ ≤ C) (a c w : E) :
    ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ Γ y a c w - fderiv ℝ Γ y c a w +
      Γ y a (Γ y c w) - Γ y c (Γ y a w)) z‖ ≤
      (2 * C + 2 * (2 : ℝ) ^ j * C ^ 2) * ‖a‖ * ‖c‖ * ‖w‖ := by
  let D (u v : E) := fun y ↦ fderiv ℝ Γ y u v w
  let Q (u v : E) := fun y ↦ Γ y u (Γ y v w)
  have hΓj := hΓ.of_le (m := j) le_self_add
  have hD (u v : E) : ContDiffAt ℝ j (D u v) z :=
    ((hΓ.fderiv_right_succ.clm_apply contDiffAt_const).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
  have hQ (u v : E) : ContDiffAt ℝ j (Q u v) z :=
    (hΓj.clm_apply contDiffAt_const).clm_apply ((hΓj.clm_apply contDiffAt_const).clm_apply
      contDiffAt_const)
  have hDb (u v : E) : ‖iteratedFDeriv ℝ j (D u v) z‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖ :=
    (hΓ.norm_iteratedFDeriv_fderiv_apply_apply_apply_le u v w).trans (by
      gcongr
      exact hJets _ le_rfl)
  have hQb (u v : E) :
      ‖iteratedFDeriv ℝ j (Q u v) z‖ ≤ ((2 : ℝ) ^ j * C ^ 2) * ‖u‖ * ‖v‖ * ‖w‖ :=
    (hΓj.norm_iteratedFDeriv_bilinear_comp_apply_le hΓj
      (fun i hi ↦ hJets i (hi.trans j.le_succ)) (fun i hi ↦ hJets i (hi.trans j.le_succ))
      u v w).trans_eq (by ring)
  have hDsub : ContDiffAt ℝ j (D a c - D c a) z := (hD a c).sub (hD c a)
  have hDQ : ContDiffAt ℝ j ((D a c - D c a) + Q a c) z := hDsub.add (hQ a c)
  -- Use pointwise function operations so the derivative addition and subtraction laws apply.
  change ‖iteratedFDeriv ℝ j ((D a c - D c a) + Q a c - Q c a) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply hDQ (hQ c a),
    iteratedFDeriv_add_apply hDsub (hQ a c),
    iteratedFDeriv_sub_apply (hD a c) (hD c a)]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_)
  calc
    _ ≤ C * ‖a‖ * ‖c‖ * ‖w‖ + C * ‖c‖ * ‖a‖ * ‖w‖ +
        ((2 : ℝ) ^ j * C ^ 2) * ‖a‖ * ‖c‖ * ‖w‖ +
        ((2 : ℝ) ^ j * C ^ 2) * ‖c‖ * ‖a‖ * ‖w‖ :=
      add_le_add (add_le_add (add_le_add (hDb a c) (hDb c a)) (hQb a c)) (hQb c a)
    _ = _ := by ring

variable [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Translate the native manifold derivative in the curvature formula to the derivative of
the chart Christoffel map, with the order of the Christoffel arguments restored. -/
private theorem IsLeviCivitaConnection.mvfderiv_christoffelMap_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) (a c w : E) :
    let φ := extChartAt I x₀
    let e := trivializationAt E (TangentSpace I) x₀
    let x := φ.symm z
    mvfderiv I (christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)))
      x (e.symm x a) w c = fderiv ℝ (christoffelSecondKind (g.chartMetric x₀)) z a c w := by
  let φ := extChartAt I x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let x := φ.symm z
  let Γ := christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet))
  have hx : x ∈ φ.source := φ.map_target hz
  have hx' : x ∈ (chartAt H x₀).source := by simpa [φ] using hx
  have hbase : x ∈ e.baseSet := by simpa [e] using hx'
  have hφ : extChartAt I x₀ x = z := φ.right_inv hz
  have hd := congrArg (fun L ↦ L a) (TauCeti.fderivWithin_comp_extChartAt_symm
    (I := I) (f := Γ) x₀ hx)
  rw [I.range_eq_univ, fderivWithin_univ, hφ] at hd
  -- The chart chain rule composes with the tangent coordinate change before evaluating at a.
  change fderiv ℝ (Γ ∘ φ.symm) z a =
    mfderiv I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γ x (tangentCoordChange I x₀ x x a) at hd
  have heq : Γ ∘ φ.symm =ᶠ[𝓝 z] fun y ↦ (christoffelSecondKind (g.chartMetric x₀) y).flip :=
    eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hz)
      fun y hy ↦ hcov.christoffelMap_extChartAt_symm_eq (by simp) x₀ hy b
  rw [heq.fderiv_eq] at hd
  have hΓ := contDiffAt_christoffelSecondKind (n := ∞)
    ((g.contDiffOn_chartMetric x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz))
    (by simp) (g.nondegenerate_chartMetric hz)
  let flipMap := (flipₗᵢ ℝ E E E).toLinearIsometry.toContinuousLinearMap
  have hflip : ⇑flipMap = ContinuousLinearMap.flip := by
    simp only [flipMap, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, coe_flipₗᵢ]
  have hT : e.symm x a = tangentCoordChange I x₀ x x a := by
    rw [← e.symmL_apply (R := ℝ) hbase, TangentBundle.symmL_trivializationAt_eq_core hx',
      tangentBundleCore_coordChange_achart]
    rfl
  have hmv : mvfderiv I Γ x (e.symm x a) =
      fderiv ℝ (fun y ↦ (christoffelSecondKind (g.chartMetric x₀) y).flip) z a := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, hT]
    exact hd.symm
  -- Use the local chart, point and Christoffel map from the derivative comparison.
  change mvfderiv I Γ x (e.symm x a) w c = _
  have hcompose : (fun y ↦ (christoffelSecondKind (g.chartMetric x₀) y).flip) =
      flipMap ∘ christoffelSecondKind (g.chartMetric x₀) := by simp only [hflip, Function.comp_def]
  rw [hmv, hcompose, flipMap.fderiv_comp_left (hΓ.differentiableAt (by simp)), comp_apply]
  simp only [hflip, flip_apply]

variable [T2Space M]

/-- The tangent-trivialization coordinates of the curvature tensor are the usual
derivative and quadratic expressions in the second-kind Christoffel map of the metric. -/
private theorem IsLeviCivitaConnection.chart_curvatureTensor_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) (a c w : E) :
    letI := hcov.contMDiffCovariantDerivative (n := ∞) le_rfl (by simp)
    let x := (extChartAt I x₀).symm z
    let e := trivializationAt E (TangentSpace I) x₀
    let Γ := christoffelSecondKind (g.chartMetric x₀)
    e.continuousLinearMapAt ℝ x
      (cov.curvatureTensor x (e.symm x a) (e.symm x c) (e.symm x w)) =
      fderiv ℝ Γ z a c w - fderiv ℝ Γ z c a w + Γ z a (Γ z c w) - Γ z c (Γ z a w) := by
  let := hcov.contMDiffCovariantDerivative (n := ∞) le_rfl (by simp)
  let b := finBasis ℝ E
  let x := (extChartAt I x₀).symm z
  let e := trivializationAt E (TangentSpace I) x₀
  have hx := (extChartAt I x₀).map_target hz
  have hbase : x ∈ e.baseSet := by simpa [e, x] using hx
  have h := cov.curvatureTensor_symm_trivializationAt b x₀ hx a c w
  dsimp only at h ⊢
  rw [h, ← e.symmL_apply (R := ℝ) hbase, e.continuousLinearMapAt_symmL hbase,
    hcov.mvfderiv_christoffelMap_eq b x₀ hz a c w,
    hcov.mvfderiv_christoffelMap_eq b x₀ hz c a w,
    hcov.christoffelMap_extChartAt_symm_eq (by simp) x₀ hz b]
  rfl

/-- A positive ellipticity constant and bounds on the chart metric jets through order
`q + 2` bound every derivative through order `q` of the Levi-Civita curvature tensor
read in that chart. The constant is uniform in the metric, chart and evaluation point. -/
theorem exists_norm_iteratedFDeriv_leviCivita_curvatureTensor_le
    (q : ℕ) {a A : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (g : ContMDiffNondegenerateMetric (I := I) (M := M))
      (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
      (hcov : g.IsLeviCivitaConnection cov) (x₀ : M) {z : E},
      z ∈ (extChartAt I x₀).target →
      (∀ v, a * ‖v‖ ^ 2 ≤ g.chartMetric x₀ z v v) →
      (∀ j ≤ q + 2, ‖iteratedFDeriv ℝ j (g.chartMetric x₀) z‖ ≤ A) →
      ∀ j ≤ q, ∀ u v w : E,
        letI := hcov.contMDiffCovariantDerivative (n := ∞) le_rfl (by simp)
        let e := trivializationAt E (TangentSpace I) x₀
        ‖iteratedFDeriv ℝ j (fun y ↦
          let x := (extChartAt I x₀).symm y
          e.continuousLinearMapAt ℝ x
            (cov.curvatureTensor x (e.symm x u) (e.symm x v) (e.symm x w))) z‖ ≤
              C * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_christoffelSecondKind_opNorm_le
    (E := E) (q + 1) (A := A) ha
  refine ⟨2 * C + 2 * (2 : ℝ) ^ q * C ^ 2, by positivity, ?_⟩
  intro g cov hcov x₀ z hz hEll hJets j hj u v w
  let G := g.chartMetric x₀
  let U := (extChartAt I x₀).target
  have hU : IsOpen U := isOpen_extChartAt_target x₀
  have hG := (g.contDiffOn_chartMetric x₀).contDiffAt (hU.mem_nhds hz)
  have hΓ := contDiffAt_christoffelSecondKind (n := (j : ℕ∞ω) + 1) hG (by simp)
    (g.nondegenerate_chartMetric hz)
  let := hcov.contMDiffCovariantDerivative (n := ∞) le_rfl (by simp)
  let e := trivializationAt E (TangentSpace I) x₀
  let Γ := christoffelSecondKind G
  have heq : (fun y ↦
      let x := (extChartAt I x₀).symm y
      e.continuousLinearMapAt ℝ x (cov.curvatureTensor x (e.symm x u) (e.symm x v) (e.symm x w)))
      =ᶠ[𝓝 z] fun y ↦ fderiv ℝ Γ y u v w - fderiv ℝ Γ y v u w +
        Γ y u (Γ y v w) - Γ y v (Γ y u w) :=
    eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ hcov.chart_curvatureTensor_eq x₀ hy u v w
  dsimp only
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  refine (norm_iteratedFDeriv_curvature_expression_le j hΓ
    (fun i hi ↦ hbound G (hG.of_le (by exact_mod_cast le_top)) hEll hJets i
      (hi.trans (Nat.succ_le_succ hj))) u v w).trans ?_
  gcongr
  norm_num

end TauCeti.Manifold.ContMDiffNondegenerateMetric
