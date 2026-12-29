/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet.Regularity
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Reduced phase at backward square time

The metric and scalar curvature in a fixed spatial chart at backward square time.
Joint continuity of each family in time and space gives continuity of its chart expression
after the square-time substitution. On compact chart regions, metric continuity also gives
uniform upper and lower quadratic bounds.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The native moving metric read in a spatial chart at backward square time. -/
def squareTimeChartMetric
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (g (T - z.1 ^ 2)).toNondegenerateMetric.chartMetric x z.2

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of the square-time metric coefficients in the chosen spatial chart. -/
theorem squareTimeChartMetric_apply
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) :
    squareTimeChartMetric g T x z =
      (g (T - z.1 ^ 2)).toNondegenerateMetric.chartMetric x z.2 :=
  (rfl)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Jointly continuous metric coefficients remain continuous in a spatial chart after the
square-time substitution. -/
theorem continuousOn_squareTimeChartMetric
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T b : ℝ} (p : M) (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ContinuousOn (squareTimeChartMetric g T p) (Icc (-b) b ×ˢ (extChartAt I p).target) := by
  have htime := Real.mapsTo_sub_sq_Icc_neg_self (T := T) (b := b)
  have hcont : Continuous (fun z : ℝ × E ↦ (T - z.1 ^ 2, z.2)) := by fun_prop
  have hmaps : MapsTo (fun z : ℝ × E ↦ (T - z.1 ^ 2, z.2))
      (Icc (-b) b ×ˢ (extChartAt I p).target)
      (Icc (T - b ^ 2) T ×ˢ (extChartAt I p).target) :=
    fun z hz ↦ ⟨htime hz.1, hz.2⟩
  exact ((hg.continuousOn_chartMetric p).comp hcont.continuousOn hmaps).congr
    (fun z _ ↦ squareTimeChartMetric_apply g T p z)

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The square-time chart coefficients are smooth on time sets mapped into the smooth domain
of the metric family. -/
theorem contDiffOn_squareTimeChartMetric
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {S J : Set ℝ} (hg : IsSmoothMetricFamilyOn g J) {T : ℝ}
    (hT : MapsTo (fun s ↦ T - s ^ 2) S J) (x : M) :
    ContDiffOn ℝ ∞ (squareTimeChartMetric g T x) (S ×ˢ (extChartAt I x).target) := by
  have ht : ContDiff ℝ ∞ (fun s : ℝ ↦ T - s ^ 2) := by fun_prop
  have h := hg.comp ht.contDiffOn hT
  exact (h.contDiffOn_chartMetric x).congr fun z _ ↦ squareTimeChartMetric_apply g T x z

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The chart metric evaluates the slice metric on the transported tangent vectors. -/
theorem squareTimeChartMetric_pair
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (T s : ℝ) {x y : M}
    (hy : y ∈ (extChartAt I x).source) (u v : E) :
    let e := trivializationAt E (TangentSpace I) x
    squareTimeChartMetric g T x (s, extChartAt I x y) u v =
      (g (T - s ^ 2)).inner y (e.symmL ℝ y u) (e.symmL ℝ y v) := by
  let e := trivializationAt E (TangentSpace I) x
  have he : y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  -- Express inverse trivialization by its continuous linear map to use the metric comparison.
  change _ = (g (T - s ^ 2)).inner y (e.symmL ℝ y u) (e.symmL ℝ y v)
  rw [squareTimeChartMetric_apply, ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hy,
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply, e.symmL_apply (R := ℝ) he,
    e.symmL_apply (R := ℝ) he]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Differentiating the square-time chart metric in time evaluates the derivative
of the native moving metric on the same fixed transported vectors. -/
theorem timeFDeriv_squareTimeChartMetric_pair
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (T s : ℝ) {x y : M} (hy : y ∈ (extChartAt I x).source)
    (hG : DifferentiableAt ℝ (squareTimeChartMetric g T x) (s, extChartAt I x y)) (u v : E) :
    let e := trivializationAt E (TangentSpace I) x
    timeFDeriv (squareTimeChartMetric g T x) s (extChartAt I x y) u v =
      deriv (fun t ↦ (g (T - t ^ 2)).inner y (e.symmL ℝ y u) (e.symmL ℝ y v)) s := by
  have hD := hasDerivAt_parameterCurve (F := squareTimeChartMetric g T x) hG
  have hPair : HasDerivAt (fun t ↦ squareTimeChartMetric g T x (t, extChartAt I x y) u v)
      (timeFDeriv (squareTimeChartMetric g T x) s (extChartAt I x y) u v) s := by
    simpa using (hD.hasFDerivAt.clm_apply_const₂ u v).hasDerivAt
  dsimp only
  rw [← hPair.deriv]
  exact congrArg (fun f : ℝ → ℝ ↦ deriv f s)
    (funext fun t ↦ squareTimeChartMetric_pair g T t hy u v)

omit [T2Space M] in
/-- On a compact part of the chart target, the moving square-time metric has uniform
lower and upper quadratic bounds throughout the backward slab. -/
theorem exists_squareTimeChartMetric_bounds
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T b : ℝ} (p : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I p).target)
    (hg : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T)) :
    ∃ c > (0 : ℝ), ∃ L : ℝ, ∀ s ∈ Icc (-b) b, ∀ y ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ squareTimeChartMetric g T p (s, y) v v ∧
        |squareTimeChartMetric g T p (s, y) v v| ≤ L * ‖v‖ ^ 2 := by
  obtain ⟨c, hcpos, L, hL⟩ := hg.exists_chartMetric_bounds p isCompact_Icc hK hKt
  refine ⟨c, hcpos, L, fun s hs y hy v ↦ ?_⟩
  simpa only [squareTimeChartMetric_apply] using
    hL (T - s ^ 2) (Real.mapsTo_sub_sq_Icc_neg_self hs) y hy v

/-- The scalar curvature of the native moving metric, in the same square-time chart. -/
def squareTimeChartScalar
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) : ℝ :=
  (g (T - z.1 ^ 2)).scalarCurvature ((extChartAt I x).symm z.2)

/-- Evaluation of the square-time scalar coefficient at the inverse chart point. -/
theorem squareTimeChartScalar_apply
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (T : ℝ) (x : M) (z : ℝ × E) :
    squareTimeChartScalar g T x z =
      (g (T - z.1 ^ 2)).scalarCurvature ((extChartAt I x).symm z.2) :=
  (rfl)

/-- In a spatial direction, the derivative of the weighted square-time potential is the
same weight times the differential of the slice scalar curvature. -/
theorem fderiv_squareTimeChartPotential_pair [I.Boundaryless]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (T s : ℝ) {x y : M} (hy : y ∈ (extChartAt I x).source) (a : E)
    (hP : DifferentiableAt ℝ (fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z)
      (s, extChartAt I x y)) :
    fderiv ℝ (fun z : ℝ × E ↦ 2 * z.1 ^ 2 * squareTimeChartScalar g T x z)
      (s, extChartAt I x y) (0, a) =
      2 * s ^ 2 * mvfderiv I (g (T - s ^ 2)).scalarCurvature y
        ((trivializationAt E (TangentSpace I) x).symmL ℝ y a) := by
  let R := (g (T - s ^ 2)).scalarCurvature
  let k := extChartAt I x y
  let e := trivializationAt E (TangentSpace I) x
  have hk : k ∈ (extChartAt I x).target := (extChartAt I x).map_source hy
  have he : y ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hd := fderiv_comp_extChartAt_symm_apply (f := R) x hk a
  dsimp only [k] at hd
  rw [(extChartAt I x).left_inv hy] at hd
  have heq : (fun z ↦ 2 * s ^ 2 * squareTimeChartScalar g T x (s, z)) =ᶠ[𝓝 k]
      (2 * s ^ 2) • (R ∘ (extChartAt I x).symm) := by
    filter_upwards with z
    rw [squareTimeChartScalar_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hP.fderiv_apply_zero_mk_of_eventuallyEq_smul heq a, smul_eq_mul, hd,
    e.symmL_apply (R := ℝ) he]

/-- The square-time scalar coefficient is smooth for a jointly smooth metric family.
Each spatial derivative in the coordinate curvature formula preserves smoothness. -/
theorem contDiffOn_squareTimeChartScalar [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {J S : Set ℝ} {T : ℝ} (hg : IsSmoothMetricFamilyOn g J) (hS : IsOpen S)
    (hT : MapsTo (fun s ↦ T - s ^ 2) S J) (x : M) :
    ContDiffOn ℝ ∞ (squareTimeChartScalar g T x) (S ×ˢ (extChartAt I x).target) := by
  let b := Module.finBasis ℝ E
  let G := squareTimeChartMetric g T x
  let m := fun q : ℝ × E ↦ LinearMap.toMatrix₂ b b (G q).toBilinForm
  let F (i j : Fin (Module.finrank ℝ E)) := fun q : ℝ × E ↦ G q (b i) (b j)
  let d := fun (q : ℝ × E) k i j ↦ fderiv ℝ (fun z ↦ F i j (q.1, z)) q.2 (b k)
  let dd := fun (q : ℝ × E) l k i j ↦ fderiv ℝ (fun z ↦ d (q.1, z) k i j) q.2 (b l)
  let V : Set (ℝ × E) := S ×ˢ (extChartAt I x).target
  have hV : IsOpen V := hS.prod (isOpen_extChartAt_target x)
  have hG : ContDiffOn ℝ ∞ G V := contDiffOn_squareTimeChartMetric hg hT x
  have hF (i j) {q} (hq : q ∈ V) : ContDiffAt ℝ ∞ (F i j) q :=
    (((hG.clm_apply contDiffOn_const).clm_apply contDiffOn_const) q hq).contDiffAt (hV.mem_nhds hq)
  have hd (a i j) {q} (hq : q ∈ V) : ContDiffAt ℝ ∞ (fun r ↦ d r a i j) q :=
    (hF i j hq).fderiv_snd_apply (by simp) _
  intro q hq
  have hm (i j) : ContDiffAt ℝ ∞ (fun r ↦ m r i j) q := by
    simpa only [m, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply] using hF i j hq
  have hdet : (m q).det ≠ 0 := by
    simpa only [m, G, squareTimeChartMetric_apply] using
      (g (T - q.1 ^ 2)).toNondegenerateMetric.det_toMatrix₂_chartMetric_ne_zero b hq.2
  have hdd (a c i j) : ContDiffAt ℝ ∞ (fun r ↦ dd r a c i j) q :=
    (hd c i j hq).fderiv_snd_apply (by simp) (b a)
  have h := ContDiffAt.scalarCurvatureOfJet hm hdet (fun a i j ↦ hd a i j hq) hdd
  apply (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hV.mem_nhds hq] with z hz
  have hy := (extChartAt I x).map_target hz.2
  have hk := (extChartAt I x).right_inv hz.2
  have hi : extChartAt I x ((extChartAt I x).symm z.2) ∈ interior (range I) := by
    rw [I.range_eq_univ, interior_univ]
    exact mem_univ _
  rw [squareTimeChartScalar_apply,
    (g (T - z.1 ^ 2)).scalarCurvature_eq_scalarCurvatureOfJet b hy hi, hk]
  simp only [m, F, d, dd, G, squareTimeChartMetric_apply]

/-- Jointly continuous scalar curvature remains continuous in a spatial chart after the
square-time substitution. -/
theorem continuousOn_squareTimeChartScalar
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T b : ℝ} (p : M)
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ)) :
    ContinuousOn (squareTimeChartScalar g T p) (Icc (-b) b ×ˢ (extChartAt I p).target) := by
  have htime := Real.mapsTo_sub_sq_Icc_neg_self (T := T) (b := b)
  have ht : Continuous (fun z : ℝ × E ↦ T - z.1 ^ 2) := by fun_prop
  have hx := (continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn
    (fun _ (hz : _ ∈ Icc (-b) b ×ˢ (extChartAt I p).target) ↦ hz.2)
  exact (hR.comp (ht.continuousOn.prodMk hx) (fun _ hz ↦ ⟨htime hz.1, mem_univ _⟩)).congr
    (fun z _ ↦ squareTimeChartScalar_apply g T p z)

end TauCeti.Manifold
