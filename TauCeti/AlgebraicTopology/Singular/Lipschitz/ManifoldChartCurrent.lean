/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.FullSimplex
public import TauCeti.Analysis.Distribution.Flat.Lipschitz.Pushforward
public import TauCeti.Analysis.Distribution.TestFunction.SimplexCurrent
public import TauCeti.Geometry.Manifold.Current.Chart.Pullback
import TauCeti.Analysis.Distribution.Flat.Simplex.Pushforward
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Currents of Lipschitz simplices in manifold charts

For a simplex whose image lies in a preferred chart, use the Euclidean current of the
coordinate simplex and read the test form using a smooth cutoff equal to one near the image.
The almost-everywhere derivative pullback formula makes the resulting native manifold current
independent of the cutoff and compatible with changes of preferred chart. Read in the chart, it is
the current of the coordinate simplex (`TauCeti.TopCat.toChart_simplexChartCurrent`).
-/

public section

noncomputable section

open CategoryTheory Distribution Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold NNReal Simplicial Topology

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "A" => (E [⋀^Fin n]→L[ℝ] ℝ)

/-- The ambient coordinate representative uses the chart on the simplex and zero elsewhere. -/
def simplexInChart (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (x : M) (t : D) : E := by
  classical
  exact if ht : t ∈ fullSimplex n then extChartAt I x (simplexOnFull σ ⟨t, ht⟩) else 0

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Evaluate the coordinate representative at a point of the simplex. -/
theorem simplexInChart_apply_of_mem
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (x : M) {t : D} (ht : t ∈ fullSimplex n) :
    simplexInChart (I := I) σ x t = extChartAt I x (simplexOnFull σ ⟨t, ht⟩) := by
  classical
  unfold simplexInChart
  exact dite_eq_left ht

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The coordinates of a simplex contained in the chart source lie in its target. -/
theorem simplexInChart_mem_target_of_mem
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {t : D} (ht : t ∈ fullSimplex n) :
    simplexInChart (I := I) σ x t ∈ (extChartAt I x).target := by
  rw [simplexInChart_apply_of_mem _ _ ht]
  exact (extChartAt I x).map_source (hx (mem_range_self _))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The inverse chart recovers the original simplex on its parameter domain. -/
theorem extChartAt_symm_simplexInChart_of_mem
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {t : D} (ht : t ∈ fullSimplex n) :
    (extChartAt I x).symm (simplexInChart (I := I) σ x t) = simplexOnFull σ ⟨t, ht⟩ := by
  rw [simplexInChart_apply_of_mem _ _ ht]
  exact (extChartAt I x).left_inv (hx (mem_range_self _))

/-- A smooth cutoff for a chart simplex, with compact coordinate support and identically one
near the simplex image. -/
structure SimplexChartCutoff (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (x : M) where
  /-- The smooth scalar function used to localize the test form. -/
  cutoff : C^∞⟮I, M; ℝ⟯
  /-- A compact set containing the chart image of the support of the cutoff. -/
  compact : Compacts E
  /-- The compact support bound lies in the chart target. -/
  subset_target : (compact : Set E) ⊆ (extChartAt I x).target
  /-- The chart sends the closed support of the cutoff into the compact bound. -/
  support_mapsTo : MapsTo (extChartAt I x) (tsupport cutoff) compact
  /-- The cutoff equals one on a neighborhood of the simplex image. -/
  eq_one : ∀ᶠ y in 𝓝ˢ (range (simplexOnFull σ)), cutoff y = 1

omit [I.Boundaryless] in
/-- Every simplex with image in the preferred chart admits a smooth chart cutoff. -/
theorem nonempty_simplexChartCutoff [T2Space M]
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) :
    Nonempty (SimplexChartCutoff I σ x) := by
  obtain ⟨ψ, hψ, h1, hcompact, hsource, -⟩ :=
    (isCompact_range_simplexOnFull σ).exists_contMDiff_one_nhds_tsupport_subset I
      (isOpen_extChartAt_source x) hx
  let L : Compacts E := ⟨extChartAt I x '' tsupport ψ,
    hcompact.isCompact.image_of_continuousOn ((continuousOn_extChartAt x).mono hsource)⟩
  exact ⟨⟨⟨ψ, hψ⟩, L, mapsTo_image_iff.mpr
    ((extChartAt I x).mapsTo.mono hsource subset_rfl), fun _ hy ↦ mem_image_of_mem _ hy, h1⟩⟩

/-- A chart cutoff for a simplex also serves as a cutoff for any simplex with smaller image. -/
def SimplexChartCutoff.ofRangeSubset {m : ℕ}
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)}
    {τ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)} {x : M}
    (c : SimplexChartCutoff I σ x) (h : range (simplexOnFull τ) ⊆ range (simplexOnFull σ)) :
    SimplexChartCutoff I τ x where
  cutoff := c.cutoff
  compact := c.compact
  subset_target := c.subset_target
  support_mapsTo := c.support_mapsTo
  eq_one := c.eq_one.filter_mono (nhdsSet_mono h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The inherited cutoff has the original cutoff function. -/
@[simp]
theorem SimplexChartCutoff.ofRangeSubset_cutoff {m : ℕ}
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)}
    {τ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)} {x : M}
    (c : SimplexChartCutoff I σ x) (h : range (simplexOnFull τ) ⊆ range (simplexOnFull σ)) :
    (c.ofRangeSubset h).cutoff = c.cutoff := by
  unfold ofRangeSubset
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The inherited cutoff has the original compact support bound. -/
@[simp]
theorem SimplexChartCutoff.ofRangeSubset_compact {m : ℕ}
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)}
    {τ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)} {x : M}
    (c : SimplexChartCutoff I σ x) (h : range (simplexOnFull τ) ⊆ range (simplexOnFull σ)) :
    (c.ofRangeSubset h).compact = c.compact := by
  unfold ofRangeSubset
  rfl

/-- Inheriting the cutoff preserves the localized chart pullback into whole-space test
functions. -/
theorem SimplexChartCutoff.ofSupportedInCLM_comp_chartPullbackCLM_ofRangeSubset {m k : ℕ}
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)}
    {τ : (lipschitzSingularSubcomplex M).obj (.op ⦋m⦌)} {x : M}
    (c : SimplexChartCutoff I σ x) (h : range (simplexOnFull τ) ⊆ range (simplexOnFull σ)) :
    (TestFunction.ofSupportedInCLM ℝ (Ω := (⊤ : Opens E)) (by simp)).comp
        (TestForm.chartPullbackCLM (k := k) x (c.ofRangeSubset h).cutoff
          (c.ofRangeSubset h).compact (c.ofRangeSubset h).subset_target
          (c.ofRangeSubset h).support_mapsTo) =
      (TestFunction.ofSupportedInCLM ℝ (Ω := (⊤ : Opens E)) (by simp)).comp
        (TestForm.chartPullbackCLM x c.cutoff c.compact c.subset_target c.support_mapsTo) := by
  unfold ofRangeSubset
  rfl

/-- A chart-local simplex current obtained by testing the coordinate simplex current against
the localized form. -/
def simplexChartCurrentWith
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (x : M)
    (c : SimplexChartCutoff I σ x) : Current I M n :=
  let T : 𝓓((⊤ : Opens E), A) →L[ℝ] ℝ :=
    lipschitzPushforward (simplexCurrent n ⊤) (simplexInChart (I := I) σ x)
  T.comp ((TestFunction.ofSupportedInCLM ℝ
    (by simp)).comp
      (TestForm.chartPullbackCLM x c.cutoff c.compact c.subset_target c.support_mapsTo))

/-- The chart current applies the coordinate pushforward to the localized test form. -/
theorem simplexChartCurrentWith_apply_pushforward
    (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (x : M)
    (c : SimplexChartCutoff I σ x) (η : TestForm I M n) :
    simplexChartCurrentWith σ x c η =
      (lipschitzPushforward (simplexCurrent n ⊤) (simplexInChart (I := I) σ x) :
        𝓓((⊤ : Opens E), A) →L[ℝ] ℝ)
        (TestFunction.ofSupportedInCLM ℝ (by simp)
          (TestForm.chartPullbackCLM x c.cutoff c.compact c.subset_target c.support_mapsTo η)) := by
  unfold simplexChartCurrentWith
  rfl

/-- Choose a smooth cutoff around the compact simplex image and use it to define a native
manifold current. -/
def simplexChartCurrent [T2Space M] (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (x : M)
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) : Current I M n :=
  simplexChartCurrentWith σ x (nonempty_simplexChartCutoff (I := I) hx).some

/-- In chart coordinates the evaluation integrates the derivative pullback. -/
theorem simplexChartCurrentWith_apply
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M} (c : SimplexChartCutoff I σ x)
    {K : ℝ≥0} (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n))
    (η : TestForm I M n) :
    simplexChartCurrentWith σ x c η =
      ∫ t in fullSimplex n,
        TestForm.chartPullbackCLM x c.cutoff c.compact c.subset_target c.support_mapsTo η
          (simplexInChart (I := I) σ x t)
          (fderivWithin ℝ (simplexInChart (I := I) σ x) (fullSimplex n) t ∘
            EuclideanSpace.basisFun (Fin n) ℝ) := by
  rw [simplexChartCurrentWith_apply_pushforward,
    lipschitzPushforward_simplexCurrent_apply_of_lipschitzOnWith hK]
  rw [TestFunction.coe_ofSupportedInCLM]
  -- The supported-test-function inclusion preserves the underlying smooth function.
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem simplexInChart_eqOn_transition
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x y : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) :
    EqOn (simplexInChart (I := I) σ y)
      ((extChartAt I y ∘ (extChartAt I x).symm) ∘ simplexInChart (I := I) σ x)
      (fullSimplex n) := by
  intro t ht
  simp only [Function.comp_apply, extChartAt_symm_simplexInChart_of_mem hx ht,
    simplexInChart_apply_of_mem σ y ht]

omit [FiniteDimensional ℝ E] in
/-- If a simplex has a Lipschitz coordinate map in one chart, its coordinate map is Lipschitz
in any other preferred chart containing its image. -/
theorem exists_lipschitzOnWith_simplexInChart_of_overlap
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x y : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (hy : range (simplexOnFull σ) ⊆ (extChartAt I y).source)
    {K : ℝ≥0} (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    ∃ L, LipschitzOnWith L (simplexInChart (I := I) σ y) (fullSimplex n) := by
  let f := simplexInChart (I := I) σ x
  let g := simplexInChart (I := I) σ y
  let e := extChartAt I y ∘ (extChartAt I x).symm
  let U := ((extChartAt I x).symm ≫ extChartAt I y).source
  have hloc : LocallyLipschitzOn U e := by
    intro u hu
    obtain ⟨L, W, hW, hLip⟩ :=
      (contDiffAt_ext_coord_change (I := I) (n := 1) y x hu).exists_lipschitzOnWith
    exact ⟨L, W, mem_nhdsWithin_of_mem_nhds hW, hLip⟩
  have himage : f '' fullSimplex n ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    dsimp only [f]
    rw [simplexInChart_apply_of_mem _ _ ht]
    exact PartialEquiv.mem_symm_trans_source _
      (hx (mem_range_self (⟨t, ht⟩ : fullSimplex n)))
      (hy (mem_range_self (⟨t, ht⟩ : fullSimplex n)))
  obtain ⟨L, hL⟩ := (hloc.mono himage).exists_lipschitzOnWith_of_compact
    ((isCompact_fullSimplex n).image_of_continuousOn hK.continuousOn)
  have heq : EqOn g (e ∘ f) (fullSimplex n) := simplexInChart_eqOn_transition hx
  refine ⟨L * K, fun a ha b hb ↦ ?_⟩
  have hae := heq ha
  have hbe := heq hb
  dsimp only [g] at hae hbe
  rw [hae, hbe]
  exact hL.comp hK (mapsTo_image _ _) ha hb

/-- A chart-local simplex gives the same current in any other preferred chart that contains
its image. -/
theorem simplexChartCurrentWith_eq_of_chart_overlap
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x y : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (hy : range (simplexOnFull σ) ⊆ (extChartAt I y).source)
    {K : ℝ≥0} (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n))
    (c : SimplexChartCutoff I σ x) (d : SimplexChartCutoff I σ y) :
    simplexChartCurrentWith σ x c = simplexChartCurrentWith σ y d := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_simplexInChart_of_overlap hx hy hK
  let f := simplexInChart (I := I) σ x
  let g := simplexInChart (I := I) σ y
  let e := extChartAt I y ∘ (extChartAt I x).symm
  have hfg : EqOn g (e ∘ f) (fullSimplex n) := simplexInChart_eqOn_transition hx
  ext η
  rw [simplexChartCurrentWith_apply c hK, simplexChartCurrentWith_apply d hL]
  apply integral_congr_ae
  filter_upwards [hK.ae_differentiableWithinAt (isCompact_fullSimplex n).measurableSet,
    ae_restrict_mem (isCompact_fullSimplex n).measurableSet] with t htD ht
  let q := simplexOnFull σ ⟨t, ht⟩
  have hq : q ∈ range (simplexOnFull σ) := mem_range_self (⟨t, ht⟩ : fullSimplex n)
  have hqx := hx hq
  have hqy := hy hq
  have hfq : f t = extChartAt I x q := simplexInChart_apply_of_mem _ _ ht
  have he : DifferentiableAt ℝ e (f t) := by
    rw [hfq]
    exact (contDiffAt_ext_coord_change_extChartAt (I := I) (n := 1)
      (by simpa only [extChartAt_source] using hqy)
      (by simpa only [extChartAt_source] using hqx)).differentiableAt one_ne_zero
  have hgD : fderivWithin ℝ g (fullSimplex n) t =
      (fderiv ℝ e (f t)).comp (fderivWithin ℝ f (fullSimplex n) t) :=
    ((he.hasFDerivAt.comp_hasFDerivWithinAt t htD.hasFDerivWithinAt).congr hfg
      (hfg ht)).fderivWithin (uniqueDiffOn_fullSimplex n t ht)
  have hpre : (extChartAt I x).symm (f t) = q := extChartAt_symm_simplexInChart_of_mem hx ht
  have hf : f t ∈ (extChartAt I x).target := simplexInChart_mem_target_of_mem hx ht
  have hforms := TestForm.chartPullbackCLM_overlap x c.cutoff c.compact c.subset_target
    c.support_mapsTo d.subset_target d.support_mapsTo η
    hf (hpre ▸ hqy)
    (hpre ▸ (c.eq_one.self_of_nhdsSet q hq).trans (d.eq_one.self_of_nhdsSet q hq).symm)
  -- Name the two coordinate maps to use the derivative and overlap equations above.
  change
    (TestForm.chartPullbackCLM x c.cutoff c.compact c.subset_target c.support_mapsTo η (f t))
        (fderivWithin ℝ f (fullSimplex n) t ∘ EuclideanSpace.basisFun (Fin n) ℝ) =
      (TestForm.chartPullbackCLM y d.cutoff d.compact d.subset_target d.support_mapsTo η (g t))
        (fderivWithin ℝ g (fullSimplex n) t ∘ EuclideanSpace.basisFun (Fin n) ℝ)
  rw [hforms, hfg ht, hgD]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.coe_comp, Function.comp_assoc, Function.comp_apply, e]

/-- The choice of smooth cutoff around the simplex image has no effect on the current. -/
theorem simplexChartCurrentWith_eq_of_same_chart
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    {K : ℝ≥0} (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n))
    (c d : SimplexChartCutoff I σ x) :
    simplexChartCurrentWith σ x c = simplexChartCurrentWith σ x d :=
  simplexChartCurrentWith_eq_of_chart_overlap hx hx hK c d

/-- The chosen chart-local current agrees with every permissible cutoff. -/
theorem simplexChartCurrent_eq_with [T2Space M]
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    {K : ℝ≥0} (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n))
    (c : SimplexChartCutoff I σ x) :
    simplexChartCurrent (I := I) σ x hx = simplexChartCurrentWith σ x c := by
  unfold simplexChartCurrent
  exact simplexChartCurrentWith_eq_of_same_chart hx hK _ c

/-- In the chart at `x`, the current of a Lipschitz simplex contained in the source of this chart is
the pushforward of the current of the standard simplex along the expression of the simplex. -/
theorem toChart_simplexChartCurrent [T2Space M]
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    Current.toChart x (simplexChartCurrent (I := I) σ x hx) =
      lipschitzPushforward (simplexCurrent n ⊤) (simplexInChart (I := I) σ x) := by
  ext φ
  let c := (nonempty_simplexChartCutoff (I := I) hx).some
  rw [Current.toChart_apply, simplexChartCurrent_eq_with hx hK c,
    simplexChartCurrentWith_apply c hK,
    lipschitzPushforward_simplexCurrent_apply_of_lipschitzOnWith hK]
  refine setIntegral_congr_fun (isCompact_fullSimplex n).measurableSet fun t ht ↦ ?_
  -- The cutoff is one on the image of the simplex.
  rw [TestForm.chartPullbackCLM_chartExtendCLM_apply_of_mem _ _ _ _ _ _
      (simplexInChart_mem_target_of_mem hx ht), extChartAt_symm_simplexInChart_of_mem hx ht,
    c.eq_one.self_of_nhdsSet _ (mem_range_self _), one_smul]

/-- The chosen chart-local current is independent of the preferred chart. -/
theorem simplexChartCurrent_eq_of_chart_overlap [T2Space M]
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x y : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (hy : range (simplexOnFull σ) ⊆ (extChartAt I y).source)
    {K : ℝ≥0} (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n)) :
    simplexChartCurrent (I := I) σ x hx = simplexChartCurrent (I := I) σ y hy := by
  unfold simplexChartCurrent
  exact simplexChartCurrentWith_eq_of_chart_overlap hx hy hK _ _

end TauCeti.TopCat
