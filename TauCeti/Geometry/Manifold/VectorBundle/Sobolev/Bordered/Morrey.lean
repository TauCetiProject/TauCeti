/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc.Higher
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Morrey's embedding for Sobolev sections over surfaces with boundary

Let `M` be a `C¹` manifold modelled on the closed upper half-plane, let `V → M` be a real bundle
with finite-dimensional model fibre, and let `A` be a finite bundle atlas. For any natural order
`k` and exponent `1 ≤ p ≤ ∞` with `2 < k p`, each bordered Sobolev section in `W^{k,p}(V)`
has a unique continuous representative. Its point values, including at the boundary, depend
continuously on the section. This includes `k = 2`, `p = 3 / 2` and `k = 3`, `p = 1`.
The representative is preserved when lowering to an order that still satisfies the inequality.

A Sobolev section has charts in `MemWkpLoc p (A.halfClosedImage i) k`. The half-disc Morrey theorem
gives continuous representatives on each chart, up to the real axis. Their almost-everywhere
overlap laws give exact gluing and uniqueness through the finite bundle atlas. In a given chart,
the continuous representative restricted to the compact closure of the interior chart image
defines a linear map out of `W^{k,p}(V)`. Its graph is closed because convergence in the Sobolev
norm gives convergence of the chart readings in `Lᵖ`, and uniform limits and almost-everywhere
limits identify the same continuous reading. This gives bounded chart readings, and evaluating
them at a point gives bounded point evaluation.

The order-one API `TauCeti.BorderedSobolevSection.toSection` and its associated laws specialize
the general API with `2 < p`. In order one, the half-plane precise representative also gives
Hölder regularity of exponent `1 - 2 / p` on compact subsets of each chart image.

## Main definitions

* `TauCeti.BorderedSobolevSection.Morrey.toSection`: the continuous representative for `2 < k p`.
* `TauCeti.BorderedSobolevSection.Morrey.halfCoordL`: the bounded chart reading into continuous
  functions on the compact closure of the interior chart image.
* `TauCeti.BorderedSobolevSection.Morrey.evalL`: bounded evaluation at any point of the base.

## Main results

* `TauCeti.BorderedSobolevSection.Morrey.existsUnique_continuous_ae_eq_halfCoord`: existence and
  uniqueness of the continuous representative with the prescribed almost-everywhere chart values.
* `TauCeti.BorderedSobolevSection.Morrey.toSection_lowerOrdersL`: compatibility with lowering the
  Sobolev order when the lower order still satisfies `2 < k p`.
* `TauCeti.BorderedSobolevSection.Morrey.toSection_ofContMDiffSection`: agreement with a section
  of class `Cᵏ`.
* `TauCeti.BorderedSobolevSection.exists_holderOnWith_halfCoord_toSection`: order-one Hölder
  regularity up to the real axis.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (Sobolev spaces of sections and the Sobolev embedding theorem).
* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped Manifold ENNReal NNReal Topology

namespace TauCeti

section Atlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas ClosedUpperHalfPlane M F V)

/-- Morrey's embedding up to the real axis, on the image of chart `i`. -/
private theorem continuousOn_halfPlanePreciseRepresentative [FiniteDimensional ℝ F] {p : ℝ≥0∞}
    (hp : 2 < p) {i : Fin A.n} {u : ℂ → F} (hu : MemWkpLoc p (A.halfClosedImage i) 1 u) :
    ContinuousOn (halfPlanePreciseRepresentative u) (A.halfClosedImage i) := by
  rw [A.halfClosedImage_eq_inter] at hu ⊢
  exact hu.continuousOn_halfPlanePreciseRepresentative hp

/-- The representative up to the real axis agrees with `u` almost everywhere on the interior of the
image of chart `i`. -/
private theorem ae_eq_halfPlanePreciseRepresentative [FiniteDimensional ℝ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {i : Fin A.n} {u : ℂ → F}
    (hu : MemWkpLoc p (A.halfClosedImage i) 1 u) :
    u =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] halfPlanePreciseRepresentative u := by
  rw [A.halfClosedImage_eq_inter] at hu
  have h := hu.ae_eq_halfPlanePreciseRepresentative Fact.out
  rw [← A.halfClosedImage_eq_inter] at h
  exact ae_restrict_of_ae_restrict_of_subset (A.halfImage_subset_halfClosedImage i) h

end FiniteBundleAtlas

end Atlas

section Morrey

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas ClosedUpperHalfPlane M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace BorderedSobolevSection

open FiniteBundleAtlas

namespace Morrey

variable {k : ℕ}

omit [FiniteDimensional ℝ F] in
/-- Glue continuous representatives of the coordinates of one section across the chart overlaps. -/
private theorem exists_continuous_eqOn_halfCoord_of_ae_eq
    {s : ∀ x, V x} {g : Fin A.n → ℂ → F}
    (hg_cont : ∀ i, ContinuousOn (g i) (A.halfClosedImage i))
    (hg_ae : ∀ i, A.halfCoord i s =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] g i) :
    ∃ t : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (t x)) ∧
      ∀ i, EqOn (A.halfCoord i t) (g i) (A.halfClosedImage i) := by
  -- The representatives satisfy the cocycle relation at every interior point of every overlap.
  have hcompat (i i' : Fin A.n) : EqOn (g i')
      (fun z ↦ (A.triv i).coordChangeL ℝ (A.triv i')
        ((A.chart i').symm (closedUpperHalfPlaneModel.symm z)) (g i (A.halfTransition i i' z)))
      (A.halfOverlap i i') := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (A.isOpen_halfOverlap i i')
      ((hg_cont i').mono ((A.halfOverlap_subset_halfImage i i').trans
        (A.halfImage_subset_halfClosedImage i')))
      ((A.continuousOn_coordChange_halfTransition (hg_cont i)).mono fun _ hz ↦
        (A.mem_halfOverlap.1 hz).1)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (A.halfOverlap_subset_halfImage i i')
        (hg_ae i'), A.halfSectionChartData.aeTransition_iff.1
          A.aeTransition_halfSectionChartData (i' := i') (hg_ae i),
        ae_restrict_mem (A.isOpen_halfOverlap i i').measurableSet] with z h' h hz
    rw [A.halfSectionChartData_transition_of_mem hz] at h
    rw [← h', ← h, A.halfCoord_eq_coordChange s hz]
  exact A.exists_continuous_halfCoord_eqOn hg_cont hcompat

/-- A bordered Sobolev section of order `k` with `2 < k p` has a unique continuous representative.
Its chart expressions agree almost everywhere on the chart interiors with the given chart data. -/
theorem existsUnique_continuous_ae_eq_halfCoord
    (hkp : 2 < (k : ℝ≥0∞) * p) (w : BorderedSobolevSection A p k) :
    ∃! s : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) ∧
      ∀ i, A.halfSectionChartData.chartValueL volume p k i w
        =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s := by
  obtain ⟨s, hs, hmem⟩ := exists_section_memWkpLoc w
  have hrep (i : Fin A.n) : ∃ g : ℂ → F, ContinuousOn g (A.halfClosedImage i) ∧
      A.halfCoord i s =ᵐ[volume.restrict (A.halfClosedImage i)] g := by
    have hi := hmem i
    rw [A.halfClosedImage_eq_inter] at hi ⊢
    exact hi.exists_continuousOn_ae_eq_of_two_lt_mul_inter_setOf_im_nonneg Fact.out hkp
  choose g hgc hga using hrep
  have hga' (i : Fin A.n) : A.halfCoord i s =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] g i :=
    ae_restrict_of_ae_restrict_of_subset (A.halfImage_subset_halfClosedImage i) (hga i)
  obtain ⟨t, ht, hts⟩ := exists_continuous_eqOn_halfCoord_of_ae_eq hgc hga'
  have hae (i : Fin A.n) :
      A.halfSectionChartData.chartValueL volume p k i w
        =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i t := by
    filter_upwards [hs i, hga' i, ae_restrict_mem (A.halfImage i).isOpen.measurableSet]
      with z hz hz' hzU
    rw [hz, hz', hts i (A.halfImage_subset_halfClosedImage i hzU)]
  exact ⟨t, ⟨ht, hae⟩, fun t' ht' ↦ A.eq_of_continuous_of_halfCoord_ae_eq (μ := volume) ht'.1 ht
    fun i ↦ (ht'.2 i).symm.trans (hae i)⟩

/-- The continuous representative of an element of `W^{k,p}(V)`, for `2 < k p`: the unique
continuous section whose chart expressions agree almost everywhere with the chart data
(`TauCeti.BorderedSobolevSection.Morrey.existsUnique_continuous_ae_eq_halfCoord`).
Its values at the boundary points of `M` are the boundary values of the element. -/
def toSection (hkp : 2 < (k : ℝ≥0∞) * p) (w : BorderedSobolevSection A p k) : ∀ x, V x :=
  (existsUnique_continuous_ae_eq_halfCoord hkp w).exists.choose

/-- The continuous representative is a continuous section. -/
theorem continuous_toSection (hkp : 2 < (k : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p k) :
    Continuous fun x ↦ TotalSpace.mk' F x (toSection hkp w x) :=
  (existsUnique_continuous_ae_eq_halfCoord hkp w).exists.choose_spec.1

/-- The chart data of an element of `W^{k,p}(V)` are the chart expressions of its continuous
representative, almost everywhere. -/
theorem chartValueL_ae_eq_halfCoord_toSection (hkp : 2 < (k : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p k) (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume p k i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i (toSection hkp w) :=
  (existsUnique_continuous_ae_eq_halfCoord hkp w).exists.choose_spec.2 i

/-- **Uniqueness of the continuous representative.** A continuous section whose chart
expressions agree almost everywhere with the chart data of `w` is the continuous representative
of `w`. -/
theorem eq_toSection (hkp : 2 < (k : ℝ≥0∞) * p)
    {w : BorderedSobolevSection A p k} {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hw : ∀ i, A.halfSectionChartData.chartValueL volume p k i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s) :
    s = toSection hkp w :=
  (existsUnique_continuous_ae_eq_halfCoord hkp w).unique ⟨hs, hw⟩
    ⟨continuous_toSection hkp w, chartValueL_ae_eq_halfCoord_toSection hkp w⟩

/-- The chart data of an element of `W^{k,p}(V)` are, almost everywhere, the readings of its
continuous representative in the chart data `A.halfSectionChartData`. -/
private theorem chartValueL_ae_eq_coord_toSection (hkp : 2 < (k : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p k) (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume p k i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)]
        A.halfSectionChartData.coord i (toSection hkp w) :=
  (chartValueL_ae_eq_halfCoord_toSection hkp w i).trans
    (A.halfSectionChartData_coord_ae_eq i _).symm

/-- **Injectivity.** Distinct elements of `W^{k,p}(V)` have distinct continuous
representatives. -/
theorem toSection_injective (hkp : 2 < (k : ℝ≥0∞) * p) :
    Function.Injective (toSection hkp : BorderedSobolevSection A p k → ∀ x, V x) :=
  fun w w' h ↦ SectionChartData.eq_of_ae_eq_coord
    (chartValueL_ae_eq_coord_toSection hkp w)
    (h ▸ chartValueL_ae_eq_coord_toSection hkp w')

/-- The continuous representative of a `Cᵏ` section, viewed as an element of `W^{k,p}(V)`, is the
section itself. The smoothness instances are stated at `k`, as in
`TauCeti.BorderedSobolevSection.ofContMDiffSection`. -/
@[simp]
theorem toSection_ofContMDiffSection [IsManifold closedUpperHalfPlaneModel (k : ℕ) M]
    [ContMDiffVectorBundle (k : ℕ) F V closedUpperHalfPlaneModel] (hkp : 2 < (k : ℝ≥0∞) * p)
    (s : Cₛ^(k : ℕ)⟮closedUpperHalfPlaneModel; F, V⟯) :
    toSection hkp (ofContMDiffSection A p k s) = s :=
  (eq_toSection hkp s.contMDiff.continuous
    (chartValueL_ofContMDiffSection_ae A p k s)).symm

/-- Taking continuous representatives is additive. -/
@[simp]
theorem toSection_add (hkp : 2 < (k : ℝ≥0∞) * p) (w v : BorderedSobolevSection A p k) :
    toSection hkp (w + v) = toSection hkp w + toSection hkp v := by
  refine (eq_toSection hkp ?_ fun (i : Fin A.n) ↦ ?_).symm
  · exact contMDiff_zero_iff.1 (ContMDiff.add_section (I := closedUpperHalfPlaneModel)
      (contMDiff_zero_iff.2 (continuous_toSection hkp w))
      (contMDiff_zero_iff.2 (continuous_toSection hkp v)))
  · filter_upwards [Lp.coeFn_add (A.halfSectionChartData.chartValueL volume p k i w)
        (A.halfSectionChartData.chartValueL volume p k i v),
      chartValueL_ae_eq_coord_toSection hkp w i,
      chartValueL_ae_eq_coord_toSection hkp v i,
      ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz hw hv hzU
    rw [AddMemClass.coe_add, map_add, hz, Pi.add_apply, hw, hv,
      ← A.halfSectionChartData.coord_add i _ _ z hzU, A.halfSectionChartData_coord_of_mem _ hzU]

/-- Taking continuous representatives commutes with real scalar multiplication. -/
@[simp]
theorem toSection_smul (hkp : 2 < (k : ℝ≥0∞) * p) (c : ℝ)
    (w : BorderedSobolevSection A p k) :
    toSection hkp (c • w) = c • toSection hkp w := by
  refine (eq_toSection hkp ?_ fun (i : Fin A.n) ↦ ?_).symm
  · exact contMDiff_zero_iff.1 (ContMDiff.const_smul_section (I := closedUpperHalfPlaneModel)
      (a := c) (contMDiff_zero_iff.2 (continuous_toSection hkp w)))
  · filter_upwards [Lp.coeFn_smul c (A.halfSectionChartData.chartValueL volume p k i w),
      chartValueL_ae_eq_coord_toSection hkp w i,
      ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz hw hzU
    rw [SetLike.val_smul, map_smul, hz, Pi.smul_apply, hw,
      ← A.halfSectionChartData.coord_smul i _ _ z hzU, A.halfSectionChartData_coord_of_mem _ hzU]

/-- Taking continuous representatives, as a real-linear map from `W^{k,p}(V)` to sections. -/
def toSectionₗ (hkp : 2 < (k : ℝ≥0∞) * p) :
    BorderedSobolevSection A p k →ₗ[ℝ] ∀ x, V x where
  toFun := toSection hkp
  map_add' := toSection_add hkp
  map_smul' := toSection_smul hkp

@[simp]
theorem toSectionₗ_apply (hkp : 2 < (k : ℝ≥0∞) * p) (w : BorderedSobolevSection A p k) :
    toSectionₗ hkp w = toSection hkp w :=
  (rfl)

/-- The continuous representative of `0` is the zero section. -/
@[simp]
theorem toSection_zero (hkp : 2 < (k : ℝ≥0∞) * p) :
    toSection hkp (0 : BorderedSobolevSection A p k) = 0 :=
  map_zero (toSectionₗ hkp)

/-- Taking continuous representatives commutes with negation. -/
@[simp]
theorem toSection_neg (hkp : 2 < (k : ℝ≥0∞) * p) (w : BorderedSobolevSection A p k) :
    toSection hkp (-w) = -toSection hkp w :=
  map_neg (toSectionₗ hkp) w

/-- Taking continuous representatives commutes with subtraction. -/
@[simp]
theorem toSection_sub (hkp : 2 < (k : ℝ≥0∞) * p) (w v : BorderedSobolevSection A p k) :
    toSection hkp (w - v) = toSection hkp w - toSection hkp v :=
  map_sub (toSectionₗ hkp) w v

/-- On the closure of the interior of the chart image, the chart expression of the continuous
representative is additive in the element of `W^{k,p}(V)`. -/
private theorem halfCoord_toSection_add (hkp : 2 < (k : ℝ≥0∞) * p) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ closure (A.halfImage i : Set ℂ)) (w v : BorderedSobolevSection A p k) :
    A.halfCoord i (toSection hkp (w + v)) z =
      A.halfCoord i (toSection hkp w) z +
        A.halfCoord i (toSection hkp v) z := by
  simp only [A.halfCoord_eq_continuousLinearMapAt hz, toSection_add,
    Pi.add_apply, map_add]

/-- On the closure of the interior of the chart image, the chart expression of the continuous
representative is homogeneous in the element of `W^{k,p}(V)`. -/
private theorem halfCoord_toSection_smul (hkp : 2 < (k : ℝ≥0∞) * p) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ closure (A.halfImage i : Set ℂ)) (c : ℝ) (w : BorderedSobolevSection A p k) :
    A.halfCoord i (toSection hkp (c • w)) z =
      c • A.halfCoord i (toSection hkp w) z := by
  simp only [A.halfCoord_eq_continuousLinearMapAt hz, toSection_smul,
    Pi.smul_apply, map_smul]

/-- The chart expression in chart `i` of the continuous representative, restricted to the closure
of the interior of the chart image, as a linear map to continuous functions. -/
private def halfCoordₗ (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) :
    BorderedSobolevSection A p k →ₗ[ℝ] C(closure (A.halfImage i : Set ℂ), F) where
  toFun w := ⟨fun z ↦ A.halfCoord i (toSection hkp w) z,
    continuousOn_iff_continuous_domRestrict.1
      (A.continuousOn_halfCoord_closure_halfImage (continuous_toSection hkp w) i)⟩
  map_add' w v := ContinuousMap.ext fun z ↦ halfCoord_toSection_add hkp z.property w v
  map_smul' c w := ContinuousMap.ext fun z ↦ halfCoord_toSection_smul hkp z.property c w

private theorem halfCoordₗ_apply (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n)
    (w : BorderedSobolevSection A p k) (z : closure (A.halfImage i : Set ℂ)) :
    halfCoordₗ hkp i w z = A.halfCoord i (toSection hkp w) z :=
  rfl

/-- If `wₙ → w` in `W^{k,p}(V)` and the chart expressions in chart `i` of the continuous
representatives of `wₙ` converge to `y` at almost every point of the interior of the chart image,
then `y` is the chart expression of the continuous representative of `w` there. -/
private theorem ae_eq_halfCoord_toSection_of_tendsto
    (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) {u : ℕ → BorderedSobolevSection A p k}
    {w : BorderedSobolevSection A p k} {y : ℂ → F}
    (hu : Tendsto u atTop (𝓝 w))
    (hy : ∀ z ∈ A.halfImage i,
      Tendsto (fun n ↦ A.halfCoord i (toSection hkp (u n)) z) atTop (𝓝 (y z))) :
    y =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i (toSection hkp w) := by
  have hL := (((A.halfSectionChartData.chartValueL volume p k i).continuous.comp
    continuous_subtypeVal).tendsto w).comp hu
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  filter_upwards [hae,
    ae_all_iff.2 fun n ↦ chartValueL_ae_eq_halfCoord_toSection hkp (u n) i,
    chartValueL_ae_eq_halfCoord_toSection hkp w i,
    ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz hn hw hzU
  simp only [Function.comp_apply, hn, hw] at hz
  exact tendsto_nhds_unique ((hy z hzU).comp hns.tendsto_atTop) hz

/-- The restriction of the chart expression of the continuous representative is continuous, by
the closed graph theorem. -/
private theorem continuous_halfCoordₗ (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) :
    Continuous (halfCoordₗ (A := A) hkp i) := by
  classical
  have := isCompact_iff_compactSpace.1 (A.isCompact_closure_halfImage i)
  refine (halfCoordₗ hkp i).continuous_of_seq_closed_graph fun u w g hu hg ↦ ?_
  let G : ℂ → F := fun z ↦ if h : z ∈ closure (A.halfImage i : Set ℂ) then g ⟨z, h⟩ else 0
  have hGK : (closure (A.halfImage i : Set ℂ)).domRestrict G = g := by
    ext z
    simp only [domRestrict_apply, G, dite_eq_left z.property]
  have hG : ContinuousOn G (closure (A.halfImage i : Set ℂ)) :=
    continuousOn_iff_continuous_domRestrict.2 (hGK ▸ g.continuous)
  have hcont := A.continuousOn_halfCoord_closure_halfImage (continuous_toSection hkp w) i
  have hae : G =ᵐ[volume.restrict (A.halfImage i : Set ℂ)]
      A.halfCoord i (toSection hkp w) := by
    refine ae_eq_halfCoord_toSection_of_tendsto hkp i hu fun z hz ↦ ?_
    have hzK : z ∈ closure (A.halfImage i : Set ℂ) := subset_closure hz
    have h := ((continuous_eval_const (⟨z, hzK⟩ : closure (A.halfImage i : Set ℂ))).tendsto
      g).comp hg
    simp only [G, dite_eq_left hzK]
    exact h
  have heq := (Measure.eqOn_open_of_ae_eq hae (A.halfImage i).isOpen (hG.mono subset_closure)
    (hcont.mono subset_closure)).of_subset_closure hG hcont subset_closure subset_rfl
  ext z
  rw [halfCoordₗ_apply, ← heq z.property, ← hGK, domRestrict_apply]

/-- The chart expression in chart `i` of the continuous representative of an element of
`W^{k,p}(V)`, for `2 < k p`, on the closure of the interior of the chart image, as a continuous
linear map to the continuous functions on this compact set. The closure contains the points of the
chart image on the real axis. -/
def halfCoordL (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) :
    BorderedSobolevSection A p k →L[ℝ] C(closure (A.halfImage i : Set ℂ), F) where
  toLinearMap := halfCoordₗ hkp i
  cont := continuous_halfCoordₗ hkp i

@[simp]
theorem halfCoordL_apply (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n)
    (w : BorderedSobolevSection A p k) (z : closure (A.halfImage i : Set ℂ)) :
    halfCoordL hkp i w z = A.halfCoord i (toSection hkp w) z :=
  (rfl)

/-- **Morrey's inequality for Sobolev sections over surfaces with boundary.** For `2 < k p`, the
chart expression in chart `i` of the continuous representative of an element `w` of `W^{k,p}(V)`
is bounded by a constant times the norm of `w`, on the closure of the interior of the chart image,
which contains the points of the chart image on the real axis. -/
theorem exists_norm_halfCoord_toSection_le (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) :
    ∃ C : ℝ≥0, ∀ (w : BorderedSobolevSection A p k), ∀ z ∈ closure (A.halfImage i : Set ℂ),
      ‖A.halfCoord i (toSection hkp w) z‖ ≤ C * ‖w‖ := by
  have := isCompact_iff_compactSpace.1 (A.isCompact_closure_halfImage i)
  refine ⟨‖halfCoordL (A := A) hkp i‖₊, fun w z hz ↦ ?_⟩
  have h := ((halfCoordL hkp i w).norm_coe_le_norm ⟨z, hz⟩).trans
    ((halfCoordL hkp i).le_opNorm w)
  rwa [halfCoordL_apply] at h

/-- The value of the continuous representative at a point depends continuously on the element of
`W^{k,p}(V)`. -/
theorem continuous_toSection_apply (hkp : 2 < (k : ℝ≥0∞) * p) (x : M) :
    Continuous fun w : BorderedSobolevSection A p k ↦ toSection hkp w x := by
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hb := A.dom_subset_baseSet i hx
  have hz : (A.chart i x : ℂ) ∈ closure (A.halfImage i : Set ℂ) :=
    A.halfClosedImage_subset_closure_halfImage i
      (A.coe_mem_halfClosedImage.2 (A.mem_image.2 ⟨x, hx, rfl⟩))
  set e := (A.triv i).continuousLinearEquivAt ℝ x hb
  have h (w : BorderedSobolevSection A p k) :
      toSection hkp w x = e.symm (halfCoordL hkp i w ⟨_, hz⟩) := by
    rw [halfCoordL_apply, A.halfCoord_coe_chart _ hx]
    exact (e.symm_apply_apply _).symm
  simp only [h]
  exact e.symm.continuous.comp ((continuous_eval_const _).comp
    (halfCoordL hkp i).continuous)

/-- Evaluation of the continuous representative at a point `x` of `M`, boundary points included,
as a continuous linear map from `W^{k,p}(V)`, for `2 < k p`, to the fibre of `V` at `x`. -/
def evalL (hkp : 2 < (k : ℝ≥0∞) * p) (x : M) :
    BorderedSobolevSection A p k →L[ℝ] V x where
  toFun w := toSection hkp w x
  map_add' w v := by rw [toSection_add, Pi.add_apply]
  map_smul' c w := by rw [toSection_smul, Pi.smul_apply, RingHom.id_apply]
  cont := continuous_toSection_apply hkp x

@[simp]
theorem evalL_apply (hkp : 2 < (k : ℝ≥0∞) * p) (x : M)
    (w : BorderedSobolevSection A p k) :
    evalL hkp x w = toSection hkp w x :=
  (rfl)

/-- Lowering the Sobolev order preserves the continuous representative when the lower order lies
in the Morrey range. -/
theorem toSection_lowerOrdersL {d : ℕ}
    (hkp : 2 < (k : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p (k + d)) :
    toSection hkp (A.halfSectionChartData.lowerOrdersL volume p k d w) =
      toSection
        (hkp.trans_le
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k d)) zero_le)) w := by
  have hhigh : 2 < ((k + d : ℕ) : ℝ≥0∞) * p :=
    hkp.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right k d)) zero_le)
  refine (eq_toSection hkp (continuous_toSection hhigh w) fun i ↦ ?_).symm
  rw [SectionChartData.chartValueL_lowerOrdersL]
  exact chartValueL_ae_eq_halfCoord_toSection hhigh w i

end Morrey

/-! ### Order-one representatives -/

omit [Fact (1 ≤ p)] in
private theorem two_lt_one_mul (hp : 2 < p) : 2 < ((1 : ℕ) : ℝ≥0∞) * p := by simpa using hp

/-- **Morrey's embedding for Sobolev sections over surfaces with boundary: continuous
representatives.** For `2 < p ≤ ∞`, every element `w` of `W^{1,p}(V)` has exactly one continuous
representative: there is a unique continuous section `s` of `V` whose chart expression
`A.halfCoord i s` agrees, for every chart `i`, almost everywhere on the interior `A.halfImage i` of
the chart image with the chart data of `w`. -/
theorem existsUnique_continuous_ae_eq_halfCoord (hp : 2 < p)
    (w : BorderedSobolevSection A p 1) :
    ∃! s : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) ∧
      ∀ i, A.halfSectionChartData.chartValueL volume p 1 i w
        =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s :=
  Morrey.existsUnique_continuous_ae_eq_halfCoord (two_lt_one_mul hp) w

/-- The continuous representative of an element of `W^{1,p}(V)`, for `2 < p ≤ ∞`: the unique
continuous section whose chart expressions agree almost everywhere with the chart data
(`TauCeti.BorderedSobolevSection.existsUnique_continuous_ae_eq_halfCoord`). Its values at the
boundary points of `M` are the boundary values of the element. -/
def toSection (hp : 2 < p) (w : BorderedSobolevSection A p 1) : ∀ x, V x :=
  Morrey.toSection (two_lt_one_mul hp) w

/-- The continuous representative is a continuous section. -/
theorem continuous_toSection (hp : 2 < p) (w : BorderedSobolevSection A p 1) :
    Continuous fun x ↦ TotalSpace.mk' F x (toSection hp w x) :=
  Morrey.continuous_toSection (two_lt_one_mul hp) w

/-- The chart data of an element of `W^{1,p}(V)` are the chart expressions of its continuous
representative, almost everywhere. -/
theorem chartValueL_ae_eq_halfCoord_toSection (hp : 2 < p) (w : BorderedSobolevSection A p 1)
    (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i (toSection hp w) :=
  Morrey.chartValueL_ae_eq_halfCoord_toSection (two_lt_one_mul hp) w i

/-- **Uniqueness of the continuous representative.** A continuous section whose chart
expressions agree almost everywhere with the chart data of `w` is the continuous representative
of `w`. -/
theorem eq_toSection (hp : 2 < p) {w : BorderedSobolevSection A p 1} {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hw : ∀ i, A.halfSectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s) :
    s = toSection hp w :=
  Morrey.eq_toSection (two_lt_one_mul hp) hs hw

/-- **Injectivity.** Distinct elements of `W^{1,p}(V)` have distinct continuous
representatives. -/
theorem toSection_injective (hp : 2 < p) :
    Function.Injective (toSection hp : BorderedSobolevSection A p 1 → ∀ x, V x) :=
  Morrey.toSection_injective (two_lt_one_mul hp)

/-- The continuous representative of a `C¹` section, viewed as an element of `W^{1,p}(V)`, is the
section itself. The smoothness instances are stated at `(1 : ℕ)`, as in
`TauCeti.BorderedSobolevSection.ofContMDiffSection`. -/
@[simp]
theorem toSection_ofContMDiffSection [IsManifold closedUpperHalfPlaneModel (1 : ℕ) M]
    [ContMDiffVectorBundle (1 : ℕ) F V closedUpperHalfPlaneModel] (hp : 2 < p)
    (s : Cₛ^(1 : ℕ)⟮closedUpperHalfPlaneModel; F, V⟯) :
    toSection hp (ofContMDiffSection A p 1 s) = s :=
  Morrey.toSection_ofContMDiffSection (two_lt_one_mul hp) s

/-- Taking continuous representatives is additive. -/
@[simp]
theorem toSection_add (hp : 2 < p) (w v : BorderedSobolevSection A p 1) :
    toSection hp (w + v) = toSection hp w + toSection hp v :=
  Morrey.toSection_add (two_lt_one_mul hp) w v

/-- Taking continuous representatives commutes with real scalar multiplication. -/
@[simp]
theorem toSection_smul (hp : 2 < p) (c : ℝ) (w : BorderedSobolevSection A p 1) :
    toSection hp (c • w) = c • toSection hp w :=
  Morrey.toSection_smul (two_lt_one_mul hp) c w

/-- Taking continuous representatives, as a real-linear map from `W^{1,p}(V)` to sections. -/
def toSectionₗ (hp : 2 < p) : BorderedSobolevSection A p 1 →ₗ[ℝ] ∀ x, V x :=
  Morrey.toSectionₗ (two_lt_one_mul hp)

@[simp]
theorem toSectionₗ_apply (hp : 2 < p) (w : BorderedSobolevSection A p 1) :
    toSectionₗ hp w = toSection hp w :=
  Morrey.toSectionₗ_apply (two_lt_one_mul hp) w

/-- The continuous representative of `0` is the zero section. -/
@[simp]
theorem toSection_zero (hp : 2 < p) : toSection hp (0 : BorderedSobolevSection A p 1) = 0 :=
  Morrey.toSection_zero (two_lt_one_mul hp)

/-- Taking continuous representatives commutes with negation. -/
@[simp]
theorem toSection_neg (hp : 2 < p) (w : BorderedSobolevSection A p 1) :
    toSection hp (-w) = -toSection hp w :=
  Morrey.toSection_neg (two_lt_one_mul hp) w

/-- Taking continuous representatives commutes with subtraction. -/
@[simp]
theorem toSection_sub (hp : 2 < p) (w v : BorderedSobolevSection A p 1) :
    toSection hp (w - v) = toSection hp w - toSection hp v :=
  Morrey.toSection_sub (two_lt_one_mul hp) w v

/-- The chart expression in chart `i` of the continuous representative of an element of
`W^{1,p}(V)`, for `2 < p ≤ ∞`, on the closure of the interior of the chart image, as a continuous
linear map to the continuous functions on this compact set. The closure contains the points of the
chart image on the real axis. -/
def halfCoordL (hp : 2 < p) (i : Fin A.n) :
    BorderedSobolevSection A p 1 →L[ℝ] C(closure (A.halfImage i : Set ℂ), F) :=
  Morrey.halfCoordL (two_lt_one_mul hp) i

@[simp]
theorem halfCoordL_apply (hp : 2 < p) (i : Fin A.n) (w : BorderedSobolevSection A p 1)
    (z : closure (A.halfImage i : Set ℂ)) :
    halfCoordL hp i w z = A.halfCoord i (toSection hp w) z :=
  Morrey.halfCoordL_apply (two_lt_one_mul hp) i w z

/-- **Morrey's inequality for Sobolev sections over surfaces with boundary.** For `2 < p ≤ ∞`, the
chart expression in chart `i` of the continuous representative of an element `w` of `W^{1,p}(V)`
is bounded by a constant times the norm of `w`, on the closure of the interior of the chart image,
which contains the points of the chart image on the real axis. -/
theorem exists_norm_halfCoord_toSection_le (hp : 2 < p) (i : Fin A.n) :
    ∃ C : ℝ≥0, ∀ (w : BorderedSobolevSection A p 1), ∀ z ∈ closure (A.halfImage i : Set ℂ),
      ‖A.halfCoord i (toSection hp w) z‖ ≤ C * ‖w‖ :=
  Morrey.exists_norm_halfCoord_toSection_le (two_lt_one_mul hp) i

/-- The value of the continuous representative at a point depends continuously on the element of
`W^{1,p}(V)`. -/
theorem continuous_toSection_apply (hp : 2 < p) (x : M) :
    Continuous fun w : BorderedSobolevSection A p 1 ↦ toSection hp w x :=
  Morrey.continuous_toSection_apply (two_lt_one_mul hp) x

/-- Evaluation of the continuous representative at a point `x` of `M`, boundary points included,
as a continuous linear map from `W^{1,p}(V)`, for `2 < p ≤ ∞`, to the fibre of `V` at `x`. -/
def evalL (hp : 2 < p) (x : M) : BorderedSobolevSection A p 1 →L[ℝ] V x :=
  Morrey.evalL (two_lt_one_mul hp) x

@[simp]
theorem evalL_apply (hp : 2 < p) (x : M) (w : BorderedSobolevSection A p 1) :
    evalL hp x w = toSection hp w x :=
  Morrey.evalL_apply (two_lt_one_mul hp) x w

/-- The chart expressions of the continuous representative are, on the chart images and including
their points on the real axis, the representatives `TauCeti.halfPlanePreciseRepresentative` of the
chart expressions of any section whose coordinates are the chart data. -/
theorem eqOn_halfCoord_toSection (hp : 2 < p) {w : BorderedSobolevSection A p 1} {s : ∀ x, V x}
    (hs : ∀ i, A.halfSectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s)
    (i : Fin A.n) :
    EqOn (A.halfCoord i (toSection hp w)) (halfPlanePreciseRepresentative (A.halfCoord i s))
      (A.halfClosedImage i) := by
  have hu := memWkpLoc_halfCoord w hs i
  exact A.eqOn_halfClosedImage_of_ae_eq ((chartValueL_ae_eq_halfCoord_toSection hp w i).symm.trans
    ((hs i).trans (A.ae_eq_halfPlanePreciseRepresentative hu)))
    (A.continuousOn_halfCoord (continuous_toSection hp w) i)
    (A.continuousOn_halfPlanePreciseRepresentative hp hu)

/-- **Morrey's embedding for Sobolev sections over surfaces with boundary: Hölder continuity in
charts.** For `2 < p ≤ ∞`, the chart expression of the continuous representative of an element of
`W^{1,p}(V)` is Hölder continuous with exponent `1 - 2 / p` on every compact subset of the chart
image, which may contain points of the real axis. -/
theorem exists_holderOnWith_halfCoord_toSection (hp : 2 < p) (w : BorderedSobolevSection A p 1)
    (i : Fin A.n) {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ A.halfClosedImage i) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - 2 / p).toNNReal
      (A.halfCoord i (toSection hp w)) K := by
  obtain ⟨s, hs, hmem⟩ := exists_section_memWkpLoc w
  have hu := hmem i
  rw [A.halfClosedImage_eq_inter] at hu
  obtain ⟨C, hC⟩ := hu.exists_holderOnWith_halfPlanePreciseRepresentative_of_isCompact hp hK
    (hKi.trans (A.halfClosedImage_eq_inter i).subset)
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  rw [eqOn_halfCoord_toSection hp hs i (hKi hx), eqOn_halfCoord_toSection hp hs i (hKi hy)]
  exact hC x hx y hy

end BorderedSobolevSection

end Morrey

end TauCeti
