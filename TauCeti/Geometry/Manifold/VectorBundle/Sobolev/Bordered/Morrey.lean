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

Let `M` be a `C¹` manifold modelled on the closed upper half-plane `ClosedUpperHalfPlane`, for
instance a surface with boundary, let `V → M` be a real vector bundle with finite-dimensional model
fibre `F`, let `A` be a finite bundle atlas and let `2 < p ≤ ∞`. This file proves that every element
`w` of the Sobolev space `W^{1,p}(V)` of `TauCeti.BorderedSobolevSection A p 1` has a unique
continuous representative: there is exactly one continuous section `s` of `V` whose coordinates in
every chart `i` of `A` agree almost everywhere on the interior `A.halfImage i` of the chart image
with the chart data of `w`
(`TauCeti.BorderedSobolevSection.existsUnique_continuous_ae_eq_halfCoord`). It is
`TauCeti.BorderedSobolevSection.toSection`, and its chart expressions are Hölder continuous with
exponent `1 - 2 / p` on compact subsets of the chart images, which may meet the real axis
(`TauCeti.BorderedSobolevSection.exists_holderOnWith_halfCoord_toSection`). In particular every
element of `W^{1,p}(V)` has well-defined values at the boundary points of `M`, and these values
depend continuously on the element (`TauCeti.BorderedSobolevSection.evalL`).

For every natural order `k` with `2 < k p`, the same continuous representative and bounded
evaluation are available through `TauCeti.BorderedSobolevSection.toSectionOfTwoLtMul` and
`TauCeti.BorderedSobolevSection.evalLOfTwoLtMul`. This uses higher-order Morrey continuity
on each chart and preserves the representative when lowering to another order in the same
range. For example, it applies at `k = 2` and `p = 3 / 2`.

The proof is local and follows the boundaryless case `TauCeti.SobolevSection.toSection`. An element
`w` consists of the components of some section `s`, defined only up to null sets, whose chart
expression `A.halfCoord i s` lies in `MemWkpLoc p (A.halfClosedImage i) 1`
(`TauCeti.BorderedSobolevSection.memWkpLoc_halfCoord`). By Morrey's embedding up to the real axis
its representative `gᵢ = TauCeti.halfPlanePreciseRepresentative (A.halfCoord i s)` is continuous on
the chart image `A.halfClosedImage i`, real-axis points included, and agrees with `A.halfCoord i s`
almost everywhere there. The coordinates of `s` in two charts are related by the coordinate change
of the bundle; since chart transitions preserve null sets, the representatives `gᵢ` satisfy the
same relation almost everywhere on the interiors of the overlaps, hence everywhere there by
continuity, and then also at the points of the overlaps on the real axis, which are limits of
interior points. Therefore the `gᵢ` glue to a continuous section
(`TauCeti.FiniteBundleAtlas.exists_continuous_halfCoord_eqOn`). Uniqueness holds because two
continuous sections whose chart expressions agree almost everywhere on the interiors of the chart
images are equal (`TauCeti.FiniteBundleAtlas.eq_of_continuous_of_halfCoord_ae_eq`).

Continuity of the values is proved chart by chart with the closed graph theorem. The chart
expression of the continuous representative extends continuously to the closure of the interior
`A.halfImage i` of the chart image, a compact set
(`TauCeti.FiniteBundleAtlas.continuousOn_halfCoord_closure_halfImage`), and restricting to it gives
a linear map from `W^{1,p}(V)` to the Banach space of continuous functions on that compact set. If
`wₙ → w` and the restrictions converge uniformly to `g`, then the chart data converge in `Lᵖ`, so a
subsequence converges almost everywhere, and `g` agrees with the chart expression of the
representative of `w` almost everywhere on `A.halfImage i`. Both are continuous, so they agree on
its closure, which contains the points of the chart image on the real axis.

## Main definitions

* `TauCeti.BorderedSobolevSection.halfCoordL`: the chart expression of the continuous
  representative in chart `i`, as a continuous linear map to continuous functions on the closure
  of the chart image.
* `TauCeti.BorderedSobolevSection.evalL`: evaluation of the continuous representative at a point,
  boundary points included, as a continuous linear map.

## Main results

* `TauCeti.BorderedSobolevSection.existsUnique_continuous_ae_eq_halfCoord_of_two_lt_mul`:
  uniqueness of the continuous representative of any bordered Sobolev section with `2 < k p`.
* `TauCeti.BorderedSobolevSection.toSectionOfTwoLtMul_lowerOrdersL`: compatibility of the
  continuous representative with lowering the Sobolev order.
* `TauCeti.BorderedSobolevSection.existsUnique_continuous_ae_eq_halfCoord`: an element of
  `W^{1,p}(V)`, for `p > 2`, has a unique continuous representative.
* `TauCeti.BorderedSobolevSection.toSection`: that continuous section; it is linear in the element
  of `W^{1,p}(V)`, and `TauCeti.BorderedSobolevSection.toSectionₗ` packages it as a real-linear map.
* `TauCeti.BorderedSobolevSection.toSection_injective`: distinct elements have distinct continuous
  representatives, and `TauCeti.BorderedSobolevSection.toSection_ofContMDiffSection`: a `C¹`
  section is its own continuous representative.
* `TauCeti.BorderedSobolevSection.exists_holderOnWith_halfCoord_toSection`: its chart expressions
  are `(1 - 2 / p)`-Hölder on compact subsets of the chart images, up to the real axis.
* `TauCeti.BorderedSobolevSection.exists_norm_halfCoord_toSection_le`: the chart expressions of
  the continuous representative are bounded by a constant times the Sobolev norm, up to the real
  axis.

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

section HigherOrder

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
theorem existsUnique_continuous_ae_eq_halfCoord_of_two_lt_mul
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
(`TauCeti.BorderedSobolevSection.existsUnique_continuous_ae_eq_halfCoord_of_two_lt_mul`).
Its values at the boundary points of `M` are the boundary values of the element. -/
def toSectionOfTwoLtMul (hkp : 2 < (k : ℝ≥0∞) * p) (w : BorderedSobolevSection A p k) : ∀ x, V x :=
  (existsUnique_continuous_ae_eq_halfCoord_of_two_lt_mul hkp w).exists.choose

/-- The continuous representative is a continuous section. -/
theorem continuous_toSectionOfTwoLtMul (hkp : 2 < (k : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p k) :
    Continuous fun x ↦ TotalSpace.mk' F x (toSectionOfTwoLtMul hkp w x) :=
  (existsUnique_continuous_ae_eq_halfCoord_of_two_lt_mul hkp w).exists.choose_spec.1

/-- The chart data of an element of `W^{k,p}(V)` are the chart expressions of its continuous
representative, almost everywhere. -/
theorem chartValueL_ae_eq_halfCoord_toSectionOfTwoLtMul (hkp : 2 < (k : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p k) (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume p k i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i (toSectionOfTwoLtMul hkp w) :=
  (existsUnique_continuous_ae_eq_halfCoord_of_two_lt_mul hkp w).exists.choose_spec.2 i

/-- **Uniqueness of the continuous representative.** A continuous section whose chart
expressions agree almost everywhere with the chart data of `w` is the continuous representative
of `w`. -/
theorem eq_toSectionOfTwoLtMul (hkp : 2 < (k : ℝ≥0∞) * p)
    {w : BorderedSobolevSection A p k} {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hw : ∀ i, A.halfSectionChartData.chartValueL volume p k i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s) :
    s = toSectionOfTwoLtMul hkp w :=
  (existsUnique_continuous_ae_eq_halfCoord_of_two_lt_mul hkp w).unique ⟨hs, hw⟩
    ⟨continuous_toSectionOfTwoLtMul hkp w, chartValueL_ae_eq_halfCoord_toSectionOfTwoLtMul hkp w⟩

/-- The chart data of an element of `W^{k,p}(V)` are, almost everywhere, the readings of its
continuous representative in the chart data `A.halfSectionChartData`. -/
private theorem chartValueL_ae_eq_coord_toSectionOfTwoLtMul (hkp : 2 < (k : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p k) (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume p k i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)]
        A.halfSectionChartData.coord i (toSectionOfTwoLtMul hkp w) :=
  (chartValueL_ae_eq_halfCoord_toSectionOfTwoLtMul hkp w i).trans
    (A.halfSectionChartData_coord_ae_eq i _).symm

/-- **Injectivity.** Distinct elements of `W^{k,p}(V)` have distinct continuous
representatives. -/
theorem toSectionOfTwoLtMul_injective (hkp : 2 < (k : ℝ≥0∞) * p) :
    Function.Injective (toSectionOfTwoLtMul hkp : BorderedSobolevSection A p k → ∀ x, V x) :=
  fun w w' h ↦ SectionChartData.eq_of_ae_eq_coord
    (chartValueL_ae_eq_coord_toSectionOfTwoLtMul hkp w)
    (h ▸ chartValueL_ae_eq_coord_toSectionOfTwoLtMul hkp w')

/-- The continuous representative of a `Cᵏ` section, viewed as an element of `W^{k,p}(V)`, is the
section itself. The smoothness instances are stated at `k`, as in
`TauCeti.BorderedSobolevSection.ofContMDiffSection`. -/
@[simp]
theorem toSectionOfTwoLtMul_ofContMDiffSection [IsManifold closedUpperHalfPlaneModel (k : ℕ) M]
    [ContMDiffVectorBundle (k : ℕ) F V closedUpperHalfPlaneModel] (hkp : 2 < (k : ℝ≥0∞) * p)
    (s : Cₛ^(k : ℕ)⟮closedUpperHalfPlaneModel; F, V⟯) :
    toSectionOfTwoLtMul hkp (ofContMDiffSection A p k s) = s :=
  (eq_toSectionOfTwoLtMul hkp s.contMDiff.continuous
    (chartValueL_ofContMDiffSection_ae A p k s)).symm

/-- Taking continuous representatives is additive. -/
@[simp]
theorem toSectionOfTwoLtMul_add (hkp : 2 < (k : ℝ≥0∞) * p) (w v : BorderedSobolevSection A p k) :
    toSectionOfTwoLtMul hkp (w + v) = toSectionOfTwoLtMul hkp w + toSectionOfTwoLtMul hkp v := by
  refine (eq_toSectionOfTwoLtMul hkp ?_ fun (i : Fin A.n) ↦ ?_).symm
  · exact contMDiff_zero_iff.1 (ContMDiff.add_section (I := closedUpperHalfPlaneModel)
      (contMDiff_zero_iff.2 (continuous_toSectionOfTwoLtMul hkp w))
      (contMDiff_zero_iff.2 (continuous_toSectionOfTwoLtMul hkp v)))
  · filter_upwards [Lp.coeFn_add (A.halfSectionChartData.chartValueL volume p k i w)
        (A.halfSectionChartData.chartValueL volume p k i v),
      chartValueL_ae_eq_coord_toSectionOfTwoLtMul hkp w i,
      chartValueL_ae_eq_coord_toSectionOfTwoLtMul hkp v i,
      ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz hw hv hzU
    rw [AddMemClass.coe_add, map_add, hz, Pi.add_apply, hw, hv,
      ← A.halfSectionChartData.coord_add i _ _ z hzU, A.halfSectionChartData_coord_of_mem _ hzU]

/-- Taking continuous representatives commutes with real scalar multiplication. -/
@[simp]
theorem toSectionOfTwoLtMul_smul (hkp : 2 < (k : ℝ≥0∞) * p) (c : ℝ)
    (w : BorderedSobolevSection A p k) :
    toSectionOfTwoLtMul hkp (c • w) = c • toSectionOfTwoLtMul hkp w := by
  refine (eq_toSectionOfTwoLtMul hkp ?_ fun (i : Fin A.n) ↦ ?_).symm
  · exact contMDiff_zero_iff.1 (ContMDiff.const_smul_section (I := closedUpperHalfPlaneModel)
      (a := c) (contMDiff_zero_iff.2 (continuous_toSectionOfTwoLtMul hkp w)))
  · filter_upwards [Lp.coeFn_smul c (A.halfSectionChartData.chartValueL volume p k i w),
      chartValueL_ae_eq_coord_toSectionOfTwoLtMul hkp w i,
      ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz hw hzU
    rw [SetLike.val_smul, map_smul, hz, Pi.smul_apply, hw,
      ← A.halfSectionChartData.coord_smul i _ _ z hzU, A.halfSectionChartData_coord_of_mem _ hzU]

/-- Taking continuous representatives, as a real-linear map from `W^{k,p}(V)` to sections. -/
def toSectionOfTwoLtMulₗ (hkp : 2 < (k : ℝ≥0∞) * p) :
    BorderedSobolevSection A p k →ₗ[ℝ] ∀ x, V x where
  toFun := toSectionOfTwoLtMul hkp
  map_add' := toSectionOfTwoLtMul_add hkp
  map_smul' := toSectionOfTwoLtMul_smul hkp

@[simp]
theorem toSectionOfTwoLtMulₗ_apply (hkp : 2 < (k : ℝ≥0∞) * p) (w : BorderedSobolevSection A p k) :
    toSectionOfTwoLtMulₗ hkp w = toSectionOfTwoLtMul hkp w :=
  (rfl)

/-- The continuous representative of `0` is the zero section. -/
@[simp]
theorem toSectionOfTwoLtMul_zero (hkp : 2 < (k : ℝ≥0∞) * p) :
    toSectionOfTwoLtMul hkp (0 : BorderedSobolevSection A p k) = 0 :=
  map_zero (toSectionOfTwoLtMulₗ hkp)

/-- Taking continuous representatives commutes with negation. -/
@[simp]
theorem toSectionOfTwoLtMul_neg (hkp : 2 < (k : ℝ≥0∞) * p) (w : BorderedSobolevSection A p k) :
    toSectionOfTwoLtMul hkp (-w) = -toSectionOfTwoLtMul hkp w :=
  map_neg (toSectionOfTwoLtMulₗ hkp) w

/-- Taking continuous representatives commutes with subtraction. -/
@[simp]
theorem toSectionOfTwoLtMul_sub (hkp : 2 < (k : ℝ≥0∞) * p) (w v : BorderedSobolevSection A p k) :
    toSectionOfTwoLtMul hkp (w - v) = toSectionOfTwoLtMul hkp w - toSectionOfTwoLtMul hkp v :=
  map_sub (toSectionOfTwoLtMulₗ hkp) w v

/-- On the closure of the interior of the chart image, the chart expression of the continuous
representative is additive in the element of `W^{k,p}(V)`. -/
private theorem halfCoord_toSectionOfTwoLtMul_add (hkp : 2 < (k : ℝ≥0∞) * p) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ closure (A.halfImage i : Set ℂ)) (w v : BorderedSobolevSection A p k) :
    A.halfCoord i (toSectionOfTwoLtMul hkp (w + v)) z =
      A.halfCoord i (toSectionOfTwoLtMul hkp w) z +
        A.halfCoord i (toSectionOfTwoLtMul hkp v) z := by
  simp only [A.halfCoord_eq_continuousLinearMapAt hz, toSectionOfTwoLtMul_add,
    Pi.add_apply, map_add]

/-- On the closure of the interior of the chart image, the chart expression of the continuous
representative is homogeneous in the element of `W^{k,p}(V)`. -/
private theorem halfCoord_toSectionOfTwoLtMul_smul (hkp : 2 < (k : ℝ≥0∞) * p) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ closure (A.halfImage i : Set ℂ)) (c : ℝ) (w : BorderedSobolevSection A p k) :
    A.halfCoord i (toSectionOfTwoLtMul hkp (c • w)) z =
      c • A.halfCoord i (toSectionOfTwoLtMul hkp w) z := by
  simp only [A.halfCoord_eq_continuousLinearMapAt hz, toSectionOfTwoLtMul_smul,
    Pi.smul_apply, map_smul]

/-- The chart expression in chart `i` of the continuous representative, restricted to the closure
of the interior of the chart image, as a linear map to continuous functions. -/
private def halfCoordOfTwoLtMulₗ (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) :
    BorderedSobolevSection A p k →ₗ[ℝ] C(closure (A.halfImage i : Set ℂ), F) where
  toFun w := ⟨fun z ↦ A.halfCoord i (toSectionOfTwoLtMul hkp w) z,
    continuousOn_iff_continuous_domRestrict.1
      (A.continuousOn_halfCoord_closure_halfImage (continuous_toSectionOfTwoLtMul hkp w) i)⟩
  map_add' w v := ContinuousMap.ext fun z ↦ halfCoord_toSectionOfTwoLtMul_add hkp z.property w v
  map_smul' c w := ContinuousMap.ext fun z ↦ halfCoord_toSectionOfTwoLtMul_smul hkp z.property c w

private theorem halfCoordOfTwoLtMulₗ_apply (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n)
    (w : BorderedSobolevSection A p k) (z : closure (A.halfImage i : Set ℂ)) :
    halfCoordOfTwoLtMulₗ hkp i w z = A.halfCoord i (toSectionOfTwoLtMul hkp w) z :=
  rfl

/-- If `wₙ → w` in `W^{k,p}(V)` and the chart expressions in chart `i` of the continuous
representatives of `wₙ` converge to `y` at almost every point of the interior of the chart image,
then `y` is the chart expression of the continuous representative of `w` there. -/
private theorem ae_eq_halfCoord_toSectionOfTwoLtMul_of_tendsto
    (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) {u : ℕ → BorderedSobolevSection A p k}
    {w : BorderedSobolevSection A p k} {y : ℂ → F}
    (hu : Tendsto u atTop (𝓝 w))
    (hy : ∀ z ∈ A.halfImage i,
      Tendsto (fun n ↦ A.halfCoord i (toSectionOfTwoLtMul hkp (u n)) z) atTop (𝓝 (y z))) :
    y =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i (toSectionOfTwoLtMul hkp w) := by
  have hL := (((A.halfSectionChartData.chartValueL volume p k i).continuous.comp
    continuous_subtypeVal).tendsto w).comp hu
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  filter_upwards [hae,
    ae_all_iff.2 fun n ↦ chartValueL_ae_eq_halfCoord_toSectionOfTwoLtMul hkp (u n) i,
    chartValueL_ae_eq_halfCoord_toSectionOfTwoLtMul hkp w i,
    ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz hn hw hzU
  simp only [Function.comp_apply, hn, hw] at hz
  exact tendsto_nhds_unique ((hy z hzU).comp hns.tendsto_atTop) hz

/-- The restriction of the chart expression of the continuous representative is continuous, by
the closed graph theorem. -/
private theorem continuous_halfCoordOfTwoLtMulₗ (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) :
    Continuous (halfCoordOfTwoLtMulₗ (A := A) hkp i) := by
  classical
  have := isCompact_iff_compactSpace.1 (A.isCompact_closure_halfImage i)
  refine (halfCoordOfTwoLtMulₗ hkp i).continuous_of_seq_closed_graph fun u w g hu hg ↦ ?_
  let G : ℂ → F := fun z ↦ if h : z ∈ closure (A.halfImage i : Set ℂ) then g ⟨z, h⟩ else 0
  have hGK : (closure (A.halfImage i : Set ℂ)).domRestrict G = g := by
    ext z
    simp only [domRestrict_apply, G, dite_eq_left z.property]
  have hG : ContinuousOn G (closure (A.halfImage i : Set ℂ)) :=
    continuousOn_iff_continuous_domRestrict.2 (hGK ▸ g.continuous)
  have hcont := A.continuousOn_halfCoord_closure_halfImage (continuous_toSectionOfTwoLtMul hkp w) i
  have hae : G =ᵐ[volume.restrict (A.halfImage i : Set ℂ)]
      A.halfCoord i (toSectionOfTwoLtMul hkp w) := by
    refine ae_eq_halfCoord_toSectionOfTwoLtMul_of_tendsto hkp i hu fun z hz ↦ ?_
    have hzK : z ∈ closure (A.halfImage i : Set ℂ) := subset_closure hz
    have h := ((continuous_eval_const (⟨z, hzK⟩ : closure (A.halfImage i : Set ℂ))).tendsto
      g).comp hg
    simp only [G, dite_eq_left hzK]
    exact h
  have heq := (Measure.eqOn_open_of_ae_eq hae (A.halfImage i).isOpen (hG.mono subset_closure)
    (hcont.mono subset_closure)).of_subset_closure hG hcont subset_closure subset_rfl
  ext z
  rw [halfCoordOfTwoLtMulₗ_apply, ← heq z.property, ← hGK, domRestrict_apply]

/-- The chart expression in chart `i` of the continuous representative of an element of
`W^{k,p}(V)`, for `2 < k p`, on the closure of the interior of the chart image, as a continuous
linear map to the continuous functions on this compact set. The closure contains the points of the
chart image on the real axis. -/
def halfCoordLOfTwoLtMul (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) :
    BorderedSobolevSection A p k →L[ℝ] C(closure (A.halfImage i : Set ℂ), F) where
  toLinearMap := halfCoordOfTwoLtMulₗ hkp i
  cont := continuous_halfCoordOfTwoLtMulₗ hkp i

@[simp]
theorem halfCoordLOfTwoLtMul_apply (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n)
    (w : BorderedSobolevSection A p k) (z : closure (A.halfImage i : Set ℂ)) :
    halfCoordLOfTwoLtMul hkp i w z = A.halfCoord i (toSectionOfTwoLtMul hkp w) z :=
  (rfl)

/-- **Morrey's inequality for Sobolev sections over surfaces with boundary.** For `2 < k p`, the
chart expression in chart `i` of the continuous representative of an element `w` of `W^{k,p}(V)`
is bounded by a constant times the norm of `w`, on the closure of the interior of the chart image,
which contains the points of the chart image on the real axis. -/
theorem exists_norm_halfCoord_toSectionOfTwoLtMul_le (hkp : 2 < (k : ℝ≥0∞) * p) (i : Fin A.n) :
    ∃ C : ℝ≥0, ∀ (w : BorderedSobolevSection A p k), ∀ z ∈ closure (A.halfImage i : Set ℂ),
      ‖A.halfCoord i (toSectionOfTwoLtMul hkp w) z‖ ≤ C * ‖w‖ := by
  have := isCompact_iff_compactSpace.1 (A.isCompact_closure_halfImage i)
  refine ⟨‖halfCoordLOfTwoLtMul (A := A) hkp i‖₊, fun w z hz ↦ ?_⟩
  have h := ((halfCoordLOfTwoLtMul hkp i w).norm_coe_le_norm ⟨z, hz⟩).trans
    ((halfCoordLOfTwoLtMul hkp i).le_opNorm w)
  rwa [halfCoordLOfTwoLtMul_apply] at h

/-- The value of the continuous representative at a point depends continuously on the element of
`W^{k,p}(V)`. -/
theorem continuous_toSectionOfTwoLtMul_apply (hkp : 2 < (k : ℝ≥0∞) * p) (x : M) :
    Continuous fun w : BorderedSobolevSection A p k ↦ toSectionOfTwoLtMul hkp w x := by
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hb := A.dom_subset_baseSet i hx
  have hz : (A.chart i x : ℂ) ∈ closure (A.halfImage i : Set ℂ) :=
    A.halfClosedImage_subset_closure_halfImage i
      (A.coe_mem_halfClosedImage.2 (A.mem_image.2 ⟨x, hx, rfl⟩))
  set e := (A.triv i).continuousLinearEquivAt ℝ x hb
  have h (w : BorderedSobolevSection A p k) :
      toSectionOfTwoLtMul hkp w x = e.symm (halfCoordLOfTwoLtMul hkp i w ⟨_, hz⟩) := by
    rw [halfCoordLOfTwoLtMul_apply, A.halfCoord_coe_chart _ hx]
    exact (e.symm_apply_apply _).symm
  simp only [h]
  exact e.symm.continuous.comp ((continuous_eval_const _).comp
    (halfCoordLOfTwoLtMul hkp i).continuous)

/-- Evaluation of the continuous representative at a point `x` of `M`, boundary points included,
as a continuous linear map from `W^{k,p}(V)`, for `2 < k p`, to the fibre of `V` at `x`. -/
def evalLOfTwoLtMul (hkp : 2 < (k : ℝ≥0∞) * p) (x : M) :
    BorderedSobolevSection A p k →L[ℝ] V x where
  toFun w := toSectionOfTwoLtMul hkp w x
  map_add' w v := by rw [toSectionOfTwoLtMul_add, Pi.add_apply]
  map_smul' c w := by rw [toSectionOfTwoLtMul_smul, Pi.smul_apply, RingHom.id_apply]
  cont := continuous_toSectionOfTwoLtMul_apply hkp x

@[simp]
theorem evalLOfTwoLtMul_apply (hkp : 2 < (k : ℝ≥0∞) * p) (x : M)
    (w : BorderedSobolevSection A p k) :
    evalLOfTwoLtMul hkp x w = toSectionOfTwoLtMul hkp w x :=
  (rfl)

/-- Lowering the Sobolev order preserves the continuous representative when both orders lie
in the Morrey range. -/
theorem toSectionOfTwoLtMul_lowerOrdersL {d : ℕ}
    (hkp : 2 < (k : ℝ≥0∞) * p) (hhigh : 2 < ((k + d : ℕ) : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p (k + d)) :
    toSectionOfTwoLtMul hkp (A.halfSectionChartData.lowerOrdersL volume p k d w) =
      toSectionOfTwoLtMul hhigh w := by
  refine (eq_toSectionOfTwoLtMul hkp (continuous_toSectionOfTwoLtMul hhigh w) fun i ↦ ?_).symm
  rw [SectionChartData.chartValueL_lowerOrdersL]
  exact chartValueL_ae_eq_halfCoord_toSectionOfTwoLtMul hhigh w i

end HigherOrder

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
  existsUnique_continuous_ae_eq_halfCoord_of_two_lt_mul (two_lt_one_mul hp) w

/-- The continuous representative of an element of `W^{1,p}(V)`, for `2 < p ≤ ∞`: the unique
continuous section whose chart expressions agree almost everywhere with the chart data
(`TauCeti.BorderedSobolevSection.existsUnique_continuous_ae_eq_halfCoord`). Its values at the
boundary points of `M` are the boundary values of the element. -/
def toSection (hp : 2 < p) (w : BorderedSobolevSection A p 1) : ∀ x, V x :=
  toSectionOfTwoLtMul (two_lt_one_mul hp) w

/-- The continuous representative is a continuous section. -/
theorem continuous_toSection (hp : 2 < p) (w : BorderedSobolevSection A p 1) :
    Continuous fun x ↦ TotalSpace.mk' F x (toSection hp w x) :=
  continuous_toSectionOfTwoLtMul (two_lt_one_mul hp) w

/-- The chart data of an element of `W^{1,p}(V)` are the chart expressions of its continuous
representative, almost everywhere. -/
theorem chartValueL_ae_eq_halfCoord_toSection (hp : 2 < p) (w : BorderedSobolevSection A p 1)
    (i : Fin A.n) :
    A.halfSectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i (toSection hp w) :=
  chartValueL_ae_eq_halfCoord_toSectionOfTwoLtMul (two_lt_one_mul hp) w i

/-- **Uniqueness of the continuous representative.** A continuous section whose chart
expressions agree almost everywhere with the chart data of `w` is the continuous representative
of `w`. -/
theorem eq_toSection (hp : 2 < p) {w : BorderedSobolevSection A p 1} {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hw : ∀ i, A.halfSectionChartData.chartValueL volume p 1 i w
      =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i s) :
    s = toSection hp w :=
  eq_toSectionOfTwoLtMul (two_lt_one_mul hp) hs hw

/-- **Injectivity.** Distinct elements of `W^{1,p}(V)` have distinct continuous
representatives. -/
theorem toSection_injective (hp : 2 < p) :
    Function.Injective (toSection hp : BorderedSobolevSection A p 1 → ∀ x, V x) :=
  toSectionOfTwoLtMul_injective (two_lt_one_mul hp)

/-- The continuous representative of a `C¹` section, viewed as an element of `W^{1,p}(V)`, is the
section itself. The smoothness instances are stated at `(1 : ℕ)`, as in
`TauCeti.BorderedSobolevSection.ofContMDiffSection`. -/
@[simp]
theorem toSection_ofContMDiffSection [IsManifold closedUpperHalfPlaneModel (1 : ℕ) M]
    [ContMDiffVectorBundle (1 : ℕ) F V closedUpperHalfPlaneModel] (hp : 2 < p)
    (s : Cₛ^(1 : ℕ)⟮closedUpperHalfPlaneModel; F, V⟯) :
    toSection hp (ofContMDiffSection A p 1 s) = s :=
  toSectionOfTwoLtMul_ofContMDiffSection (two_lt_one_mul hp) s

/-- Taking continuous representatives is additive. -/
@[simp]
theorem toSection_add (hp : 2 < p) (w v : BorderedSobolevSection A p 1) :
    toSection hp (w + v) = toSection hp w + toSection hp v :=
  toSectionOfTwoLtMul_add (two_lt_one_mul hp) w v

/-- Taking continuous representatives commutes with real scalar multiplication. -/
@[simp]
theorem toSection_smul (hp : 2 < p) (c : ℝ) (w : BorderedSobolevSection A p 1) :
    toSection hp (c • w) = c • toSection hp w :=
  toSectionOfTwoLtMul_smul (two_lt_one_mul hp) c w

/-- Taking continuous representatives, as a real-linear map from `W^{1,p}(V)` to sections. -/
def toSectionₗ (hp : 2 < p) : BorderedSobolevSection A p 1 →ₗ[ℝ] ∀ x, V x :=
  toSectionOfTwoLtMulₗ (two_lt_one_mul hp)

@[simp]
theorem toSectionₗ_apply (hp : 2 < p) (w : BorderedSobolevSection A p 1) :
    toSectionₗ hp w = toSection hp w :=
  toSectionOfTwoLtMulₗ_apply (two_lt_one_mul hp) w

/-- The continuous representative of `0` is the zero section. -/
@[simp]
theorem toSection_zero (hp : 2 < p) : toSection hp (0 : BorderedSobolevSection A p 1) = 0 :=
  toSectionOfTwoLtMul_zero (two_lt_one_mul hp)

/-- Taking continuous representatives commutes with negation. -/
@[simp]
theorem toSection_neg (hp : 2 < p) (w : BorderedSobolevSection A p 1) :
    toSection hp (-w) = -toSection hp w :=
  toSectionOfTwoLtMul_neg (two_lt_one_mul hp) w

/-- Taking continuous representatives commutes with subtraction. -/
@[simp]
theorem toSection_sub (hp : 2 < p) (w v : BorderedSobolevSection A p 1) :
    toSection hp (w - v) = toSection hp w - toSection hp v :=
  toSectionOfTwoLtMul_sub (two_lt_one_mul hp) w v

/-- The chart expression in chart `i` of the continuous representative of an element of
`W^{1,p}(V)`, for `2 < p ≤ ∞`, on the closure of the interior of the chart image, as a continuous
linear map to the continuous functions on this compact set. The closure contains the points of the
chart image on the real axis. -/
def halfCoordL (hp : 2 < p) (i : Fin A.n) :
    BorderedSobolevSection A p 1 →L[ℝ] C(closure (A.halfImage i : Set ℂ), F) :=
  halfCoordLOfTwoLtMul (two_lt_one_mul hp) i

@[simp]
theorem halfCoordL_apply (hp : 2 < p) (i : Fin A.n) (w : BorderedSobolevSection A p 1)
    (z : closure (A.halfImage i : Set ℂ)) :
    halfCoordL hp i w z = A.halfCoord i (toSection hp w) z :=
  halfCoordLOfTwoLtMul_apply (two_lt_one_mul hp) i w z

/-- **Morrey's inequality for Sobolev sections over surfaces with boundary.** For `2 < p ≤ ∞`, the
chart expression in chart `i` of the continuous representative of an element `w` of `W^{1,p}(V)`
is bounded by a constant times the norm of `w`, on the closure of the interior of the chart image,
which contains the points of the chart image on the real axis. -/
theorem exists_norm_halfCoord_toSection_le (hp : 2 < p) (i : Fin A.n) :
    ∃ C : ℝ≥0, ∀ (w : BorderedSobolevSection A p 1), ∀ z ∈ closure (A.halfImage i : Set ℂ),
      ‖A.halfCoord i (toSection hp w) z‖ ≤ C * ‖w‖ :=
  exists_norm_halfCoord_toSectionOfTwoLtMul_le (two_lt_one_mul hp) i

/-- The value of the continuous representative at a point depends continuously on the element of
`W^{1,p}(V)`. -/
theorem continuous_toSection_apply (hp : 2 < p) (x : M) :
    Continuous fun w : BorderedSobolevSection A p 1 ↦ toSection hp w x :=
  continuous_toSectionOfTwoLtMul_apply (two_lt_one_mul hp) x

/-- Evaluation of the continuous representative at a point `x` of `M`, boundary points included,
as a continuous linear map from `W^{1,p}(V)`, for `2 < p ≤ ∞`, to the fibre of `V` at `x`. -/
def evalL (hp : 2 < p) (x : M) : BorderedSobolevSection A p 1 →L[ℝ] V x :=
  evalLOfTwoLtMul (two_lt_one_mul hp) x

@[simp]
theorem evalL_apply (hp : 2 < p) (x : M) (w : BorderedSobolevSection A p 1) :
    evalL hp x w = toSection hp w x :=
  evalLOfTwoLtMul_apply (two_lt_one_mul hp) x w

/-- At order one the higher-order Morrey representative is the existing representative. -/
theorem toSectionOfTwoLtMul_one (hp : 2 < p) (hkp : 2 < ((1 : ℕ) : ℝ≥0∞) * p)
    (w : BorderedSobolevSection A p 1) : toSectionOfTwoLtMul hkp w = toSection hp w :=
  (eq_toSectionOfTwoLtMul hkp (continuous_toSection hp w)
    (chartValueL_ae_eq_halfCoord_toSection hp w)).symm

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
