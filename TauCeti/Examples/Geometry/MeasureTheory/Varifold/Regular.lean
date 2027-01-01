/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.HalfLine
public import TauCeti.Geometry.MeasureTheory.Varifold.Current.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.Varifold
public import TauCeti.Geometry.MeasureTheory.Varifold.Regular
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.LinearAlgebra.Ray
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.NormedSpace
import TauCeti.Geometry.MeasureTheory.Rectifiable.EmbeddedSubmanifold
import TauCeti.Geometry.MeasureTheory.Varifold.Constancy
import TauCeti.Geometry.MeasureTheory.Varifold.StationaryExamples
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Checks for the regular and the singular set of a varifold

* **Lines.** The varifold of a line through `0`, with any nonzero constant multiplicity, for
  instance `1/2`, is regular at every point of the line
  (`TauCeti.Examples.VarifoldRegular.regularSet_smul_lineVarifold`): regularity of the support
  ignores the multiplicity.
* **Two crossing lines** through `0` have singular set `{0}`, for every class `r ≥ 1`
  (`TauCeti.Examples.VarifoldRegular.singularSet_crossingLines`).
* **The triple junction**, three half-lines from `0` in directions `a`, `b` and `-(a + b)`, has
  singular set `{0}`, for every class `r ≥ 1`
  (`TauCeti.Examples.VarifoldRegular.singularSet_tripleJunction`).
* **The classes differ.** The varifold `v(Σ, 1)` on an open `W ⊆ ℝ²`, for `Σ` the graph of
  `t ↦ |t|^{3/2}`, is `C^1`-regular at every point of its support
  (`TauCeti.Examples.VarifoldRegular.regularSet_one_powGraphVarifold`). If `0 ∈ W`, for instance for
  `W = ℝ²` or `W = (-1, 1) × ℝ`, then `0` is not `C^2`-regular
  (`TauCeti.Examples.VarifoldRegular.zero_mem_singularSet_two_powGraphVarifold`).
* **Crossing lines with multiplicities one and two.** The varifold `V = v(ℝa, 1) + v(ℝb, 2)`, for
  linearly independent unit vectors `a` and `b`, is stationary
  (`TauCeti.Examples.VarifoldRegular.isStationary_weightedCross`), and its support meets every
  convex open `U ∋ 0`, for instance a ball about a point `x ∈ ℝa`, `x ≠ 0`, that contains `0`, in a
  connected set (`TauCeti.Examples.VarifoldRegular.isConnected_support_weightedCross_inter`). But on
  such a `U` the multiplicity is not constant
  (`TauCeti.Examples.VarifoldRegular.restrictOpens_weightedCross_ne`), although `x` is a regular
  point of `V` (`TauCeti.Examples.VarifoldRegular.mem_regularSet_weightedCross`). So connectedness
  of `spt ‖V‖ ∩ U` does not suffice in the theorem on constant multiplicity
  `Euclidean.IsStationary.exists_restrictOpens_eq_rectifiableVarifold`. On a convex open `U` that
  misses `ℝb` the theorem applies and gives the constant `1`
  (`TauCeti.Examples.VarifoldRegular.restrictOpens_weightedCross_eq`).
-/

open Euclidean Filter MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal

public noncomputable section

namespace TauCeti.Examples.VarifoldRegular

/-! ### Lines and half-lines -/

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ∞ω} {a b : E}

/-- **The triple junction**: the three half-lines from `0` in directions `a`, `b` and `-(a + b)`,
for linearly independent `a` and `b`, form a set that is singular exactly at `0`. -/
theorem singularLocus_tripleJunction (hr : 1 ≤ r) (hab : LinearIndependent ℝ ![a, b]) :
    singularLocus 𝓘(ℝ, E) r 1 (⋃ i, halfLine 0 (![a, b, -(a + b)] i)) = {0} := by
  have hnot {x y : E} (h : LinearIndependent ℝ ![x, y]) : ¬ SameRay ℝ x y := fun hxy ↦
    sameRay_or_sameRay_neg_iff_not_linearIndependent.1 (.inl hxy) h
  have h1 : ¬ SameRay ℝ a b := hnot hab
  have h2 : ¬ SameRay ℝ a (-(a + b)) :=
    hnot (LinearIndependent.pair_neg_right_iff.2 (by simpa using hab))
  have h3 : ¬ SameRay ℝ b (-(a + b)) :=
    hnot (LinearIndependent.pair_neg_right_iff.2
      (by simpa [add_comm a b] using LinearIndependent.pair_symm_iff.1 hab))
  refine singularLocus_iUnion_halfLine hr (fun i j hij ↦ ?_) (i := 0) (j := 1) hab
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | assumption
      | exact fun h ↦ h1 h.symm
      | exact fun h ↦ h2 h.symm
      | exact fun h ↦ h3 h.symm

end Lines

section LineVarifolds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℕ∞ω} {a b u : E}

/-- The support of the weight of the varifold of the line `ℝu` through `0` is this line. -/
private theorem support_weight_lineVarifold_zero (u : E) (P : grassmannian ℝ E 1) :
    (weight (lineVarifold 0 u P)).support = (ℝ ∙ u : Set E) := by
  simp only [support_weight_lineVarifold, zero_add, Submodule.span_singleton_eq_range]

/-- **Regularity of the support ignores the multiplicity**: a line with a constant multiplicity
`c ≠ 0`, for instance `c = 1/2`, is regular at each of its points, for every class `r`. -/
theorem regularSet_smul_lineVarifold (hu : u ≠ 0) (P : grassmannian ℝ E 1) {c : ℝ≥0∞}
    (hc : c ≠ 0) : regularSet r (c • lineVarifold 0 u P) = (ℝ ∙ u : Set E) := by
  ext x
  rw [regularSet_smul hc, mem_regularSet, support_weight_lineVarifold_zero]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp, ?_⟩⟩
  exact isEmbeddedSubmanifoldAt_span_singleton hu r h

/-- **Two crossing lines**: the varifold of two lines through `0` with positive constant
multiplicities `c` and `d` is singular exactly at `0`, for every class `r ≥ 1`. -/
theorem singularSet_crossingLines (hr : 1 ≤ r) (hab : LinearIndependent ℝ ![a, b])
    (P Q : grassmannian ℝ E 1) {c d : ℝ≥0∞} (hc : c ≠ 0) (hd : d ≠ 0) :
    singularSet r (c • lineVarifold 0 a P + d • lineVarifold 0 b Q) = {0} := by
  simp only [singularSet_def, weight_add, weight_smul, Measure.support_add,
    Measure.support_smul_measure _ _ hc, Measure.support_smul_measure _ _ hd,
    support_weight_lineVarifold_zero, Opens.coe_top, inter_univ]
  exact singularLocus_span_singleton_union_span_singleton hr hab

/-- **The triple junction**: the varifold of the three half-lines from `0` in directions `a`, `b`
and `-(a + b)`, for linearly independent `a` and `b`, is singular exactly at `0`, for every class
`r ≥ 1`. -/
theorem singularSet_tripleJunction (hr : 1 ≤ r) (hab : LinearIndependent ℝ ![a, b])
    (P : Fin 3 → grassmannian ℝ E 1) :
    singularSet r
      (halfLineVarifold 0 a (P 0) + halfLineVarifold 0 b (P 1) +
        halfLineVarifold 0 (-(a + b)) (P 2)) = {0} := by
  simp only [singularSet_def, weight_add, Measure.support_add, support_weight_halfLineVarifold,
    Opens.coe_top, inter_univ]
  rw [← singularLocus_tripleJunction hr hab]
  congr 1
  ext x
  simp [Fin.exists_fin_succ, or_assoc]

/-! ### Crossing lines with multiplicities one and two -/

/-- The varifold `v(ℝa, 1) + v(ℝb, 2)` of two lines through `0`, for unit vectors `a` and `b`. -/
def weightedCross (ha : a ≠ 0) (hb : b ≠ 0) : Measure ((⊤ : Opens E) × grassmannian ℝ E 1) :=
  lineVarifold 0 a (grassmannian.spanLine ℝ a ha) +
    (2 : ℝ≥0) • lineVarifold 0 b (grassmannian.spanLine ℝ b hb)

variable {x : E} {ha : a ≠ 0} {hb : b ≠ 0} {U : Opens E}

instance instIsFiniteMeasureOnCompactsWeightedCross :
    IsFiniteMeasureOnCompacts (weightedCross ha hb) := by
  have := isFiniteMeasureOnCompacts_lineVarifold (a := 0) ha (grassmannian.spanLine ℝ a ha)
  have := isFiniteMeasureOnCompacts_lineVarifold (a := 0) hb (grassmannian.spanLine ℝ b hb)
  rw [weightedCross]
  infer_instance

/-- The two crossing lines form a stationary varifold. -/
theorem isStationary_weightedCross : IsStationary (weightedCross ha hb) := by
  have := isFiniteMeasureOnCompacts_lineVarifold (a := 0) ha (grassmannian.spanLine ℝ a ha)
  have := isFiniteMeasureOnCompacts_lineVarifold (a := 0) hb (grassmannian.spanLine ℝ b hb)
  refine isStationary_iff.2 fun X ↦ ?_
  rw [weightedCross, firstVariation_add_measure, firstVariation_smul_measure,
    add_apply, smul_apply,
    isStationary_iff.1 (isStationary_lineVarifold 0 ha) X,
    isStationary_iff.1 (isStationary_lineVarifold 0 hb) X, smul_zero, add_zero]

/-- The support of the weight is the union of the two lines. -/
theorem support_weight_weightedCross :
    (weight (weightedCross ha hb)).support = (ℝ ∙ a : Set E) ∪ (ℝ ∙ b : Set E) := by
  simp only [weightedCross, ENNReal.smul_def, weight_add, weight_smul, Measure.support_add,
    Measure.support_smul_measure _ _ (ENNReal.coe_ne_zero.2 (two_ne_zero (α := ℝ≥0))),
    support_weight_lineVarifold_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The union of two lines `ℝu` and `ℝw` is a submanifold near each point of `ℝu` other than `0`. -/
private theorem isEmbeddedSubmanifoldAt_span_singleton_union {u w : E} (hu : u ≠ 0)
    (hx : x ∈ ℝ ∙ u) (hx0 : x ≠ 0) :
    IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r 1 ((ℝ ∙ u : Set E) ∪ (ℝ ∙ w : Set E)) x := by
  have hline := isEmbeddedSubmanifoldAt_span_singleton hu r hx
  by_cases hxw : x ∈ ℝ ∙ w
  · -- The two lines share the point `x ≠ 0`, so they are equal.
    have hspan {v : E} (hv : x ∈ ℝ ∙ v) : ℝ ∙ x = ℝ ∙ v := by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c (left_ne_zero_of_smul hx0)) v
    rwa [← hspan hxw, hspan hx, union_self]
  · refine hline.congr ?_
    filter_upwards [(ℝ ∙ w).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hxw] with y hy
    exact ⟨.inl, fun h ↦ h.resolve_right hy⟩

/-- The crossing lines are regular away from `0`, for every class `r`. -/
theorem mem_regularSet_weightedCross (hx : x ∈ (ℝ ∙ a : Set E) ∪ (ℝ ∙ b : Set E)) (hx0 : x ≠ 0) :
    x ∈ regularSet r (weightedCross ha hb) := by
  rw [mem_regularSet, support_weight_weightedCross]
  refine ⟨hx, mem_univ x, hx.elim (fun h ↦ ?_) fun h ↦ ?_⟩
  · exact isEmbeddedSubmanifoldAt_span_singleton_union ha h hx0
  · rw [union_comm]
    exact isEmbeddedSubmanifoldAt_span_singleton_union hb h hx0

/-- Near a point of the line `ℝu` off the line `ℝw`, the sum `c μ + d ν` of multiples of the weights
of these lines has density `c`. -/
private theorem hasDensity_smul_weight_add {u w : E} (hu : ‖u‖ = 1) (P Q : grassmannian ℝ E 1)
    (c d : ℝ≥0∞) (hxu : x ∈ ℝ ∙ u) (hxw : x ∉ ℝ ∙ w) :
    (c • weight (lineVarifold 0 u P) + d • weight (lineVarifold 0 w Q)).HasDensity 1 x c := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  have h1 : (weight (lineVarifold 0 u P)).HasDensity 1 x 1 := by
    rw [weight_lineVarifold_eq_restrict hu]
    simpa only [zero_add, Submodule.span_singleton_eq_range] using
      (isEmbeddedSubmanifoldAt_span_singleton hu0 1 hxu
        ).hasDensity_euclideanHausdorffMeasure_restrict one_ne_zero hxu
  have h2 : (d • weight (lineVarifold 0 w Q)).HasDensity 1 x 0 := by
    obtain ⟨N, hN, h0⟩ := Measure.notMem_support_iff_exists.1
      (show x ∉ (weight (lineVarifold 0 w Q)).support by
        rwa [support_weight_lineVarifold_zero, SetLike.mem_coe])
    rw [← Measure.hasDensity_restrict_iff hN, Measure.restrict_eq_zero.2 (by
      rw [smul_apply, h0, smul_zero])]
    exact Measure.hasDensity_zero 1 x
  simpa using (h1.smul_measure (c := c) (.inl one_ne_zero)).add_measure h2

/-- The density is `1` on the line `ℝa` off `ℝb`. -/
theorem hasDensity_weightedCross_left (ha1 : ‖a‖ = 1) (hxa : x ∈ ℝ ∙ a) (hxb : x ∉ ℝ ∙ b) :
    (weight (weightedCross ha hb)).HasDensity 1 x 1 := by
  simpa [weightedCross, ENNReal.smul_def, weight_add, weight_smul] using
    hasDensity_smul_weight_add ha1 (grassmannian.spanLine ℝ a ha) (grassmannian.spanLine ℝ b hb) 1 2
      hxa hxb

/-- The density is `2` on the line `ℝb` off `ℝa`. -/
theorem hasDensity_weightedCross_right (hb1 : ‖b‖ = 1) (hxb : x ∈ ℝ ∙ b) (hxa : x ∉ ℝ ∙ a) :
    (weight (weightedCross ha hb)).HasDensity 1 x 2 := by
  simpa [weightedCross, ENNReal.smul_def, weight_add, weight_smul, add_comm] using
    hasDensity_smul_weight_add hb1 (grassmannian.spanLine ℝ b hb) (grassmannian.spanLine ℝ a ha) 2 1
      hxb hxa

/-- The support meets a convex open `U ∋ 0` in a connected set. -/
theorem isConnected_support_weightedCross_inter (hU : Convex ℝ (U : Set E)) (h0 : 0 ∈ U) :
    IsConnected ((weight (weightedCross ha hb)).support ∩ U) := by
  rw [support_weight_weightedCross, union_inter_distrib_right]
  exact IsConnected.union ⟨0, ⟨zero_mem _, h0⟩, zero_mem _, h0⟩
    ⟨⟨0, zero_mem _, h0⟩, ((ℝ ∙ a).convex.inter hU).isPreconnected⟩
    ⟨⟨0, zero_mem _, h0⟩, ((ℝ ∙ b).convex.inter hU).isPreconnected⟩

/-- If the crossing lines are, on an open `U`, the varifold of their support with a constant
multiplicity `c`, then their density is `c` at every point of `U` on the lines other than `0`. -/
private theorem hasDensity_weightedCross_of_restrictOpens_eq {c : ℝ≥0∞}
    (h : restrictOpens (weightedCross ha hb) (le_top : U ≤ ⊤) =
      rectifiableVarifold 1 U ((weight (weightedCross ha hb)).support ∩ U) fun _ ↦ c)
    (hx : x ∈ (ℝ ∙ a : Set E) ∪ (ℝ ∙ b : Set E)) (hxU : x ∈ U) (hx0 : x ≠ 0) :
    (weight (weightedCross ha hb)).HasDensity 1 x c := by
  have hrect (u : E) (hu : u ≠ 0) : CountablyRectifiable 1 (ℝ ∙ u : Set E) :=
    countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt one_ne_zero fun _ hy ↦
      isEmbeddedSubmanifoldAt_span_singleton hu 1 hy
  have hS : CountablyRectifiable 1 ((weight (weightedCross ha hb)).support ∩ U) :=
    ((hrect a ha).union (hrect b hb)).mono
      (inter_subset_left.trans support_weight_weightedCross.subset)
  have hxS := regularSet_restrictOpens (V := weightedCross ha hb) (r := 1) (le_top : U ≤ ⊤)
    |>.superset ⟨mem_regularSet_weightedCross hx hx0, hxU⟩
  rw [regularSet_def, support_weight_restrictOpens_inter] at hxS
  rw [← Measure.hasDensity_restrict_iff (U.isOpen.mem_nhds hxU),
    ← weight_restrictOpens (le_top : U ≤ ⊤), h]
  exact hasDensity_weight_rectifiableVarifold_const hS
    (Measure.isClosed_support.measurableSet.inter U.isOpen.measurableSet).nullMeasurableSet
    (mem_regularLocus.1 hxS).2 one_ne_zero (mem_regularLocus.1 hxS).1 hxU c

/-- **The multiplicity is not constant near the crossing point**: on an open `U ∋ 0` the crossing
lines with multiplicities `1` and `2` are not the varifold of their support with a constant
multiplicity. -/
theorem restrictOpens_weightedCross_ne (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1)
    (hab : LinearIndependent ℝ ![a, b]) (h0 : 0 ∈ U) (c : ℝ≥0∞) :
    restrictOpens (weightedCross ha hb) (le_top : U ≤ ⊤) ≠
      rectifiableVarifold 1 U ((weight (weightedCross ha hb)).support ∩ U) fun _ ↦ c := by
  intro h
  -- Small multiples of `a` and `b` lie in `U`. The density is `1` at the first and `2` at the
  -- second.
  have hsmall (u : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, t • u ∈ U :=
    nhdsWithin_le_nhds (((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : E)
      (zero_smul ℝ u)).eventually_mem (U.isOpen.mem_nhds h0))
  obtain ⟨t, htb, hta, ht⟩ := ((hsmall b).and ((hsmall a).and self_mem_nhdsWithin)).exists
  have ht0 : t ≠ 0 := (mem_Ioi.1 ht).ne'
  have hind := LinearIndependent.pair_iff.1 hab
  have hnota : t • a ∉ ℝ ∙ b := fun hm ↦ by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hm
    exact ht0 (hind t (-s) (by rw [neg_smul, hs, add_neg_cancel])).1
  have hnotb : t • b ∉ ℝ ∙ a := fun hm ↦ by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hm
    exact ht0 (hind (-s) t (by rw [neg_smul, hs, neg_add_cancel])).2
  have hma : t • a ∈ ℝ ∙ a := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  have hmb : t • b ∈ ℝ ∙ b := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
  have h1 := (hasDensity_weightedCross_of_restrictOpens_eq h (.inl hma) hta
    (smul_ne_zero ht0 ha)).unique (hasDensity_weightedCross_left ha1 hma hnota)
  have h2 := (hasDensity_weightedCross_of_restrictOpens_eq h (.inr hmb) htb
    (smul_ne_zero ht0 hb)).unique (hasDensity_weightedCross_right hb1 hmb hnotb)
  exact absurd (h1.symm.trans h2) (by norm_num)

/-- **The multiplicity is constant away from the crossing point**: on a convex open `U` that misses
`ℝb`, for instance a small ball about a point of `ℝa` other than `0`, the crossing lines with
multiplicities `1` and `2` are the varifold of their support with multiplicity `1`. -/
theorem restrictOpens_weightedCross_eq (ha1 : ‖a‖ = 1) (hU : Convex ℝ (U : Set E))
    (hUb : Disjoint (ℝ ∙ b : Set E) U) :
    restrictOpens (weightedCross ha hb) (le_top : U ≤ ⊤) =
      rectifiableVarifold 1 U ((weight (weightedCross ha hb)).support ∩ U) fun _ ↦ 1 := by
  have hS : (weight (weightedCross ha hb)).support ∩ U = (ℝ ∙ a : Set E) ∩ U := by
    rw [support_weight_weightedCross, union_inter_distrib_right, hUb.inter_eq, union_empty]
  have hreg : (weight (weightedCross ha hb)).support ∩ U ⊆ regularSet 2 (weightedCross ha hb) :=
    fun y hy ↦ mem_regularSet_weightedCross
      (support_weight_weightedCross.subset hy.1) fun hy0 ↦
        hUb.notMem_of_mem_right hy.2 (hy0 ▸ zero_mem (ℝ ∙ b))
  obtain ⟨-, c, -, hc, hd⟩ := isStationary_weightedCross.exists_restrictOpens_eq_rectifiableVarifold
    (le_top : U ≤ ⊤) (hS ▸ ((ℝ ∙ a).convex.inter hU).isPreconnected) hreg
  rcases ((ℝ ∙ a : Set E) ∩ U).eq_empty_or_nonempty with h0 | ⟨y, hya, hyU⟩
  · rw [hc, hS, h0, rectifiableVarifold_eq_zero_of_null measure_empty,
      rectifiableVarifold_eq_zero_of_null measure_empty]
  have hc1 : (c : ℝ≥0∞) = 1 := (hd y (hS.superset ⟨hya, hyU⟩)).unique
    (hasDensity_weightedCross_left ha1 hya (hUb.notMem_of_mem_right hyU))
  rw [hc, hc1]

end LineVarifolds

/-! ### The graph of `|t|^{3/2}` -/

/-- The graph `{(|t|^{3/2}, t)}` in `ℝ²`. -/
def powGraph : Set (WithLp 2 (ℝ × ℝ)) :=
  {y | y.fst = ‖y.snd‖ ^ (3 / 2 : ℝ)}

theorem mem_powGraph {y : WithLp 2 (ℝ × ℝ)} : y ∈ powGraph ↔ y.fst = ‖y.snd‖ ^ (3 / 2 : ℝ) :=
  Iff.rfl

/-- `powGraph` is the graph of `t ↦ |t|^{3/2}`, with the height as first coordinate. -/
private theorem range_normalGraphEmbedding_abs_rpow :
    range (normalGraphEmbedding fun t : ℝ ↦ ‖t‖ ^ (3 / 2 : ℝ)) = powGraph := by
  ext y
  rw [range_normalGraphEmbedding, mem_ofPred_eq, mem_powGraph]

/-- The function `t ↦ |t|^{3/2}` is of class `C^1`. -/
private theorem contDiff_abs_rpow : ContDiff ℝ 1 fun t : ℝ ↦ ‖t‖ ^ (3 / 2 : ℝ) :=
  contDiff_norm_rpow (by norm_num)

/-- The graph of `|t|^{3/2}` is a `C^1` curve. -/
theorem isEmbeddedSubmanifoldAt_powGraph (x : WithLp 2 (ℝ × ℝ)) :
    IsEmbeddedSubmanifoldAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 1 1 powGraph x := by
  -- Exchanging the coordinates identifies `powGraph` with the graph `{(t, |t|^{3/2})}` in `ℝ × ℝ`.
  let e : WithLp 2 (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  have he : e ⁻¹' {p | p.2 = ‖p.1‖ ^ (3 / 2 : ℝ)} = powGraph := by
    ext y
    simp [e, mem_powGraph]
  exact he ▸ (contDiff_abs_rpow.isEmbeddedSubmanifoldAt_graph (by simp)
    (e x)).preimage_continuousLinearEquiv e

/-- Along a `C^2` curve in the graph of `|t|^{3/2}` that starts at `0`, the height is `O(s^2)`, and
its derivative at `0` vanishes. -/
private theorem fst_eq_zero_and_isBigO_of_mem_powGraph {γ : ℝ → WithLp 2 (ℝ × ℝ)}
    {v : WithLp 2 (ℝ × ℝ)} (h0 : γ 0 = 0) (hγ : ContDiffAt ℝ 2 γ 0) (hγv : HasDerivAt γ v 0)
    (hγA : ∀ᶠ s in 𝓝 0, γ s ∈ powGraph) :
    v.fst = 0 ∧ (fun s ↦ (γ s).fst) =O[𝓝 0] fun s ↦ s ^ 2 := by
  have hy : HasDerivAt (fun s ↦ (γ s).fst) v.fst 0 :=
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγv
  have hy0 : (γ 0).fst = 0 := by simp [h0]
  -- The height is nonnegative, so its derivative at `0` vanishes.
  have hmin : IsLocalMin (fun s ↦ (γ s).fst) 0 := by
    filter_upwards [hγA] with s hs
    rw [hy0, mem_powGraph.1 hs]
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hv : v.fst = 0 := hmin.hasDerivAt_eq_zero hy
  refine ⟨hv, ?_⟩
  -- So the Taylor polynomial of order one of the height vanishes.
  have hT (s : ℝ) : taylorWithinEval (fun s ↦ (γ s).fst) 1 univ 0 s = 0 := by
    simp [taylorWithinEval_succ, hy.deriv, hv, hy0]
  have hC : ContDiffWithinAt ℝ ((1 : ℕ) + 1) (fun s ↦ (γ s).fst) univ 0 :=
    (((WithLp.fstL 2 ℝ ℝ ℝ).contDiff.contDiffAt.comp 0 hγ).of_le (by norm_num)).contDiffWithinAt
  simpa only [hT, sub_zero, nhdsWithin_univ, one_add_one_eq_two] using taylor_isBigO convex_univ hC

/-- The graph of `|t|^{3/2}` is not a `C^2` curve near `0`. -/
theorem not_isEmbeddedSubmanifoldAt_two_powGraph :
    ¬ IsEmbeddedSubmanifoldAt 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 1 powGraph 0 := by
  -- Along a `C^2` curve `γ = (y, t)` in the graph with `t'(0) ≠ 0`, the function
  -- `y(s) = |t(s)|^{3/2}` would be `O(s^2)`.
  intro h
  obtain ⟨T, hT, -, hcurve⟩ := h.exists_tangentSpace one_le_two (by simp [mem_powGraph])
  have : Nontrivial T := (rank_pos_iff_nontrivial (R := ℝ)).1 (by simp [hT])
  obtain ⟨⟨v, hvT⟩, hv⟩ := exists_ne (0 : T)
  obtain ⟨γ, h0, hγ, hγv, hγA⟩ := hcurve v hvT
  obtain ⟨hv1, hO⟩ := fst_eq_zero_and_isBigO_of_mem_powGraph h0 hγ hγv hγA
  have hv2 : v.snd ≠ 0 := fun h ↦ hv (Subtype.ext ((WithLp.ext_iff 2).2 (Prod.ext hv1 h)))
  have ht : HasDerivAt (fun s ↦ (γ s).snd) v.snd 0 :=
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγv
  obtain ⟨C, hC⟩ := hO.bound
  -- `y(s) / s^{3/2}` tends to `|t'(0)|^{3/2}` and to `0`.
  have hlim : Tendsto (fun s ↦ ‖s⁻¹ • (γ s).snd‖ ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (‖v.snd‖ ^ (3 / 2 : ℝ))) := by
    refine Tendsto.rpow_const ?_ (.inr (by norm_num))
    have := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (ht.hasDerivWithinAt (s := Ioi 0))
    simpa [slope_fun_def, h0] using this.norm
  have hlim0 : Tendsto (fun s : ℝ ↦ C * s ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ ↦ C * s ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (C * 0 ^ (1 / 2 : ℝ))) :=
      (Real.continuousAt_rpow_const 0 _ (.inr (by norm_num))).const_mul C
    simpa using this.mono_left nhdsWithin_le_nhds
  have hle : ‖v.snd‖ ^ (3 / 2 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlim hlim0 ?_
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hγA.filter_mono nhdsWithin_le_nhds] with s hs hs0 hsA
    have hs0' : 0 < s := mem_Ioi.1 hs0
    have hpos : 0 < s ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hs0' _
    have hsq : s ^ 2 = s ^ (1 / 2 : ℝ) * s ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hs0', ← Real.rpow_natCast]
      norm_num
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0'.le,
      Real.mul_rpow (inv_nonneg.2 hs0'.le) (norm_nonneg _), Real.inv_rpow hs0'.le,
      ← mem_powGraph.1 hsA, inv_mul_le_iff₀ hpos]
    calc (γ s).fst ≤ C * ‖s ^ 2‖ := (le_abs_self _).trans hs
      _ = s ^ (3 / 2 : ℝ) * (C * s ^ (1 / 2 : ℝ)) := by
        rw [Real.norm_of_nonneg (sq_nonneg s), hsq]
        ring
  exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hv2) _).not_ge hle

/-- The vector `(φ'(t), 1)` tangent to the graph of `φ(t) = |t|^{3/2}` at the point over `t`, as a
frame of one vector. -/
def powGraphFrame (y : WithLp 2 (ℝ × ℝ)) (_ : Fin 1) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (deriv (fun t : ℝ ↦ ‖t‖ ^ (3 / 2 : ℝ)) y.snd, 1)

private theorem measurable_powGraphFrame : Measurable powGraphFrame :=
  .of_eval fun _ ↦ (WithLp.measurable_toLp 2 _).comp <|
    ((measurable_deriv _).comp (WithLp.sndL 2 ℝ ℝ ℝ).measurable).prodMk measurable_const

private theorem linearIndependent_powGraphFrame (y : WithLp 2 (ℝ × ℝ)) :
    LinearIndependent ℝ (powGraphFrame y) :=
  linearIndependent_unique_iff.2 fun h ↦ one_ne_zero (congrArg WithLp.snd h)

/-- The varifold `v(Σ ∩ W, 1)` of the part of the graph `Σ` of `|t|^{3/2}` in an open `W ⊆ ℝ²`: the
length measure of `Σ`, each point carrying the tangent line of `Σ`. -/
def powGraphVarifold (W : Opens (WithLp 2 (ℝ × ℝ))) :
    Measure (W × grassmannian ℝ (WithLp 2 (ℝ × ℝ)) 1) :=
  Distribution.frameVarifold ((μHE[1].restrict powGraph).comap ((↑) : W → WithLp 2 (ℝ × ℝ)))
    powGraphFrame

variable (W : Opens (WithLp 2 (ℝ × ℝ)))

/-- The weight of the varifold of the graph is its length measure. -/
theorem weight_powGraphVarifold :
    weight (powGraphVarifold W) = (μHE[1].restrict powGraph).restrict W := by
  rw [powGraphVarifold, Distribution.weight_frameVarifold _ measurable_powGraphFrame
    (.of_forall fun y ↦ linearIndependent_powGraphFrame y)]
  exact map_comap_subtypeVal W.isOpen.measurableSet _

/-- In `W`, the support of the weight of the varifold of the graph is the graph. -/
theorem support_weight_powGraphVarifold_inter :
    (weight (powGraphVarifold W)).support ∩ W = powGraph ∩ W := by
  have h := contDiff_abs_rpow.continuous
    |>.support_restrict_euclideanHausdorffMeasure_range_normalGraphEmbedding
  rw [range_normalGraphEmbedding_abs_rpow, Module.finrank_self] at h
  rw [weight_powGraphVarifold, Measure.support_restrict_inter_of_isOpen _ W.isOpen, h]

/-- **The classes differ, `C^1`**: the varifold of the graph of `|t|^{3/2}` is `C^1`-regular at
every point of the graph. -/
theorem regularSet_one_powGraphVarifold : regularSet 1 (powGraphVarifold W) = powGraph ∩ W := by
  rw [regularSet_def, support_weight_powGraphVarifold_inter, regularLocus_inter_of_isOpen W.isOpen]
  congr 1
  ext x
  simp [isEmbeddedSubmanifoldAt_powGraph x]

variable {W}

/-- **The classes differ, `C^2`**: the varifold of the graph of `|t|^{3/2}` is not `C^2`-regular
at `0`. -/
theorem zero_mem_singularSet_two_powGraphVarifold (h0 : 0 ∈ W) :
    0 ∈ singularSet 2 (powGraphVarifold W) := by
  rw [singularSet_def, support_weight_powGraphVarifold_inter,
    singularLocus_inter_of_isOpen W.isOpen]
  exact ⟨mem_singularLocus.2 ⟨by simp [mem_powGraph], not_isEmbeddedSubmanifoldAt_two_powGraph⟩, h0⟩

end TauCeti.Examples.VarifoldRegular
