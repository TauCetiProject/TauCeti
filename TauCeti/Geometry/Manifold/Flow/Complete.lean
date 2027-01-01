/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.IntegralCurve.CompactSupport
import TauCeti.Geometry.Manifold.IntegralCurve.BoundedSpeed
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Topology.Connected.Level.Set

/-!
# Complete vector fields

A vector field is complete when every maximal integral curve is defined for all real time.
This file expresses completeness through the joint maximal-flow domain and relates it to the
pointwise maximal intervals and to the existence of global integral curves.

Compactly supported `C¹` vector fields on boundaryless Banach manifolds are complete. In
particular, every `C¹` vector field on a compact boundaryless Banach manifold is complete. So is
every `C¹` vector field admitting a proper map that is constant along its integral curves, such
as a Hamiltonian vector field with a proper family of first integrals, and every `C¹` vector
field along which a proper real function changes at a bounded rate. These criteria
make completeness available without choosing a global flow or assuming finite dimensionality.
For a single trajectory, conservation of a map along that trajectory and compactness of the
component of its starting point in its fibre suffice for existence at all times.

## Main declarations

* `TauCeti.IsCompleteVectorField`: the maximal flow is defined at every time and point, with
  eliminators `IsCompleteVectorField.flowDomain_eq_univ`, `IsCompleteVectorField.mem_flowDomain`,
  and `IsCompleteVectorField.mem_maximalIntegralCurveInterval`.
* `TauCeti.isCompleteVectorField_iff_maximalIntegralCurveInterval`: completeness in terms of
  pointwise maximal intervals.
* `TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve`: a global integral curve
  through every point makes a vector field complete, with no regularity assumption.
* `TauCeti.isCompleteVectorField_iff_exists_isMIntegralCurve`: completeness in terms of global
  integral curves through every point.
* `TauCeti.IsCompleteVectorField.isMIntegralCurve_flowOf`: for a complete `C¹` field, the
  trajectories of the maximal flow are global integral curves.
* `TauCeti.flowOf_flowOf`: the group law of the maximal flow of a complete field.
* `TauCeti.flowOf_flowOf_neg`: for a complete field the time-`(-t)` map of the maximal flow inverts
  the time-`t` map, so (`TauCeti.flowOf_surjective`) the time-`t` map is surjective.
* `TauCeti.flowOf_flowOf_eq_flowOf_iff`: for a complete field, the points of a trajectory share
  their return times.
* `TauCeti.isCompleteVectorField_of_exists_isMIntegralCurveOn`: the uniform-time completeness
  criterion for arbitrary fields, without assuming uniqueness.
* `TauCeti.isCompleteVectorField_of_isCompact_of_eq_zero_off`: compactly supported fields are
  complete.
* `TauCeti.isCompleteVectorField_of_compactSpace`: fields on compact manifolds are complete.
* `ContMDiff.mem_flowDomain_and_flowOf_mem_connectedComponentIn_of_isCompact`: a trajectory
  preserving a map is defined for all time if the component of its starting point in its fibre
  is compact, and stays in that component.
* `TauCeti.isCompleteVectorField_of_isCompact_preimage_singleton`,
  `TauCeti.isCompleteVectorField_of_isProperMap`: fields whose maximal integral curves stay in
  the compact fibres of a map, for instance of a proper map, are complete.
* `TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le`: a field `v` is complete when
  some proper real function `f` has bounded derivative `|df(v)| ≤ C` along it, with no
  completeness assumption on the model space.
* `IsCompact.exists_isCompleteVectorField_eventuallyEq`: a `C^n` field given on an open set agrees
  near a compact subset with a complete `C^n` field on the whole manifold, which is a multiple
  `c • v`, `c ∈ [0, 1]`, of it at every point.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.16.
* See also Winston Yin, `Mathlib.Geometry.Manifold.IntegralCurve.UniformTime`, for the
  global solution construction for C¹ fields on manifolds without boundary.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A vector field is complete when its maximal flow is defined at every time and point. -/
def IsCompleteVectorField (v : (x : M) → TangentSpace I x) : Prop :=
  flowDomain v = univ

namespace IsCompleteVectorField

/-- The maximal-flow domain of a complete vector field is all of `ℝ × M`. This is the defining
property, named so that it can be used for rewriting. -/
theorem flowDomain_eq_univ {v : (x : M) → TangentSpace I x} (hv : IsCompleteVectorField v) :
    flowDomain v = univ :=
  hv

/-- Every time and point lie in the maximal-flow domain of a complete vector field. -/
theorem mem_flowDomain {v : (x : M) → TangentSpace I x} (hv : IsCompleteVectorField v)
    (t : ℝ) (x : M) : (t, x) ∈ flowDomain v :=
  hv.flowDomain_eq_univ ▸ mem_univ _

/-- Every time lies in each maximal interval of a complete vector field. -/
theorem mem_maximalIntegralCurveInterval {v : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v) (x : M) (t : ℝ) : t ∈ maximalIntegralCurveInterval v x :=
  TauCeti.mem_flowDomain.mp (hv.mem_flowDomain t x)

/-- The opposite of a complete vector field is complete. -/
theorem neg {v : (x : M) → TangentSpace I x} (hv : IsCompleteVectorField v) :
    IsCompleteVectorField (-v) := by
  rw [IsCompleteVectorField]
  exact eq_univ_of_forall fun (t, x) ↦ mem_flowDomain_neg_iff.2 (hv.mem_flowDomain (-t) x)

end IsCompleteVectorField

/-- A vector field is complete precisely when every pointwise maximal interval is all of `ℝ`. -/
theorem isCompleteVectorField_iff_maximalIntegralCurveInterval
    {v : (x : M) → TangentSpace I x} :
    IsCompleteVectorField v ↔ ∀ x, maximalIntegralCurveInterval v x = univ := by
  rw [IsCompleteVectorField, Set.eq_univ_iff_forall]
  constructor
  · intro h x
    apply Set.eq_univ_iff_forall.mpr
    intro t
    exact mem_flowDomain.mp (h (t, x))
  · intro h p
    exact mem_flowDomain.mpr (Set.eq_univ_iff_forall.mp (h p.2) p.1)

namespace IsCompleteVectorField

/-- Every pointwise maximal interval of a complete vector field is all of `ℝ`. -/
theorem maximalIntegralCurveInterval_eq_univ {v : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v) (x : M) :
    maximalIntegralCurveInterval v x = univ :=
  isCompleteVectorField_iff_maximalIntegralCurveInterval.mp hv x

end IsCompleteVectorField

/-- A vector field with a global integral curve through every point is complete. No regularity
of the field or hypothesis on the manifold is needed. -/
theorem isCompleteVectorField_of_forall_exists_isMIntegralCurve {v : (x : M) → TangentSpace I x}
    (h : ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) : IsCompleteVectorField v :=
  isCompleteVectorField_iff_maximalIntegralCurveInterval.2 fun x ↦
    let ⟨_, hx, hγ⟩ := h x
    hγ.maximalIntegralCurveInterval_eq_univ hx

/-- A uniform positive time of existence for local integral curves through every point makes
a vector field complete. The witness can depend on the prescribed time. Without uniqueness
this says nothing about whether the selected trajectory itself solves the equation. -/
theorem isCompleteVectorField_of_exists_isMIntegralCurveOn
    {v : (x : M) → TangentSpace I x} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε)) :
    IsCompleteVectorField v := by
  refine isCompleteVectorField_iff_maximalIntegralCurveInterval.mpr fun x ↦
    eq_univ_of_forall fun t ↦ ?_
  obtain ⟨γ, hx, hγ⟩ := exists_isMIntegralCurveOn_Icc_of_uniform_time hε h x (|t| + 1)
  exact (hγ.mono Ioo_subset_Icc_self).subset_maximalIntegralCurveInterval
    (abs_lt.mp (by rw [abs_zero]; positivity)) hx (abs_lt.mp (lt_add_one _))

variable [T2Space M] [IsManifold I 1 M]

/-- A `C¹` vector field is complete precisely when a global integral curve through every point
exists. -/
theorem isCompleteVectorField_iff_exists_isMIntegralCurve
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    IsCompleteVectorField v ↔
      ∀ x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
  ⟨fun h x ↦
      (maximalIntegralCurveInterval_eq_univ_iff hv).1 (h.maximalIntegralCurveInterval_eq_univ x),
    isCompleteVectorField_of_forall_exists_isMIntegralCurve⟩

namespace IsCompleteVectorField

/-- A global integral curve of a complete `C¹` vector field through a prescribed point. -/
theorem exists_isMIntegralCurve {v : (x : M) → TangentSpace I x}
    (hcomplete : IsCompleteVectorField v)
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
  (isCompleteVectorField_iff_exists_isMIntegralCurve hv).mp hcomplete x

/-- The trajectories of the maximal flow of a complete `C¹` vector field are global integral
curves. -/
theorem isMIntegralCurve_flowOf {v : (x : M) → TangentSpace I x}
    (hcomplete : IsCompleteVectorField v)
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x : M) :
    IsMIntegralCurve (fun t ↦ flowOf v t x) v := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]
  simpa [hcomplete.mem_flowDomain] using isMIntegralCurveOn_flowOf hv x

end IsCompleteVectorField

/-- For a complete `C¹` vector field, the time-`(-t)` map of the maximal flow inverts the time-`t`
map. -/
theorem flowOf_flowOf_neg {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (t : ℝ) (x : M) :
    flowOf v t (flowOf v (-t) x) = x := by
  rw [flowOf_apply, flowOf_apply,
    ← maximalIntegralCurve_add hv (hcomplete.mem_maximalIntegralCurveInterval x (-t))
      (hcomplete.mem_maximalIntegralCurveInterval x (-t + t)),
    neg_add_cancel, maximalIntegralCurve_zero]

/-- **The group law of a complete flow**: for a complete `C¹` vector field,
`flowOf v s (flowOf v t x) = flowOf v (s + t) x`. -/
theorem flowOf_flowOf {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (s t : ℝ) (x : M) :
    flowOf v s (flowOf v t x) = flowOf v (s + t) x := by
  rw [add_comm]
  exact (flowOf_add hv (hcomplete.mem_flowDomain t x) (hcomplete.mem_flowDomain s _)).2

/-- For a complete `C¹` vector field, the time-`t` map of the maximal flow is surjective. -/
theorem flowOf_surjective {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (t : ℝ) : Function.Surjective (flowOf v t) :=
  fun x ↦ ⟨flowOf v (-t) x, flowOf_flowOf_neg hv hcomplete t x⟩

/-- For a complete `C¹` vector field, a point and every point of its trajectory return to
themselves at the same times. -/
theorem flowOf_flowOf_eq_flowOf_iff {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) {t : ℝ} (r : ℝ) {y : M} :
    flowOf v t (flowOf v r y) = flowOf v r y ↔ flowOf v t y = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (flowOf_flowOf_of_flowOf_eq hv (hcomplete.mem_flowDomain t y) h).2⟩
  have h' := (flowOf_flowOf_of_flowOf_eq (t := -r) hv (hcomplete.mem_flowDomain t _) h).2
  rwa [flowOf_neg_flowOf hv (hcomplete.mem_flowDomain r y)] at h'

variable [BoundarylessManifold I M] [CompleteSpace E]

/-- A `C¹` vector field that vanishes outside a compact set is complete. -/
theorem isCompleteVectorField_of_isCompact_of_eq_zero_off {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hvK : ∀ x ∉ K, v x = 0) :
    IsCompleteVectorField v := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  exact fun x ↦ maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hv (hK.insert x)
    (mapsTo_maximalIntegralCurve_insert_of_eq_zero_off hv hvK)

omit [CompleteSpace E] in
/-- Every `C¹` vector field on a compact boundaryless manifold is complete. No completeness of the
model space is assumed: a nonempty compact manifold is modelled on a finite-dimensional space. -/
theorem isCompleteVectorField_of_compactSpace [CompactSpace M]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    IsCompleteVectorField v := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  rcases isEmpty_or_nonempty M with hM | hM
  · exact fun x ↦ isEmptyElim x
  have := CompleteSpace.of_locallyCompact_manifold M I
  exact fun _ ↦ maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hv
    isCompact_univ fun _ _ ↦ mem_univ _

/-- **Existence for all time in a compact component of a fibre.** Let `v` be a `C¹` field on a
boundaryless Hausdorff Banach manifold. Suppose `y` belongs to a compact connected component of
a fibre of `G` and `G` is constant along the maximal trajectory through `y`. Then this trajectory
is defined at every time and stays in that component. The target of `G` can be any type. -/
theorem _root_.ContMDiff.mem_flowDomain_and_flowOf_mem_connectedComponentIn_of_isCompact
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, v z⟩ : TangentBundle I M)))
    {Y : Type*} {G : M → Y} {x y : M} (hK : IsCompact (connectedComponentIn (G ⁻¹' {G x}) x))
    (hy : y ∈ connectedComponentIn (G ⁻¹' {G x}) x)
    (hGv : ∀ s ∈ maximalIntegralCurveInterval v y, G (maximalIntegralCurve v y s) = G y)
    (t : ℝ) :
    (t, y) ∈ flowDomain v ∧ flowOf v t y ∈ connectedComponentIn (G ⁻¹' {G x}) x := by
  have hstay : MapsTo (maximalIntegralCurve v y) (maximalIntegralCurveInterval v y)
      (connectedComponentIn (G ⁻¹' {G x}) x) := by
    rw [← connectedComponentIn_preimage_singleton_eq hy, mapsTo_iff_image_subset]
    exact (isPreconnected_maximalIntegralCurveInterval.image _
      (isMIntegralCurveOn_maximalIntegralCurve hv).continuousOn).subset_connectedComponentIn
        ⟨0, zero_mem_maximalIntegralCurveInterval hv.contMDiffAt, maximalIntegralCurve_zero⟩
        (mapsTo_iff_image_subset.mp hGv)
  have ht : t ∈ maximalIntegralCurveInterval v y :=
    maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hv hK hstay ▸ mem_univ t
  rw [mem_flowDomain, flowOf_apply]
  exact ⟨ht, hstay ht⟩

/-- **A `C¹` vector field with an invariant map with compact fibres is complete.** If a map `G`
whose fibre through each point is compact is constant along every maximal integral curve of `v`,
then each maximal integral curve stays in the compact fibre of `G` through its initial point, so it
is defined for all time. No regularity of the fibres is needed. -/
theorem isCompleteVectorField_of_isCompact_preimage_singleton {Y : Type*}
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {G : M → Y} (hG : ∀ x, IsCompact (G ⁻¹' {G x}))
    (hGv : ∀ x, ∀ t ∈ maximalIntegralCurveInterval v x, G (maximalIntegralCurve v x t) = G x) :
    IsCompleteVectorField v := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  exact fun x ↦ maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hv (hG x) (hGv x)

/-- **A `C¹` vector field with a proper invariant map is complete.** If a proper map `G` is
constant along every maximal integral curve of `v`, then each maximal integral curve stays in the
compact fibre of `G` through its initial point, so it is defined for all time. No regularity of
the fibres is needed. -/
theorem isCompleteVectorField_of_isProperMap {Y : Type*} [TopologicalSpace Y]
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {G : M → Y} (hG : IsProperMap G)
    (hGv : ∀ x, ∀ t ∈ maximalIntegralCurveInterval v x, G (maximalIntegralCurve v x t) = G x) :
    IsCompleteVectorField v :=
  isCompleteVectorField_of_isCompact_preimage_singleton hv
    (fun _ ↦ hG.isCompact_preimage isCompact_singleton) hGv

omit [CompleteSpace E] in
/-- **A `C¹` vector field along which a proper function changes at a bounded rate is complete.**
If `f : M → ℝ` is proper and differentiable and `|df(v)| ≤ C` everywhere, then along the maximal
integral curve `γ` through `x` the mean value inequality gives `|f (γ t) - f x| ≤ C |t|`. Up to a
finite time `T` the curve therefore stays in the compact set `f⁻¹ [f x - C T, f x + C T]`, so by
the escape lemma neither end of its maximal interval of existence is finite. The function `f` need
not be bounded below, and no metric is involved. Nor is completeness of the model space assumed: a
proper real function makes a nonempty manifold locally compact, hence modelled on a
finite-dimensional space. -/
theorem isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {f : M → ℝ} (hfp : IsProperMap f) (hf : MDifferentiable I 𝓘(ℝ) f) {C : ℝ}
    (hC : ∀ x, |mvfderiv I f x (v x)| ≤ C) :
    IsCompleteVectorField v := by
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  have : Nonempty M := ⟨x⟩
  have : FiniteDimensional ℝ E := hfp.finiteDimensional_of_manifold I
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h0 := zero_mem_maximalIntegralCurveInterval (v := v) (x := x) hv.contMDiffAt
  refine maximalIntegralCurveInterval_eq_univ_of_forall_isCompact_mapsTo hv fun T ↦ ?_
  obtain ⟨K, hK, hmem⟩ := (isMIntegralCurveOn_maximalIntegralCurve hv)
    |>.exists_isCompact_mapsTo_inter_closedBall_of_isProperMap
      ordConnected_maximalIntegralCurveInterval.convex (fun _ _ ↦ hf _) hfp (fun _ _ ↦ hC _) h0 T
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hmem
  exact ⟨K, hK, hmem⟩

omit [CompleteSpace E] in
open scoped ContDiff Topology in
/-- **Cutting a vector field off near a compact set.** Let `v` be a `C^n` vector field, `1 ≤ n`, on
an open set `U` of a Hausdorff manifold modelled on a finite-dimensional space, and let `K ⊆ U` be
compact. Then there is a complete `C^n` vector field `w` on the whole manifold which agrees with
`v` on a neighbourhood of `K`, is a multiple `c • v`, `c ∈ [0, 1]`, of `v` at every point, and
vanishes outside a compact subset of `U`. Its integral curves through the points where it agrees
with `v` are integral curves of `v` for as long as they stay there. -/
theorem _root_.IsCompact.exists_isCompleteVectorField_eventuallyEq [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] {n : ℕ∞} (hn : 1 ≤ n) {v : (x : M) → TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hv : ContMDiffOn I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) U)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ w : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent n (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) ∧
      IsCompleteVectorField w ∧ (∀ᶠ x in 𝓝ˢ K, w x = v x) ∧
      (∀ x, ∃ c ∈ Icc (0 : ℝ) 1, w x = c • v x) ∧
      ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ x ∉ C, w x = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- a smooth cutoff `σ`, equal to `1` near `K`, with compact support in `U`
  obtain ⟨σ, hσ, hσ1, hσc, hσU, hσ01⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset I hU hKU
  have hw : ContMDiff I I.tangent n (fun x ↦ (⟨x, (σ • v) x⟩ : TangentBundle I M)) :=
    ContMDiffOn.smul_section_of_tsupport (hσ.of_le (mod_cast le_top)).contMDiffOn hU hσU hv
  have hw0 : ∀ x ∉ tsupport σ, (σ • v) x = 0 := fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨σ • v, hw,
    isCompleteVectorField_of_isCompact_of_eq_zero_off (hw.of_le (mod_cast hn)) hσc hw0, ?_,
    fun x ↦ ⟨σ x, hσ01 x, rfl⟩, tsupport σ, hσc, hσU, hw0⟩
  filter_upwards [hσ1] with x hx
  simp [hx]

end TauCeti
