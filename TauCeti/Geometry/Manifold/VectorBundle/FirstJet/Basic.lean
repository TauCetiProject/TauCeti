/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Analysis.Calculus.Jet.FirstOrder
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Geometry.Manifold.ExtChartAt.PartialHomeomorph
import TauCeti.Geometry.Manifold.FiberBundle.CoordChange
import TauCeti.Geometry.Manifold.ExtChartAt.WrittenInModelSpace
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Topology.FiberBundle.Pullback

/-!
# The first-jet bundle of a vector bundle

For a `C^1` vector bundle `V → M` with model fibre `F` over a `C^1` manifold modelled on `E`, the
first-jet bundle `J¹V` records the value and the first derivative of local sections. We construct
it as a vector bundle with fibre `F × (E →L[𝕜] F)`. Over the domain of the preferred chart `φᵢ`
of `M` and the preferred trivialization `eᵢ` of `V` at a point `i`, a first jet is the value and
the chart derivative of a local representative `z ↦ eᵢ (s (φᵢ⁻¹ z))` of a section `s`. Changing
from `i` to `j` transforms these by `ContinuousLinearMap.firstJetPullback`: the value by the
coordinate change `g` of `V`, the derivative by the product rule for `g` and the chain rule for the
change of charts.

## Main definitions and results

* `TauCeti.FirstJetBundle.coordChange`: the first-jet coordinate changes. They satisfy the identity
  and cocycle laws (`TauCeti.FirstJetBundle.coordChange_self_apply`,
  `TauCeti.FirstJetBundle.coordChange_comp_apply`), the latter by the product and chain rules
  `TauCeti.FirstJetBundle.fderivWithin_fiberCoordChange_trans`, and they are `C^n` when `V` and `M`
  are `C^(n+1)` (`TauCeti.FirstJetBundle.contMDiffOn_coordChange`).
* `TauCeti.firstJetBundleCore` and `TauCeti.FirstJetBundle`: the vector bundle core and the
  first-jet bundle itself, a `C^n` vector bundle when `V` and `M` are `C^(n+1)`
  (`TauCeti.FirstJetBundle.contMDiffVectorBundle`).
* `TauCeti.FirstJetBundle.localRep`: the local representative of a section in a chart and
  trivialization. Local representatives in two charts are related by the coordinate change of `V`
  and the change of charts (`TauCeti.FirstJetBundle.localRep_eventuallyEq_fiberCoordChange`), and
  near the image of the base point it is linear in the section
  (`TauCeti.FirstJetBundle.localRep_add_eventuallyEq`,
  `TauCeti.FirstJetBundle.localRep_smul_eventuallyEq`). The local representatives of a continuous
  section are continuous where they are defined (`Continuous.continuousOn_localRep`). The
  transformation law and the smoothness of local representatives of smooth sections
  (`TauCeti.FirstJetBundle.localRep_eventuallyEq_coordChange_nhds`,
  `TauCeti.FirstJetBundle.contDiffAt_localRep`) hold for any fibre bundle with a normed model
  fibre, not only for vector bundles. In the chart and trivialization at the point itself, the
  local representative of a section `C^n` at that point is `C^n` with no smoothness assumption on
  `M` or `V` (`TauCeti.FirstJetBundle.contDiffAt_localRep_self`). A section built from local
  coordinates and a cutoff recovers the coordinates where the cutoff is one
  (`PartialEquiv.localRep_smul_symm_eq`).
* `TauCeti.FirstJetBundle.jet`: the first jet `j¹s(x)` of a section. For a section differentiable
  at the point, in every chart it is the value and the chart derivative of the local
  representative (`TauCeti.FirstJetBundle.trivializationAt_jet`), and it is a `C^n` section of
  `J¹V` for a `C^(n+1)` section `s` (`TauCeti.FirstJetBundle.contMDiff_jet`).
  For the trivial bundle over a model space it is `(s x, fderiv 𝕜 s x)`, and for a constant
  section `v` of a trivial bundle it is `(v, 0)` (`TauCeti.FirstJetBundle.jet_trivial_const`).
  Its vanishing is equivalent to zero value and chart derivative
  (`TauCeti.FirstJetBundle.jet_eq_zero_iff_localRep`).
* `TauCeti.FirstJetBundle.value` and `TauCeti.FirstJetBundle.ofDeriv`: the fibres of the projection
  `J¹V → V` and of the inclusion `Hom(TM, V) → J¹V` of continuous linear maps (for
  finite-dimensional fibres, `Hom(TM, V) = T*M ⊗ V`). The projection sends `j¹s(x)` to
  `s x` and is surjective (`TauCeti.FirstJetBundle.value_surjective`), the inclusion is injective
  (`TauCeti.FirstJetBundle.ofDeriv_injective`), their composite is zero
  (`TauCeti.FirstJetBundle.value_comp_ofDeriv`), and the sequence
  `0 → Hom(TₓM, Vₓ) → J¹Vₓ → Vₓ → 0` is exact in the middle
  (`TauCeti.FirstJetBundle.range_ofDeriv`), hence exact. The
  inclusion is intrinsic: in every chart it reads `L` in that chart and trivialization
  (`TauCeti.FirstJetBundle.coordChange_ofDeriv`).
* `TauCeti.FirstJetBundle.jet_snd_eq_mfderiv` and `TauCeti.FirstJetBundle.jet_snd_eq_mvfderiv`:
  the derivative coordinate of `j¹s(x)` is the manifold derivative of `s` read in the
  trivialization at `x`. For `s` differentiable at `x`, the derivative of `s` read in the chart
  of the total space at `s x` is `u ↦ (u, A u)` for this coordinate `A`
  (`TauCeti.FirstJetBundle.mfderiv_section_apply`). For a section `σ` of a trivial bundle it is
  `mvfderiv I σ x`
  (`TauCeti.FirstJetBundle.jet_trivial_snd_eq_mvfderiv`), so the first jet is
  `(σ x, mvfderiv I σ x)` (`TauCeti.FirstJetBundle.jet_trivial`); there the value of a jet is its
  value coordinate (`TauCeti.FirstJetBundle.value_trivial`) and the jet of `L` is `(0, L)`
  (`TauCeti.FirstJetBundle.ofDeriv_trivial`).
* `TauCeti.FirstJetBundle.exists_contMDiffAt_jet_eq`: every first jet is the first jet of a
  section that is `C^n` at the base point. More precisely, a first jet with coordinates `(w, A)` in
  a first-jet chart is the first jet of the section `TauCeti.FirstJetBundle.affineSection` which
  reads as the affine map `z ↦ w + A (z - φ y)` in that chart
  (`TauCeti.FirstJetBundle.jet_affineSection`); when `M` and `V` are `C^n`, this section is `C^n`
  on the whole first-jet chart domain (`TauCeti.FirstJetBundle.contMDiffAt_affineSection`).

* `TopologicalSpace.Opens.localRep_restrict_eq_of_mem_extChartAt_target`: pulling a section back
  along an open inclusion leaves its local representative unchanged on the inherited chart target.
  Use this equality to compare the first jets of the original and restricted sections: first
  identify their local representatives on that target, then compare their derivatives.

The construction follows Mathlib's `tangentBundleCore`: the bundle is indexed by the points of `M`,
and derivatives in charts are taken within `range I`, so manifolds with boundary are allowed.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.16–12.17.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*)

namespace FirstJetBundle

variable [TopologicalSpace F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- The domain of the first-jet chart at `i`: the points where both the preferred trivialization
of `V` and the preferred chart of `M` at `i` are defined. -/
def baseSet (i : M) : Set M :=
  (trivializationAt F V i).baseSet ∩ (chartAt H i).source

/-- A point lies in the first-jet chart domain at `i` when both the preferred trivialization of
`V` and the preferred chart of `M` at `i` are defined there. -/
@[simp]
theorem mem_baseSet_iff {i y : M} :
    y ∈ baseSet (H := H) F V i ↔
      y ∈ (trivializationAt F V i).baseSet ∧ y ∈ (chartAt H i).source :=
  (Iff.rfl)

variable {F V} in
/-- A point `y` lies in the first-jet chart domain at `i` of a pullback `f*V` when the preferred
trivialization of `V` at `f i` is defined at `f y` and the preferred chart at `i` is defined at
`y`. -/
theorem mem_baseSet_pullback_iff {H' : Type*} [TopologicalSpace H'] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [∀ y, Nonempty (V y)] {K : Type*} [FunLike K N M]
    [ContinuousMapClass K N M] {f : K} {i y : N} :
    y ∈ baseSet (H := H') F ((f : N → M) *ᵖ V) i ↔
      f y ∈ (trivializationAt F V (f i)).baseSet ∧ y ∈ (chartAt H' i).source := by
  rw [mem_baseSet_iff]
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_baseSet, mem_preimage]

/-- The first-jet chart domains are open. -/
theorem isOpen_baseSet (i : M) : IsOpen (baseSet (H := H) F V i) :=
  (trivializationAt F V i).open_baseSet.inter (chartAt H i).open_source

/-- A point lies in the domain of its own first-jet chart. -/
theorem mem_baseSet_self (i : M) : i ∈ baseSet (H := H) F V i :=
  ⟨mem_baseSet_trivializationAt F V i, mem_chart_source H i⟩

/-- The first-jet chart domain at `i` lies in the base set of the preferred trivialization of `V`
at `i`. -/
theorem baseSet_subset_trivializationAt_baseSet (i : M) :
    baseSet (H := H) F V i ⊆ (trivializationAt F V i).baseSet :=
  inter_subset_left

/-- In the total space of any fibre bundle over `M`, the points near `p₀` lie over the first-jet
chart domain at the base point of `p₀`. -/
theorem eventually_proj_mem_baseSet {F' : Type*} [TopologicalSpace F'] {V' : M → Type*}
    [TopologicalSpace (TotalSpace F' V')] [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V']
    (p₀ : TotalSpace F' V') : ∀ᶠ p in 𝓝 p₀, p.proj ∈ baseSet (H := H) F V p₀.proj :=
  (FiberBundle.continuous_proj F' V').continuousAt.preimage_mem_nhds
    ((isOpen_baseSet F V p₀.proj).mem_nhds (mem_baseSet_self F V p₀.proj))

variable {F V}

/-- A point of the first-jet chart domain at `i` lies in the source of the extended chart at
`i`. -/
theorem mem_extChartAt_source_of_mem_baseSet {i y : M}
    (hy : y ∈ baseSet (H := H) F V i) : y ∈ (extChartAt I i).source := by
  rw [extChartAt_source]
  exact hy.2

/-- The extended chart at `i` is differentiable at every point of the first-jet chart domain at
`i`. -/
theorem mdifferentiableAt_extChartAt_of_mem_baseSet [IsManifold I 1 M] {i y : M}
    (hy : y ∈ baseSet (H := H) F V i) : MDifferentiableAt I 𝓘(𝕜, E) (extChartAt I i) y :=
  mdifferentiableAt_extChartAt (by simpa using ((mem_baseSet_iff F V).1 hy).2)

/-- A point of the first-jet chart domain at `i` lies in the base set of the preferred
trivialization of the tangent bundle at `i`. -/
theorem mem_baseSet_trivializationAt_tangentSpace_of_mem_baseSet [IsManifold I 1 M] {i y : M}
    (hy : y ∈ baseSet (H := H) F V i) :
    y ∈ (trivializationAt E (TangentSpace I : M → Type _) i).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  exact ((mem_baseSet_iff F V).1 hy).2

/-- Near the image in the extended chart at `j` of a point `y` of the first-jet chart domain at `i`
and the chart domain at `j`, in the whole model space, the inverse of that extended chart lands in
the first-jet chart domain at `i`. -/
theorem eventually_extChartAt_symm_mem_baseSet_nhds {i j y : M}
    (hi : y ∈ baseSet (H := H) F V i) (hj : y ∈ (chartAt H j).source) :
    ∀ᶠ z in 𝓝 (extChartAt I j y), (extChartAt I j).symm z ∈ baseSet (H := H) F V i :=
  extChartAt_preimage_mem_nhds' (by rwa [extChartAt_source]) ((isOpen_baseSet F V i).mem_nhds hi)

/-- Near the image in the extended chart at `j` of a point `y` of the first-jet chart domain at `i`
and the chart domain at `j`, the inverse of that extended chart lands in the first-jet chart domain
at `i`. -/
theorem eventually_extChartAt_symm_mem_baseSet {i j y : M}
    (hi : y ∈ baseSet (H := H) F V i) (hj : y ∈ (chartAt H j).source) :
    ∀ᶠ z in 𝓝[range I] extChartAt I j y, (extChartAt I j).symm z ∈ baseSet (H := H) F V i :=
  mem_nhdsWithin_of_mem_nhds (eventually_extChartAt_symm_mem_baseSet_nhds I hi hj)

/-- On a boundaryless manifold, the change of extended charts from `j` to `i` is `C^n` at the
image of a point of the first-jet chart domains at `i` and `j` when `M` is. -/
theorem contDiffAt_ext_coord_change_of_mem_baseSet [I.Boundaryless] {n : ℕ∞ω} [IsManifold I n M]
    {i j y : M} (hi : y ∈ baseSet (H := H) F V i) (hj : y ∈ baseSet (H := H) F V j) :
    ContDiffAt 𝕜 n (extChartAt I i ∘ (extChartAt I j).symm) (extChartAt I j y) :=
  contDiffAt_ext_coord_change_extChartAt ((mem_baseSet_iff F V).1 hi).2
    ((mem_baseSet_iff F V).1 hj).2

end FirstJetBundle

section

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommMonoid (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

namespace FirstJetBundle

/-- The coordinate change of `V` from the trivialization at `i` to the one at `j`, written in
the extended chart at `j`. -/
def fiberCoordChange (i j : M) (z : E) : F →L[𝕜] F :=
  (trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) ((extChartAt I j).symm z)

/-- `fiberCoordChange` is the coordinate change of `V` at the point with chart coordinate `z`. -/
theorem fiberCoordChange_apply (i j : M) (z : E) :
    fiberCoordChange I F V i j z =
      (trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) ((extChartAt I j).symm z) :=
  (rfl)

variable {I F V}

/-- At the image of a point of the chart domain, `fiberCoordChange` is the coordinate change of
`V` at that point. -/
theorem fiberCoordChange_extChartAt {i j y : M} (hy : y ∈ (chartAt H j).source) :
    fiberCoordChange I F V i j (extChartAt I j y) =
      (trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) y := by
  rw [fiberCoordChange_apply, (extChartAt I j).left_inv (by rwa [extChartAt_source])]

/-- The coordinate change of `V`, written in a chart, is `C^n` when `M` and `V` are. -/
theorem contDiffWithinAt_fiberCoordChange {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] {i j y : M} (hi : y ∈ (trivializationAt F V i).baseSet)
    (hj : y ∈ baseSet (H := H) F V j) :
    ContDiffWithinAt 𝕜 n (fiberCoordChange I F V i j) (range I) (extChartAt I j y) := by
  have hy := mem_extChartAt_source_of_mem_baseSet I hj
  have h₁ : ContMDiffAt I 𝓘(𝕜, F →L[𝕜] F) n (fun b ↦
      ((trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) b : F →L[𝕜] F))
      ((extChartAt I j).symm (extChartAt I j y)) := by
    rw [(extChartAt I j).left_inv hy]
    exact contMDiffAt_coordChangeL hi hj.1
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 (h₁.comp_contMDiffWithinAt _
    (contMDiffWithinAt_extChartAt_symm_range j ((extChartAt I j).map_source hy)))

/-- The coordinate change of `V`, written in a chart, has its chart derivative as a derivative
when `M` and `V` are `C^1`. -/
theorem hasFDerivWithinAt_fiberCoordChange [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
    {i j y : M} (hi : y ∈ (trivializationAt F V i).baseSet) (hj : y ∈ baseSet (H := H) F V j) :
    HasFDerivWithinAt (fiberCoordChange I F V i j)
      (fderivWithin 𝕜 (fiberCoordChange I F V i j) (range I) (extChartAt I j y)) (range I)
      (extChartAt I j y) :=
  ((contDiffWithinAt_fiberCoordChange (n := 1) hi hj).differentiableWithinAt
    one_ne_zero).hasFDerivWithinAt

/-- On a boundaryless manifold, the coordinate change of `V`, written in a chart, is `C^n` at the
image of a point of the chart domains when `M` and `V` are. -/
theorem contDiffAt_fiberCoordChange [I.Boundaryless] {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffVectorBundle n F V I] {i j y : M} (hi : y ∈ (trivializationAt F V i).baseSet)
    (hj : y ∈ baseSet (H := H) F V j) :
    ContDiffAt 𝕜 n (fiberCoordChange I F V i j) (extChartAt I j y) := by
  have h := contDiffWithinAt_fiberCoordChange (I := I) (n := n) hi hj
  rwa [I.range_eq_univ, contDiffWithinAt_univ] at h

section

variable (I F V) [IsManifold I 1 M]

/-- The change of first-jet coordinates at `y` from the chart and trivialization at `i` to the
ones at `j`: the value transforms by the coordinate change of `V`, and the derivative by the
product rule for this coordinate change and the chain rule for the change of charts. -/
def coordChange (i j y : M) : (F × (E →L[𝕜] F)) →L[𝕜] F × (E →L[𝕜] F) :=
  ContinuousLinearMap.firstJetPullback
    ((trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) y)
    (fderivWithin 𝕜 (fiberCoordChange I F V i j) (range I) (extChartAt I j y))
    (tangentCoordChange I j i y)

/-- The first-jet coordinate change, written out on a jet `(v, A)`. -/
theorem coordChange_apply (i j y : M) (v : F × (E →L[𝕜] F)) :
    coordChange I F V i j y v =
      ((trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) y v.1,
        (fderivWithin 𝕜 (fiberCoordChange I F V i j) (range I) (extChartAt I j y)).flip v.1 +
          ((trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) y : F →L[𝕜] F).comp
            (v.2.comp (tangentCoordChange I j i y))) :=
  ContinuousLinearMap.firstJetPullback_apply _ _ _ _

end

/-- The first-jet coordinate changes of a `C^(n+1)` vector bundle over a `C^(n+1)` manifold are
`C^n`. -/
theorem contMDiffOn_coordChange {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] (i j : M) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    ContMDiffOn I 𝓘(𝕜, (F × (E →L[𝕜] F)) →L[𝕜] F × (E →L[𝕜] F)) n (coordChange I F V i j)
      (baseSet (H := H) F V i ∩ baseSet (H := H) F V j) := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  set U := baseSet (H := H) F V i ∩ baseSet (H := H) F V j
  have hUj : U ⊆ (chartAt H j).source := fun y hy ↦ hy.2.2
  set T := (extChartAt I j).target ∩ (extChartAt I j).symm ⁻¹'
    (baseSet (H := H) F V i ∩ baseSet (H := H) F V j)
  have hT : ∀ z ∈ T, ContDiffWithinAt 𝕜 (n + 1) (fiberCoordChange I F V i j) (range I) z := by
    rintro z ⟨hz, hzU⟩
    rw [← (extChartAt I j).right_inv hz]
    exact contDiffWithinAt_fiberCoordChange hzU.1.1 hzU.2
  have hTr : T ⊆ range I := fun z hz ↦ extChartAt_target_subset_range j hz.1
  -- The coordinate change, written in the chart at `j`.
  have hΨ : ContDiffOn 𝕜 n (fun z ↦ ContinuousLinearMap.firstJetPullback
      (fiberCoordChange I F V i j z) (fderivWithin 𝕜 (fiberCoordChange I F V i j) (range I) z)
      (fderivWithin 𝕜 (extChartAt I i ∘ (extChartAt I j).symm) (range I) z)) T := by
    refine ContDiffOn.firstJetPullback (fun z hz ↦ ((hT z hz).mono hTr).of_le le_self_add)
      (fun z hz ↦ (((hT z hz).fderivWithin_right I.uniqueDiffOn le_rfl (hTr hz))).mono hTr) ?_
    refine (contDiffOn_fderiv_coord_change (I := I) (n := n) ⟨chartAt H j, chart_mem_atlas H j⟩
      ⟨chartAt H i, chart_mem_atlas H i⟩).mono ?_
    rintro z ⟨hz, hzU⟩
    refine ⟨hz, ?_⟩
    simp only [mem_preimage, PartialEquiv.symm_symm, OpenPartialHomeomorph.extend_source]
    exact hzU.1.2
  have hmaps : MapsTo (extChartAt I j) U T := fun y hy ↦ by
    have hy' := mem_extChartAt_source_of_mem_baseSet I hy.2
    exact ⟨(extChartAt I j).map_source hy', by rwa [mem_preimage, (extChartAt I j).left_inv hy']⟩
  refine ((contMDiffOn_iff_contDiffOn.2 hΨ).comp (contMDiffOn_extChartAt.mono hUj)
    hmaps).congr fun y hy ↦ ?_
  rw [Function.comp_apply, fiberCoordChange_extChartAt (hUj hy), coordChange,
    tangentCoordChange_def]

variable [IsManifold I 1 M]

/-- The first-jet coordinate change from a chart to itself is the identity. -/
theorem coordChange_self_apply {i y : M} (hy : y ∈ baseSet (H := H) F V i)
    (v : F × (E →L[𝕜] F)) : coordChange I F V i i y v = v := by
  have hy' := mem_extChartAt_source_of_mem_baseSet I hy
  have hderiv : fderivWithin 𝕜 (fiberCoordChange I F V i i) (range I) (extChartAt I i y) = 0 := by
    refine ((hasFDerivWithinAt_const (ContinuousLinearMap.id 𝕜 F) _ _).congr_of_eventuallyEq
      ?_ ?_).fderivWithin (I.uniqueDiffOn _ (extChartAt_target_subset_range i
        ((extChartAt I i).map_source hy')))
    · filter_upwards [eventually_extChartAt_symm_mem_baseSet I hy hy.2] with z hz
      ext w
      exact (trivializationAt F V i).coordChangeL_same_apply 𝕜 hz.1 w
    · ext w
      rw [fiberCoordChange_extChartAt hy.2]
      exact (trivializationAt F V i).coordChangeL_same_apply 𝕜 hy.1 w
  have hc : tangentCoordChange I i i y = ContinuousLinearMap.id 𝕜 E := by
    ext w
    exact tangentCoordChange_self hy'
  rw [coordChange_apply, hderiv, hc]
  refine Prod.ext ((trivializationAt F V i).coordChangeL_same_apply 𝕜 hy.1 v.1) ?_
  ext w
  simp [(trivializationAt F V i).coordChangeL_same_apply 𝕜 hy.1]

variable [ContMDiffVectorBundle 1 F V I]

/-- **Product and chain rule for the coordinate changes of `V`**: the chart derivative of the
coordinate change from `i` to `k` is assembled from those from `i` to `j` and from `j` to `k`. -/
theorem fderivWithin_fiberCoordChange_trans {i j k y : M}
    (hi : y ∈ (trivializationAt F V i).baseSet) (hj : y ∈ baseSet (H := H) F V j)
    (hk : y ∈ baseSet (H := H) F V k) :
    fderivWithin 𝕜 (fiberCoordChange I F V i k) (range I) (extChartAt I k y) =
      (ContinuousLinearMap.compL 𝕜 F F F
          ((trivializationAt F V j).coordChangeL 𝕜 (trivializationAt F V k) y)).comp
        ((fderivWithin 𝕜 (fiberCoordChange I F V i j) (range I) (extChartAt I j y)).comp
          (tangentCoordChange I k j y)) +
      ((ContinuousLinearMap.compL 𝕜 F F F).flip
          ((trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) y)).comp
        (fderivWithin 𝕜 (fiberCoordChange I F V j k) (range I) (extChartAt I k y)) := by
  have hj' := mem_extChartAt_source_of_mem_baseSet I hj
  have hk' := mem_extChartAt_source_of_mem_baseSet I hk
  have hy : (extChartAt I j ∘ (extChartAt I k).symm) (extChartAt I k y) = extChartAt I j y := by
    rw [Function.comp_apply, (extChartAt I k).left_inv hk']
  -- The derivative of the coordinate change from `i` to `j`, along the change of charts.
  have hij : HasFDerivWithinAt (fun z ↦ fiberCoordChange I F V i j
      ((extChartAt I j ∘ (extChartAt I k).symm) z))
      ((fderivWithin 𝕜 (fiberCoordChange I F V i j) (range I) (extChartAt I j y)).comp
        (tangentCoordChange I k j y)) (range I) (extChartAt I k y) := by
    have h : HasFDerivWithinAt (fiberCoordChange I F V i j)
        (fderivWithin 𝕜 (fiberCoordChange I F V i j) (range I) (extChartAt I j y)) (range I)
        ((extChartAt I j ∘ (extChartAt I k).symm) (extChartAt I k y)) := by
      rw [hy]
      exact hasFDerivWithinAt_fiberCoordChange hi hj
    exact h.comp _ (hasFDerivWithinAt_tangentCoordChange ⟨hk', hj'⟩)
      (mapsTo_extChartAt_comp_extChartAt_symm I j k _)
  have hprod := (hasFDerivWithinAt_fiberCoordChange (I := I) hj.1 hk).clm_comp hij
  rw [fiberCoordChange_extChartAt hk.2, hy, fiberCoordChange_extChartAt hj.2] at hprod
  refine (hprod.congr_of_eventuallyEq ?_ ?_).fderivWithin
    (I.uniqueDiffOn _ (extChartAt_target_subset_range k ((extChartAt I k).map_source hk')))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds' hk'
        ((trivializationAt F V i).open_baseSet.mem_nhds hi)),
      eventually_extChartAt_symm_mem_baseSet I hj hk.2,
      eventually_extChartAt_symm_mem_baseSet I hk hk.2] with z hzi hzj hzk
    ext w
    simp only [fiberCoordChange_apply, Function.comp_apply, ContinuousLinearMap.coe_comp,
      (extChartAt I j).left_inv (mem_extChartAt_source_of_mem_baseSet I hzj)]
    exact ((trivializationAt F V i).coordChangeL_coordChangeL_apply 𝕜 _ _ hzi hzj.1
      hzk.1 w).symm
  · ext w
    simp only [fiberCoordChange_extChartAt hk.2, ContinuousLinearMap.coe_comp,
      Function.comp_apply, (extChartAt I k).left_inv hk', fiberCoordChange_extChartAt hj.2]
    exact ((trivializationAt F V i).coordChangeL_coordChangeL_apply 𝕜 _ _ hi hj.1 hk.1
      w).symm

/-- **Cocycle law for first-jet coordinate changes**. -/
theorem coordChange_comp_apply {i j k y : M} (hi : y ∈ baseSet (H := H) F V i)
    (hj : y ∈ baseSet (H := H) F V j) (hk : y ∈ baseSet (H := H) F V k)
    (v : F × (E →L[𝕜] F)) :
    coordChange I F V j k y (coordChange I F V i j y v) = coordChange I F V i k y v := by
  have hcomp : (tangentCoordChange I j i y).comp (tangentCoordChange I k j y) =
      tangentCoordChange I k i y := by
    ext w
    exact tangentCoordChange_comp ⟨⟨mem_extChartAt_source_of_mem_baseSet I hk,
      mem_extChartAt_source_of_mem_baseSet I hj⟩, mem_extChartAt_source_of_mem_baseSet I hi⟩
  have ha : ((trivializationAt F V j).coordChangeL 𝕜 (trivializationAt F V k) y :
      F →L[𝕜] F).comp
        ((trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V j) y : F →L[𝕜] F) =
      ((trivializationAt F V i).coordChangeL 𝕜 (trivializationAt F V k) y : F →L[𝕜] F) := by
    ext w
    exact (trivializationAt F V i).coordChangeL_coordChangeL_apply 𝕜 _ _ hi.1 hj.1 hk.1 w
  rw [coordChange, coordChange, coordChange, ← ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.firstJetPullback_comp, ha, hcomp,
    fderivWithin_fiberCoordChange_trans hi.1 hj hk]

end FirstJetBundle

section

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- The vector bundle core of the first-jet bundle of `V`, indexed by the points of `M`. Over the
chart at `i`, a first jet is described by the value and the chart derivative of the local
representative of a section in the preferred trivialization of `V` at `i`. -/
def firstJetBundleCore : VectorBundleCore 𝕜 M (F × (E →L[𝕜] F)) M where
  baseSet := FirstJetBundle.baseSet F V
  isOpen_baseSet := FirstJetBundle.isOpen_baseSet F V
  indexAt := id
  mem_baseSet_at := FirstJetBundle.mem_baseSet_self F V
  coordChange := FirstJetBundle.coordChange I F V
  coordChange_self _ _ hy v := FirstJetBundle.coordChange_self_apply hy v
  continuousOn_coordChange i j := by
    have : IsManifold I (0 + 1) M := by simpa
    have : ContMDiffVectorBundle (0 + 1) F V I := by simpa
    exact (FirstJetBundle.contMDiffOn_coordChange (n := 0) i j).continuousOn
  coordChange_comp _ _ _ _ hy v := FirstJetBundle.coordChange_comp_apply hy.1.1 hy.1.2 hy.2 v

/-- The first-jet chart domains are the domains of `FirstJetBundle.baseSet`. -/
@[simp]
theorem firstJetBundleCore_baseSet :
    (firstJetBundleCore I F V).baseSet = FirstJetBundle.baseSet (H := H) F V := (rfl)

/-- The first-jet chart at a point is the one indexed by that point. -/
@[simp]
theorem firstJetBundleCore_indexAt (x : M) : (firstJetBundleCore I F V).indexAt x = x := (rfl)

/-- The coordinate changes of `firstJetBundleCore` are `FirstJetBundle.coordChange`. -/
@[simp]
theorem firstJetBundleCore_coordChange :
    (firstJetBundleCore I F V).coordChange = FirstJetBundle.coordChange I F V := (rfl)

/-- The first-jet bundle `J¹V` of a vector bundle `V`. Its fibre over `x` is
`F × (E →L[𝕜] F)`, read as the value and the chart derivative of the local representative of a
section in the preferred chart of `M` and the preferred trivialization of `V` at `x`. -/
abbrev FirstJetBundle : M → Type _ :=
  (firstJetBundleCore I F V).Fiber

namespace FirstJetBundle

variable {I F V} {x : M}

/-! The fibre `FirstJetBundle I F V x` is a type synonym for `F × (E →L[𝕜] F)`, so the `Prod`
coordinate lemmas do not fire on its algebraic operations; these restate them. -/

/-- The value coordinate of the zero jet is zero. -/
@[simp]
theorem fst_zero : (0 : FirstJetBundle I F V x).1 = 0 := (rfl)

/-- The derivative coordinate of the zero jet is zero. -/
@[simp]
theorem snd_zero : (0 : FirstJetBundle I F V x).2 = 0 := (rfl)

/-- The value coordinate of a sum of jets is the sum of the value coordinates. -/
@[simp]
theorem fst_add (j k : FirstJetBundle I F V x) : (j + k).1 = j.1 + k.1 := (rfl)

/-- The derivative coordinate of a sum of jets is the sum of the derivative coordinates. -/
@[simp]
theorem snd_add (j k : FirstJetBundle I F V x) : (j + k).2 = j.2 + k.2 := (rfl)

/-- The value coordinate of the negative of a jet is the negative of its value coordinate. -/
@[simp]
theorem fst_neg (j : FirstJetBundle I F V x) : (-j).1 = -j.1 := (rfl)

/-- The derivative coordinate of the negative of a jet is the negative of its derivative
coordinate. -/
@[simp]
theorem snd_neg (j : FirstJetBundle I F V x) : (-j).2 = -j.2 := (rfl)

/-- The value coordinate of a difference of jets is the difference of the value coordinates. -/
@[simp]
theorem fst_sub (j k : FirstJetBundle I F V x) : (j - k).1 = j.1 - k.1 := (rfl)

/-- The derivative coordinate of a difference of jets is the difference of the derivative
coordinates. -/
@[simp]
theorem snd_sub (j k : FirstJetBundle I F V x) : (j - k).2 = j.2 - k.2 := (rfl)

/-- The value coordinate of a scalar multiple of a jet is the scalar multiple of its value
coordinate. -/
@[simp]
theorem smul_fst (c : 𝕜) (j : FirstJetBundle I F V x) : (c • j).1 = c • j.1 := (rfl)

/-- The derivative coordinate of a scalar multiple of a jet is the scalar multiple of its
derivative coordinate. -/
@[simp]
theorem smul_snd (c : 𝕜) (j : FirstJetBundle I F V x) : (c • j).2 = c • j.2 := (rfl)

end FirstJetBundle

end

/-- The vector bundle core of the first-jet bundle of a `C^(n+1)` vector bundle over a `C^(n+1)`
manifold has `C^n` coordinate changes. -/
theorem firstJetBundleCore_isContMDiff {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    (firstJetBundleCore I F V).IsContMDiff I n :=
  ⟨FirstJetBundle.contMDiffOn_coordChange⟩

/-- The first-jet bundle of a `C^(n+1)` vector bundle over a `C^(n+1)` manifold is a `C^n`
vector bundle. -/
theorem FirstJetBundle.contMDiffVectorBundle {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    ContMDiffVectorBundle n (F × (E →L[𝕜] F)) (FirstJetBundle I F V) I := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
  have := firstJetBundleCore_isContMDiff I F V (n := n)
  exact (firstJetBundleCore I F V).instContMDiffVectorBundle

/-- The first-jet bundle of a smooth vector bundle over a smooth manifold is smooth. -/
instance [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] :
    ContMDiffVectorBundle ∞ (F × (E →L[𝕜] F)) (FirstJetBundle I F V) I := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) F V I := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ F V I)
  exact FirstJetBundle.contMDiffVectorBundle I F V

/-- The first-jet bundle of an analytic vector bundle over an analytic manifold is analytic. -/
instance [IsManifold I ω M] [ContMDiffVectorBundle ω F V I] :
    ContMDiffVectorBundle ω (F × (E →L[𝕜] F)) (FirstJetBundle I F V) I := by
  have : IsManifold I (ω + 1) M := by simpa using (inferInstance : IsManifold I ω M)
  have : ContMDiffVectorBundle (ω + 1) F V I := by
    simpa using (inferInstance : ContMDiffVectorBundle ω F V I)
  exact FirstJetBundle.contMDiffVectorBundle I F V

end

namespace FirstJetBundle

section

variable [TopologicalSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- The local representative `z ↦ eᵢ (s (φᵢ⁻¹ z))` of a section `s` of `V` in the extended chart
`φᵢ` and the preferred trivialization `eᵢ` at `i`. -/
def localRep (s : ∀ x, V x) (i : M) (z : E) : F :=
  (trivializationAt F V i ⟨(extChartAt I i).symm z, s ((extChartAt I i).symm z)⟩).2

/-- The local representative at `z` is the value of the section at the point with chart
coordinate `z`, read in the trivialization at `i`. -/
theorem localRep_apply (s : ∀ x, V x) (i : M) (z : E) :
    localRep I F s i z =
      (trivializationAt F V i ⟨(extChartAt I i).symm z, s ((extChartAt I i).symm z)⟩).2 :=
  (rfl)

variable {I F} in
/-- The local representative of a pulled-back section `s ∘ f` in the chart of `N` at `x₀` and the
pulled-back trivialization is the reading of `s` in the trivialization of `V` at `f x₀`, at the
image under `f` of the point with chart coordinate `z`. -/
theorem localRep_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [∀ y, Nonempty (V y)] {K : Type*} [FunLike K N M]
    [ContinuousMapClass K N M] (f : K) (s : ∀ y, V y) (x₀ : N) (z : E') :
    localRep J F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) x₀ z =
      (trivializationAt F V (f x₀)
        ⟨f ((extChartAt J x₀).symm z), s (f ((extChartAt J x₀).symm z))⟩).2 := by
  -- The pulled-back section is a term of `(f*V) y`, which is `V (f y)` only after unfolding, so
  -- the pullback chart lemma is applied as a term rather than rewritten.
  have h := Pullback.trivializationAt_snd f x₀ (⟨(extChartAt J x₀).symm z,
    s (f ((extChartAt J x₀).symm z))⟩ : TotalSpace F ((f : N → M) *ᵖ V))
  rw [Pullback.lift_mk] at h
  exact (localRep_apply J F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) x₀ z).trans h

variable {I F} in
/-- Restricting a section by pullback along an open inclusion preserves its local representative
on the inherited extended chart target. To compare the local first jets, use this equality to
identify the representatives on that target before taking derivatives. -/
theorem _root_.TopologicalSpace.Opens.localRep_restrict_eq_of_mem_extChartAt_target
    (U : TopologicalSpace.Opens M) (s : ∀ y, V y) (x : U)
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    haveI : ∀ y, Nonempty (V y) := fun y ↦ ⟨s y⟩
    localRep I F (V := (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V)
        (fun y : U ↦ s (y : M)) x z = localRep I F s (x : M) z := by
  let : ∀ y, Nonempty (V y) := fun y ↦ ⟨s y⟩
  let f : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  let y := (extChartAt I x).symm z
  calc
    localRep I F (V := f *ᵖ V) (fun y ↦ s (f y)) x z =
        (trivializationAt F V (x : M) ⟨(y : M), s (y : M)⟩).2 :=
      localRep_pullback f s x z
    _ = localRep I F s (x : M) z :=
      (congrArg (fun w : M ↦ (trivializationAt F V (x : M) ⟨w, s w⟩).2)
        (U.coe_extChartAt_symm_apply x hz)).trans (localRep_apply I F s (x : M) z).symm

/-- At the image of a point of the chart domain, the local representative is the trivialized
value of the section. -/
theorem localRep_extChartAt (s : ∀ x, V x) {i y : M} (hy : y ∈ (chartAt H i).source) :
    localRep I F s i (extChartAt I i y) = (trivializationAt F V i ⟨y, s y⟩).2 := by
  rw [localRep_apply, (extChartAt I i).left_inv (by rwa [extChartAt_source])]

variable {I F} in
/-- Near the image of `y`, the local representative of a pulled-back section `s ∘ f` is the local
representative of `s` after `f` written in charts. -/
theorem localRep_pullback_eventuallyEq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [∀ y, Nonempty (V y)] {K : Type*} [FunLike K N M]
    [ContinuousMapClass K N M] (f : K) (s : ∀ y, V y) {i y : N}
    (hy : y ∈ (chartAt H' i).source) (hfy : f y ∈ (chartAt H (f i)).source) :
    localRep J F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) i =ᶠ[𝓝 (extChartAt J i y)]
      fun z ↦ localRep I F s (f i) (writtenInExtChartAt J I i f z) := by
  have hy' : y ∈ (extChartAt J i).source := by rwa [extChartAt_source]
  filter_upwards [extChartAt_preimage_mem_nhds' hy' ((map_continuous f).continuousAt
    ((chartAt H (f i)).open_source.mem_nhds hfy))] with z hz
  rw [localRep_pullback]
  exact (localRep_extChartAt I F s hz).symm

/-- **Transformation law for local representatives** in an arbitrary fibre bundle. Near the image
of a point `y` of the first-jet chart domains at `i` and `j`, the local representative at `j` is the
coordinate change of `V` from `i` to `j`, a possibly nonlinear map of `F`, applied to the local
representative at `i` after the change of charts. -/
theorem localRep_eventuallyEq_coordChange_nhds (s : ∀ x, V x) {i j y : M}
    (hi : y ∈ baseSet (H := H) F V i) (hj : y ∈ baseSet (H := H) F V j) :
    localRep I F s j =ᶠ[𝓝 (extChartAt I j y)] fun z ↦
      (trivializationAt F V i).coordChange (trivializationAt F V j) ((extChartAt I j).symm z)
        (localRep I F s i ((extChartAt I i ∘ (extChartAt I j).symm) z)) := by
  filter_upwards [eventually_extChartAt_symm_mem_baseSet_nhds I hi hj.2] with z hzi
  rw [Function.comp_apply, localRep_extChartAt I F s hzi.2, localRep_apply]
  exact (Trivialization.coordChange_apply_snd _ _
    (p := (⟨_, s ((extChartAt I j).symm z)⟩ : TotalSpace F V)) hzi.1).symm

variable {I F} in
/-- In a restriction `c` of the preferred chart, the local representative of a section built
from coordinates `k` and a cutoff `ρ` recovers `k` wherever the cutoff equals one. -/
theorem _root_.PartialEquiv.localRep_smul_symm_eq {R : Type*} [Monoid R] [∀ y, Nonempty (V y)]
    [∀ y, MulAction R (V y)] {x : M} {ρ : M → R} {k : E → F} {z : E} (c : PartialEquiv M E)
    (hs : c.source ⊆ (chartAt H x).source ∩ (trivializationAt F V x).baseSet)
    (hc : ∀ y ∈ c.source, c y = extChartAt I x y) (hz : z ∈ c.target) (hρ : ρ (c.symm z) = 1) :
    localRep I F (fun y ↦ ρ y • (trivializationAt F V x).symm y (k (c y))) x z = k z := by
  have he := c.symm_eq_extChartAt_symm (by
    rw [extChartAt_source]
    exact hs.trans inter_subset_left) hc hz
  rw [localRep_apply, ← he, hρ, one_smul,
    (trivializationAt F V x).apply_mk_symm (hs (c.map_target hz)).2, c.right_inv hz]

variable {F} in
/-- The readings of a continuous section in the preferred charts are continuous where they are
defined. -/
theorem _root_.Continuous.continuousOn_localRep {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (i : M) :
    ContinuousOn (localRep I F s i)
      ((extChartAt I i).target ∩ (extChartAt I i).symm ⁻¹' (trivializationAt F V i).baseSet) := by
  have hs' : ContinuousOn (fun x ↦ (trivializationAt F V i ⟨x, s x⟩).2)
      (trivializationAt F V i).baseSet :=
    continuous_snd.comp_continuousOn ((trivializationAt F V i).continuousOn.comp
      hs.continuousOn fun _ hy ↦ (trivializationAt F V i).mem_source.2 hy)
  exact (hs'.comp ((continuousOn_extChartAt_symm i).mono inter_subset_left)
    fun _ hy ↦ hy.2).congr fun z _ ↦ localRep_apply I F s i z

end

section

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- The local representative in the chart and trivialization at `i` of a section that is `C^n` at
a point `y` of the first-jet chart domain at `i` is `C^n` within `range I` at the image of `y`,
when `M` and `V` are. The transition functions of `V` need not be linear. -/
theorem contDiffWithinAt_localRep {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffFiberBundle n F V I 𝓘(𝕜, F)] {s : ∀ x, V x} {i y : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (hi : y ∈ baseSet (H := H) F V i) :
    ContDiffWithinAt 𝕜 n (localRep I F s i) (range I) (extChartAt I i y) := by
  have hy := mem_extChartAt_source_of_mem_baseSet I hi
  -- The fibre coordinate of `s` in the trivialization at `y` is `C^n` at `y`, hence so is its
  -- fibre coordinate in the trivialization at `i`, which is its coordinate change.
  have hc := Trivialization.contMDiffAt_coordChange (IB := I) (IF := 𝓘(𝕜, F)) (n := n)
    (trivializationAt F V y) (trivializationAt F V i) ⟨mem_baseSet_trivializationAt F V y, hi.1⟩
    (trivializationAt F V y ⟨y, s y⟩).2
  have h₁ : ContMDiffAt I 𝓘(𝕜, F) n (fun x ↦ (trivializationAt F V i ⟨x, s x⟩).2)
      ((extChartAt I i).symm (extChartAt I i y)) := by
    rw [(extChartAt I i).left_inv hy]
    refine (hc.comp y (contMDiffAt_id.prodMk ((Bundle.contMDiffAt_section_iff y).1 hs))
      ).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F V y).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V y)] with x hx
    exact (Trivialization.coordChange_apply_snd _ _ (p := (⟨x, s x⟩ : TotalSpace F V)) hx).symm
  -- The local representative reads this fibre coordinate through the inverse of the chart.
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 (h₁.comp_contMDiffWithinAt _
    (contMDiffWithinAt_extChartAt_symm_range i ((extChartAt I i).map_source hy)))

/-- On a boundaryless manifold, the local representative in the chart and trivialization at `i`
of a section that is `C^n` at a point `y` of the first-jet chart domain at `i` is `C^n` at the
image of `y`, when `M` and `V` are. The transition functions of `V` need not be linear. -/
theorem contDiffAt_localRep [I.Boundaryless] {n : ℕ∞ω} [IsManifold I n M]
    [ContMDiffFiberBundle n F V I 𝓘(𝕜, F)] {s : ∀ x, V x} {i y : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (hi : y ∈ baseSet (H := H) F V i) :
    ContDiffAt 𝕜 n (localRep I F s i) (extChartAt I i y) := by
  have h := contDiffWithinAt_localRep I F hs hi
  rwa [I.range_eq_univ, contDiffWithinAt_univ] at h

/-- On a boundaryless manifold, the local representative in the chart and trivialization at `y` of
a section that is `C^n` at `y` is `C^n` at the image of `y`. Unlike
`TauCeti.FirstJetBundle.contDiffAt_localRep`, this needs no smoothness of `M` or `V`: the chart of
the total space at the value of the section is built from the chart and trivialization at `y`. -/
theorem contDiffAt_localRep_self [I.Boundaryless] {n : ℕ∞ω} {s : ∀ x, V x} {y : M}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) y) :
    ContDiffAt 𝕜 n (localRep I F s y) (extChartAt I y y) := by
  have h := (contMDiffAt_iff.1 ((Bundle.contMDiffAt_section_iff y).1 hs)).2
  rw [I.range_eq_univ, contDiffWithinAt_univ, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp] at h
  exact h.congr_of_eventuallyEq (.of_forall fun z ↦ localRep_apply I F s y z)

end

section

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommMonoid (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- **Transformation law for local representatives**, in the whole model space. Near the image of
a point `y` of the first-jet chart domains at `i` and `j`, the local representative at `j` is the
coordinate change of `V` from `i` to `j` applied to the local representative at `i` after the
change of charts. -/
theorem localRep_eventuallyEq_fiberCoordChange_nhds (s : ∀ x, V x) {i j y : M}
    (hi : y ∈ baseSet (H := H) F V i) (hj : y ∈ baseSet (H := H) F V j) :
    localRep I F s j =ᶠ[𝓝 (extChartAt I j y)] fun z ↦ fiberCoordChange I F V i j z
      (localRep I F s i ((extChartAt I i ∘ (extChartAt I j).symm) z)) := by
  -- On the overlap of the base sets, the linear coordinate change is the coordinate change.
  filter_upwards [localRep_eventuallyEq_coordChange_nhds I F s hi hj,
    eventually_extChartAt_symm_mem_baseSet_nhds I hi hj.2,
    eventually_extChartAt_symm_mem_baseSet_nhds I hj hj.2] with z hz hzi hzj
  rw [hz, fiberCoordChange_apply, ContinuousLinearEquiv.coe_coe]
  exact (Trivialization.coordChangeL_apply' _ _ ⟨hzi.1, hzj.1⟩ _).symm

/-- **Transformation law for local representatives.** Near the image of a point `y` of the
first-jet chart domains at `i` and `j`, the local representative at `j` is the coordinate change
of `V` from `i` to `j` applied to the local representative at `i` after the change of charts. -/
theorem localRep_eventuallyEq_fiberCoordChange (s : ∀ x, V x) {i j y : M}
    (hi : y ∈ baseSet (H := H) F V i) (hj : y ∈ baseSet (H := H) F V j) :
    localRep I F s j =ᶠ[𝓝[range I] (extChartAt I j y)] fun z ↦ fiberCoordChange I F V i j z
      (localRep I F s i ((extChartAt I i ∘ (extChartAt I j).symm) z)) :=
  (localRep_eventuallyEq_fiberCoordChange_nhds I F s hi hj).filter_mono nhdsWithin_le_nhds

/-- Near the image of a point of the first-jet chart domain at `i`, the local representative at
`i` of the zero section is zero. -/
theorem localRep_zero_eventuallyEq {i y : M} (hi : y ∈ baseSet (H := H) F V i) :
    localRep I F (0 : ∀ x, V x) i =ᶠ[𝓝 (extChartAt I i y)] 0 := by
  filter_upwards [eventually_extChartAt_symm_mem_baseSet_nhds I hi hi.2] with z hz
  exact ((trivializationAt F V i).linear 𝕜 hz.1).map_zero

/-- Near the image of a point of the first-jet chart domain at `i`, the local representative at
`i` of a sum of sections is the sum of the local representatives. -/
theorem localRep_add_eventuallyEq (s t : ∀ x, V x) {i y : M} (hi : y ∈ baseSet (H := H) F V i) :
    localRep I F (s + t) i =ᶠ[𝓝 (extChartAt I i y)] localRep I F s i + localRep I F t i := by
  filter_upwards [eventually_extChartAt_symm_mem_baseSet_nhds I hi hi.2] with z hz
  exact ((trivializationAt F V i).linear 𝕜 hz.1).map_add _ _

/-- Near the image of a point of the first-jet chart domain at `i`, the local representative at
`i` of the product of a section with a scalar function `f` is the product of the local
representative with `f` read in the chart at `i`. -/
theorem localRep_smul_eventuallyEq (f : M → 𝕜) (s : ∀ x, V x) {i y : M}
    (hi : y ∈ baseSet (H := H) F V i) :
    localRep I F (fun x ↦ f x • s x) i =ᶠ[𝓝 (extChartAt I i y)]
      fun z ↦ f ((extChartAt I i).symm z) • localRep I F s i z := by
  filter_upwards [eventually_extChartAt_symm_mem_baseSet_nhds I hi hi.2] with z hz
  exact ((trivializationAt F V i).linear 𝕜 hz.1).map_smul _ _

/-- Near the image of a point of the first-jet chart domain at `i`, the local representative at
`i` of a constant multiple of a section is the same multiple of the local representative. -/
theorem localRep_const_smul_eventuallyEq (c : 𝕜) (s : ∀ x, V x) {i y : M}
    (hi : y ∈ baseSet (H := H) F V i) :
    localRep I F (c • s) i =ᶠ[𝓝 (extChartAt I i y)] c • localRep I F s i :=
  localRep_smul_eventuallyEq I F (fun _ ↦ c) s hi

section

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- The local representative in the chart and trivialization at `i` of a section that is
differentiable at a point `y` of the first-jet chart domain at `i` is differentiable within
`range I` at the image of `y`. -/
theorem differentiableWithinAt_localRep {s : ∀ x, V x} {i y : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (hi : y ∈ baseSet (H := H) F V i) :
    DifferentiableWithinAt 𝕜 (localRep I F s i) (range I) (extChartAt I i y) := by
  have hy := mem_extChartAt_source_of_mem_baseSet I hi
  have h₁ : MDifferentiableAt I 𝓘(𝕜, F) (fun x ↦ (trivializationAt F V i ⟨x, s x⟩).2)
      ((extChartAt I i).symm (extChartAt I i y)) := by
    rw [(extChartAt I i).left_inv hy]
    exact ((trivializationAt F V i).mdifferentiableAt_section_iff I s hi.1).1 hs
  exact mdifferentiableWithinAt_iff_differentiableWithinAt.1 (h₁.comp_mdifferentiableWithinAt _
    (mdifferentiableWithinAt_extChartAt_symm ((extChartAt I i).map_source hy)))

/-- The first jet `j¹s(x)` of a section `s` of `V` at `x`: the value at `x` and the chart
derivative at `x` of the local representative of `s` in the chart and trivialization at `x`. -/
def jet (s : ∀ x, V x) (x : M) : FirstJetBundle I F V x :=
  ((trivializationAt F V x ⟨x, s x⟩).2,
    fderivWithin 𝕜 (localRep I F s x) (range I) (extChartAt I x x))

/-- The value coordinate of `j¹s(x)` is the value of `s` in the trivialization at `x`. -/
@[simp]
theorem jet_fst (s : ∀ x, V x) (x : M) :
    (jet I F s x).1 = (trivializationAt F V x ⟨x, s x⟩).2 := (rfl)

/-- The derivative coordinate of `j¹s(x)` is the chart derivative of the local representative
at `x`. -/
@[simp]
theorem jet_snd (s : ∀ x, V x) (x : M) :
    (jet I F s x).2 = fderivWithin 𝕜 (localRep I F s x) (range I) (extChartAt I x x) := (rfl)

variable {I F} in
/-- First jets are additive on differentiable sections. -/
theorem jet_add {s t : ∀ x, V x} {x : M}
    (hs : MDiffAt (T% s) x) (ht : MDiffAt (T% t) x) :
    jet I F (s + t) x = jet I F s x + jet I F t x := by
  have hx := mem_baseSet_self (H := H) F V x
  have hmem := extChartAt_target_subset_range x (mem_extChartAt_target (I := I) x)
  apply Prod.ext
  · simp only [fst_add, jet_fst, Pi.add_apply]
    exact (trivializationAt F V x).linear 𝕜 hx.1 |>.map_add (s x) (t x)
  · rw [snd_add, jet_snd, jet_snd, jet_snd,
      (localRep_add_eventuallyEq I F s t hx).fderivWithin_eq_of_nhds]
    exact fderivWithin_add (I.uniqueDiffOn _ hmem)
      (differentiableWithinAt_localRep I F hs hx) (differentiableWithinAt_localRep I F ht hx)

variable {I F} in
/-- First jets commute with constant scalar multiplication, even for nondifferentiable sections. -/
theorem jet_const_smul (c : 𝕜) (s : ∀ x, V x) (x : M) :
    jet I F (c • s) x = c • jet I F s x := by
  have hx := mem_baseSet_self (H := H) F V x
  apply Prod.ext
  · simp only [smul_fst, jet_fst, Pi.smul_apply]
    exact (trivializationAt F V x).linear 𝕜 hx.1 |>.map_smul c (s x)
  · have hmem := extChartAt_target_subset_range x (mem_extChartAt_target (I := I) x)
    rw [smul_snd, jet_snd, jet_snd,
      (localRep_const_smul_eventuallyEq I F c s hx).fderivWithin_eq_of_nhds]
    exact fderivWithin_const_smul_field c (I.uniqueDiffOn _ hmem)

variable {I F} in
/-- The first jet of the zero section is zero. -/
@[simp]
theorem jet_zero (x : M) : jet I F (0 : ∀ x, V x) x = 0 := by
  rw [← zero_smul 𝕜 (0 : ∀ x, V x), jet_const_smul, zero_smul]

/-- **The first jet in an arbitrary chart.** In the chart and trivialization at `i`, the first jet
of a section differentiable at `y` consists of the value and the chart derivative of the local
representative of the section. -/
theorem coordChange_jet {s : ∀ x, V x} {y : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (s x)) y) {i : M}
    (hi : y ∈ baseSet (H := H) F V i) :
    coordChange I F V y i y (jet I F s y) =
      ((trivializationAt F V i ⟨y, s y⟩).2,
        fderivWithin 𝕜 (localRep I F s i) (range I) (extChartAt I i y)) := by
  have hy := mem_baseSet_self (H := H) F V y
  have hyi := mem_extChartAt_source_of_mem_baseSet I hi
  have hyy := mem_extChartAt_source_of_mem_baseSet I hy
  have hval : ((trivializationAt F V y).coordChangeL 𝕜 (trivializationAt F V i) y : F →L[𝕜] F)
      (trivializationAt F V y ⟨y, s y⟩).2 = (trivializationAt F V i ⟨y, s y⟩).2 :=
    Trivialization.coordChangeL_apply_snd 𝕜 _ _ (p := ⟨y, s y⟩) hy.1 hi.1
  -- The local representative at `y` is differentiable, and so is the one at `i`.
  have hrep : HasFDerivWithinAt (localRep I F s y)
      (fderivWithin 𝕜 (localRep I F s y) (range I) (extChartAt I y y)) (range I)
      ((extChartAt I y ∘ (extChartAt I i).symm) (extChartAt I i y)) := by
    rw [Function.comp_apply, (extChartAt I i).left_inv hyi]
    exact (differentiableWithinAt_localRep I F hs hy).hasFDerivWithinAt
  have hcomp := (hasFDerivWithinAt_fiberCoordChange hy.1 hi).clm_apply (hrep.comp _
    (hasFDerivWithinAt_tangentCoordChange ⟨hyi, hyy⟩)
    (mapsTo_extChartAt_comp_extChartAt_symm I y i _))
  -- Differentiating the transformation law for local representatives by the product and chain
  -- rules gives the jet transformation.
  have hD := (hcomp.congr_of_eventuallyEq
    (localRep_eventuallyEq_fiberCoordChange I F s hy hi) ?_).fderivWithin
    (I.uniqueDiffOn _ (extChartAt_target_subset_range i ((extChartAt I i).map_source hyi)))
  · refine (coordChange_apply I F V y i y _).trans ?_
    rw [hD]
    simp only [Function.comp_apply, (extChartAt I i).left_inv hyi, localRep_extChartAt I F s hy.2,
      fiberCoordChange_extChartAt hi.2]
    refine Prod.ext ?_ ?_
    · simpa using hval
    · rw [jet_fst, jet_snd, add_comm]
  · simp only [Function.comp_apply, (extChartAt I i).left_inv hyi, localRep_extChartAt I F s hy.2,
      fiberCoordChange_extChartAt hi.2, hval, localRep_extChartAt I F s hi.2]

/-- The preferred trivialization of `J¹V` at `i` reads a first jet in the chart and
trivialization of `V` at `i`. -/
theorem trivializationAt_apply_snd (i : M)
    (p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) i p).2 =
      coordChange I F V p.proj i p.proj p.snd := (rfl)

/-- The base set of the preferred trivialization of `J¹V` at `i` is the first-jet chart domain at
`i`. -/
@[simp]
theorem baseSet_trivializationAt (i : M) :
    (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) i).baseSet =
      baseSet (H := H) F V i :=
  (rfl)

/-- The preferred trivialization of `J¹V` at the base point of a first jet `p` reads `p` as it is:
the first-jet coordinate change from a chart to itself is the identity. -/
theorem trivializationAt_self_apply_snd
    (p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) p.proj p).2 = p.snd :=
  (trivializationAt_apply_snd I F p.proj p).trans
    (coordChange_self_apply (mem_baseSet_self F V p.proj) p.snd)

variable {I F} in
/-- Read in the preferred trivialization of `J¹V` at `x`, a first jet over `x` itself is its own
coordinate pair: the first-jet coordinate change from the chart at `x` to itself is the
identity. -/
@[simp]
theorem continuousLinearMapAt_trivializationAt_self (x : M) (J : FirstJetBundle I F V x) :
    (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x).continuousLinearMapAt 𝕜 x J =
      J := by
  rw [VectorBundleCore.trivializationAt_continuousLinearMapAt (firstJetBundleCore I F V)
      (by simpa using mem_baseSet_self (H := H) F V x),
    firstJetBundleCore_indexAt, firstJetBundleCore_coordChange]
  exact coordChange_self_apply (mem_baseSet_self (H := H) F V x) J

variable {I F} in
/-- The chart of the total space of `J¹V` at `j₀` reads a first jet `z` through its base point in
the chart of `M` at the base point `b₀` of `j₀` and its coordinates in the trivialization of
`J¹V` at `b₀`. Unlike `Bundle.extChartAt_apply_of_mem_baseSet`, no base-set hypothesis is needed. -/
theorem extChartAt_totalSpace_apply (j₀ z : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    extChartAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j₀ z =
      (extChartAt I j₀.proj z.proj,
        (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) j₀.proj z).2) := by
  rw [FiberBundle.extChartAt]
  -- The trivializations of `J¹V` keep the base point by definition, also outside their base sets,
  -- and the fibre factor `PartialEquiv.refl` of the base chart is the identity.
  rfl

/-- In the preferred trivialization of `J¹V` at `i`, the first jet of a section differentiable
at `y` consists of the value and the chart derivative of its local representative at `i`. -/
theorem trivializationAt_jet {s : ∀ x, V x} {y : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (s x)) y) {i : M}
    (hi : y ∈ baseSet (H := H) F V i) :
    (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) i ⟨y, jet I F s y⟩).2 =
      ((trivializationAt F V i ⟨y, s y⟩).2,
        fderivWithin 𝕜 (localRep I F s i) (range I) (extChartAt I i y)) := by
  rw [trivializationAt_apply_snd]
  exact coordChange_jet I F hs hi

/-- **The derivative coordinate of a first jet is a manifold derivative.** The derivative
coordinate of `j¹s(x)` is the manifold derivative at `x` of `s` read in the preferred
trivialization at `x`, with the tangent space at `x` identified with the model space as in the
fibre `F × (E →L[𝕜] F)` of `J¹V`. Both sides vanish when `s` is not differentiable at `x`. -/
theorem jet_snd_eq_mfderiv (s : ∀ x, V x) (x : M) :
    (jet I F s x).2 = mfderiv I 𝓘(𝕜, F) (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x := by
  -- Read through the inverse chart at `x`, the trivialized section is the local representative.
  have hw : (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) ∘ (extChartAt I x).symm =
      localRep I F s x :=
    funext fun z ↦ by simp [localRep_apply]
  rw [jet_snd]
  by_cases hg : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x
  · rw [hg.mfderiv_abuse]
    refine congrArg (fderivWithin 𝕜 · (range I) (extChartAt I x x)) (funext fun z ↦ ?_)
    simp [writtenInExtChartAt, localRep_apply]
  · rw [mfderiv_zero_of_not_mdifferentiableAt hg,
      fderivWithin_zero_of_not_differentiableWithinAt]
    -- Both zeros are the same map, typed by `E →L[𝕜] F` and by its synonym
    -- `TangentSpace I x →L[𝕜] TangentSpace 𝓘(𝕜, F) _`.
    · rfl
    rwa [mdifferentiableAt_iff_source_of_mem_source (mem_chart_source H x),
      mdifferentiableWithinAt_iff_differentiableWithinAt, hw] at hg

/-- The derivative coordinate of `j¹s(x)` is the vector-valued manifold derivative `mvfderiv` at
`x` of `s` read in the preferred trivialization at `x`. Both sides vanish when `s` is not
differentiable at `x`. -/
theorem jet_snd_eq_mvfderiv (s : ∀ x, V x) (x : M) :
    (jet I F s x).2 = mvfderiv I (fun y ↦ (trivializationAt F V x ⟨y, s y⟩).2) x := by
  ext v
  rw [jet_snd_eq_mfderiv]
  exact (mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply _ x v).trans
    (NormedSpace.fromTangentSpace_symm_apply _ _)

variable {I F} in
/-- **The derivative of a section in the chart of the total space.** For a section `s`
differentiable at `x`, the derivative of `y ↦ s y`, read in the chart of the total space at
`s x`, sends `u` to `(u, A u)`, where `A` is the derivative coordinate of the first jet of `s` at
`x`. -/
theorem mfderiv_section_apply {s : Π x : M, V x} {x : M} (hs : MDiffAt (T% s) x)
    (u : TangentSpace I x) :
    mfderiv I (I.prod 𝓘(𝕜, F)) (T% s) x u = ((u, (jet I F s x).2 u) : E × F) := by
  rw [TauCeti.Manifold.mfderiv_totalSpaceMk hs, jet_snd_eq_mvfderiv]
  -- `prod_apply` gives `(id u, _)`; `id u` is `u` by definition (`ContinuousLinearMap.id_apply`).
  exact ContinuousLinearMap.prod_apply _ _ u

/-- The value of a first jet, the fibre of the projection `J¹V → V`. -/
def value (x : M) : FirstJetBundle I F V x →L[𝕜] V x :=
  (trivializationAt F V x).symmL 𝕜 x ∘L ContinuousLinearMap.fst 𝕜 F (E →L[𝕜] F)

/-- The value of a first jet is its value coordinate read back through the trivialization. -/
theorem value_apply (x : M) (j : FirstJetBundle I F V x) :
    value I F x j = (trivializationAt F V x).symm x j.1 := by
  have h : value I F x j = (trivializationAt F V x).symmL 𝕜 x j.1 := (rfl)
  rw [h, Trivialization.symmL_apply _ (mem_baseSet_trivializationAt F V x)]

/-- The value of the first jet of a section is the value of the section. -/
@[simp]
theorem value_jet (s : ∀ x, V x) (x : M) : value I F x (jet I F s x) = s x := by
  rw [value_apply, jet_fst,
    Trivialization.symm_apply_apply_mk _ (mem_baseSet_trivializationAt F V x)]

/-- Every vector is the value of a first jet. -/
theorem value_surjective (x : M) : Function.Surjective (value I F (V := V) x) := fun v ↦
  ⟨((trivializationAt F V x ⟨x, v⟩).2, 0), (value_apply I F x _).trans
    (Trivialization.symm_apply_apply_mk _ (mem_baseSet_trivializationAt F V x) v)⟩

/-- A section which near `y` reads, in the chart `φ` and the trivialization of `V` at `i`, as the
affine map `z ↦ w + A (φ z - φ y)` is differentiable at `y`. -/
theorem mdifferentiableAt_of_eventually_trivializationAt_eq_affine {s : ∀ x, V x}
    {i y : M} (hy : y ∈ baseSet (H := H) F V i) {w : F} {A : E →L[𝕜] F}
    (hs : ∀ᶠ z in 𝓝 y, (trivializationAt F V i ⟨z, s z⟩).2 =
      w + A (extChartAt I i z - extChartAt I i y)) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (s x)) y := by
  have hy' := (mem_baseSet_iff F V).1 hy
  rw [(trivializationAt F V i).mdifferentiableAt_section_iff I _ hy'.1]
  exact ((A.hasFDerivAt_const_add_comp_sub w _ _).differentiableAt.mdifferentiableAt.comp y
    (mdifferentiableAt_extChartAt_of_mem_baseSet I hy)).congr_of_eventuallyEq hs

/-- **First jets of sections which are affine in a chart.** Let `y` lie in the first-jet chart
domain at `i`, and let `s` be a section which near `y` reads, in the chart `φ` and the
trivialization of `V` at `i`, as the affine map `z ↦ w + A (φ z - φ y)`. Then the first jet of `s`
at `y` has coordinates `(w, A)` in the first-jet chart at `i`. -/
theorem trivializationAt_jet_of_eventually_trivializationAt_eq_affine {s : ∀ x, V x}
    {i y : M} (hy : y ∈ baseSet (H := H) F V i) {w : F} {A : E →L[𝕜] F}
    (hs : ∀ᶠ z in 𝓝 y, (trivializationAt F V i ⟨z, s z⟩).2 =
      w + A (extChartAt I i z - extChartAt I i y)) :
    (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) i ⟨y, jet I F s y⟩).2 = (w, A) := by
  have hy' := (mem_baseSet_iff F V).1 hy
  have hyφ := mem_extChartAt_source_of_mem_baseSet I hy
  -- The affine map `a z = w + A (z - φ y)` on the model space has derivative `A`.
  have hd := A.hasFDerivAt_const_add_comp_sub w (extChartAt I i y) (extChartAt I i y)
  rw [trivializationAt_jet I F
    (mdifferentiableAt_of_eventually_trivializationAt_eq_affine I F hy hs) hy, hs.self_of_nhds,
    sub_self, map_zero, add_zero]
  -- Near `φ y` within `range I`, the local representative is the affine map.
  refine Prod.ext rfl ((hd.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_).fderivWithin
    (I.uniqueDiffOn _ (extChartAt_target_subset_range i ((extChartAt I i).map_source hyφ))))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds' hyφ hs),
      extChartAt_target_mem_nhdsWithin' hyφ] with z hz hzt
    rw [localRep_apply, Set.mem_preimage.1 hz, (extChartAt I i).right_inv hzt]
  · rw [localRep_extChartAt I F _ hy'.2, hs.self_of_nhds, sub_self, map_zero, add_zero]

/-- The section of `V` which, over the base set of the trivialization of `V` at `x₀`, reads in the
chart `φ` and that trivialization as the affine map `z ↦ w + A (φ z - φ y)`
(`TauCeti.FirstJetBundle.eventually_trivializationAt_affineSection`). For `y` in the first-jet
chart domain at `x₀`, its first jet at `y` has coordinates `(w, A)` in the first-jet chart at `x₀`
(`TauCeti.FirstJetBundle.trivializationAt_jet_of_eventually_trivializationAt_eq_affine`,
`TauCeti.FirstJetBundle.jet_affineSection`). -/
def affineSection (x₀ y : M) (w : F) (A : E →L[𝕜] F) (z : M) : V z :=
  (trivializationAt F V x₀).symm z (w + A (extChartAt I x₀ z - extChartAt I x₀ y))

omit [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 F V I] in
/-- The affine section is the affine map composed with the chart, read back through the
trivialization at `x₀`. -/
theorem affineSection_apply (x₀ y : M) (w : F) (A : E →L[𝕜] F) (z : M) :
    affineSection I F x₀ y w A z =
      (trivializationAt F V x₀).symm z (w + A (extChartAt I x₀ z - extChartAt I x₀ y)) :=
  (rfl)

omit [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 F V I] in
/-- Near a point `u` of the first-jet chart domain at `x₀`, the affine section reads, in the
trivialization at `x₀`, as the affine map composed with the chart. -/
theorem eventually_trivializationAt_affineSection {x₀ u : M}
    (hu : u ∈ baseSet (H := H) F V x₀) (y : M) (w : F) (A : E →L[𝕜] F) :
    ∀ᶠ z in 𝓝 u, (trivializationAt F V x₀ ⟨z, affineSection I F (V := V) x₀ y w A z⟩).2 =
      w + A (extChartAt I x₀ z - extChartAt I x₀ y) :=
  eventually_of_mem ((trivializationAt F V x₀).open_baseSet.mem_nhds ((mem_baseSet_iff F V).1 hu).1)
    fun _ hz ↦ congrArg Prod.snd ((trivializationAt F V x₀).apply_mk_symm hz _)

omit [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] in
/-- If `M` and `V` are `C^n`, the affine section is `C^n` at every point of the first-jet chart
domain at `x₀`. -/
theorem contMDiffAt_affineSection {n : ℕ∞ω} [IsManifold I n M] [ContMDiffVectorBundle n F V I]
    {x₀ u : M} (hu : u ∈ baseSet (H := H) F V x₀) (y : M) (w : F) (A : E →L[𝕜] F) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n
      (fun z ↦ TotalSpace.mk' F z (affineSection I F (V := V) x₀ y w A z)) u := by
  have hu' := (mem_baseSet_iff F V).1 hu
  rw [(trivializationAt F V x₀).contMDiffAt_section_iff hu'.1]
  have hacd : ContDiff 𝕜 n fun z ↦ w + A (z - extChartAt I x₀ y) :=
    contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  exact (hacd.contMDiff.contMDiffAt.comp u (contMDiffAt_extChartAt' hu'.2)).congr_of_eventuallyEq
    (eventually_trivializationAt_affineSection I F hu y w A)

/-- Every first jet over a point `y` of the first-jet chart domain at `x₀` is the first jet of the
affine section with its coordinates in the first-jet chart at `x₀`. -/
theorem jet_affineSection {x₀ y : M} (hy : y ∈ baseSet (H := H) F V x₀)
    (j : FirstJetBundle I F V y) :
    jet I F (affineSection I F x₀ y
      (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀ ⟨y, j⟩).2.1
      (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀ ⟨y, j⟩).2.2) y = j := by
  have hyJ : y ∈ (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀).baseSet := by
    rwa [baseSet_trivializationAt]
  rw [← Trivialization.symm_apply_apply_mk _ hyJ (jet I F _ y),
    trivializationAt_jet_of_eventually_trivializationAt_eq_affine I F hy
      (eventually_trivializationAt_affineSection I F hy y _ _),
    Trivialization.symm_apply_apply_mk _ hyJ]

/-- **Every first jet is the first jet of a section that is `C^n` at the base point.** -/
theorem exists_contMDiffAt_jet_eq {n : ℕ∞ω} (x : M) (j : FirstJetBundle I F V x) :
    ∃ s : ∀ y, V y, ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (s y)) x ∧
      jet I F s x = j := by
  have hx := mem_baseSet_self (H := H) F V x
  set p := (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x ⟨x, j⟩).2
  refine ⟨affineSection I F x x p.1 p.2, ?_, jet_affineSection I F hx j⟩
  -- In the trivialization at `x`, the affine section reads as the affine map composed with `φ`.
  rw [contMDiffAt_section_iff]
  have hacd : ContDiff 𝕜 n fun z ↦ p.1 + p.2 (z - extChartAt I x x) :=
    contDiff_const.add (p.2.contDiff.comp (contDiff_id.sub contDiff_const))
  exact (hacd.contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq
    (eventually_trivializationAt_affineSection I F hx x _ _)

end

/-- **The first jet of a `C^(n+1)` section is a `C^n` section of `J¹V`.** -/
theorem contMDiffOn_jet {n : ℕ∞ω} [IsManifold I (n + 1) M] [ContMDiffVectorBundle (n + 1) F V I]
    {s : ∀ x, V x} {U : Set M} (hU : IsOpen U)
    (hs : ContMDiffOn I (I.prod 𝓘(𝕜, F)) (n + 1) (fun x ↦ TotalSpace.mk' F x (s x)) U) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    ContMDiffOn I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) n
      (fun x ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) x (jet I F s x)) U := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
  intro x₀ hx₀
  have hsx₀ := hs.contMDiffAt (hU.mem_nhds hx₀)
  have hx₀' : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_section_iff x₀).2 ?_)
  -- The value coordinate.
  have hval := (contMDiffAt_section_iff x₀).1 hsx₀
  -- The derivative coordinate: the chart derivative of the local representative.
  have hrep := contDiffWithinAt_localRep I F hsx₀ (mem_baseSet_self (H := H) F V x₀)
  have hderiv : ContMDiffAt I 𝓘(𝕜, E →L[𝕜] F) n
      (fun x ↦ fderivWithin 𝕜 (localRep I F s x₀) (range I) (extChartAt I x₀ x)) x₀ := by
    have h₂ := contMDiffWithinAt_iff_contDiffWithinAt.2 (hrep.fderivWithin_right I.uniqueDiffOn
      le_rfl (extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx₀')))
    rw [← contMDiffWithinAt_univ]
    exact h₂.comp x₀ contMDiffAt_extChartAt.contMDiffWithinAt fun x _ ↦ by
      rw [extChartAt_coe]; exact mem_range_self _
  refine ((hval.of_le le_self_add).prodMk_space hderiv).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx₀, (isOpen_baseSet (H := H) F V x₀).mem_nhds
    (mem_baseSet_self (H := H) F V x₀)] with x hxU hxb
  exact trivializationAt_jet I F ((hs x hxU).contMDiffAt (hU.mem_nhds hxU)
    |>.mdifferentiableAt (by simp)) hxb

/-- The first jet of a `C^(n+1)` section is a `C^n` section of `J¹V`. -/
theorem contMDiff_jet {n : ℕ∞ω} [IsManifold I (n + 1) M] [ContMDiffVectorBundle (n + 1) F V I]
    {s : ∀ x, V x} (hs : ContMDiff I (I.prod 𝓘(𝕜, F)) (n + 1) fun x ↦ TotalSpace.mk' F x (s x)) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    ContMDiff I (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) n
      fun x ↦ TotalSpace.mk' (F × (E →L[𝕜] F)) x (jet I F s x) := by
  rw [← contMDiffOn_univ] at hs ⊢
  exact contMDiffOn_jet I F isOpen_univ hs

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- A first jet has value zero exactly when its value coordinate vanishes. -/
theorem value_eq_zero_iff (x : M) (j : FirstJetBundle I F V x) : value I F x j = 0 ↔ j.1 = 0 := by
  have hx := mem_baseSet_trivializationAt F V x
  have h : value I F x j = (trivializationAt F V x).symmL 𝕜 x j.1 := (rfl)
  rw [h]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  rw [← (trivializationAt F V x).continuousLinearMapAt_symmL (R := 𝕜) hx j.1, h0, map_zero]

/-- A section has zero first jet exactly when its value and the derivative of its local
representative in the preferred chart vanish. No differentiability hypothesis is needed: the
first jet records the totalized chart derivative. -/
theorem jet_eq_zero_iff_localRep {s : ∀ x, V x} {x : M} :
    jet I F s x = 0 ↔ s x = 0 ∧
      fderivWithin 𝕜 (localRep I F s x) (range I) (extChartAt I x x) = 0 := by
  rw [← value_jet I F s x, value_eq_zero_iff, ← jet_snd]
  exact Prod.ext_iff

/-- A first jet with value coordinate zero has value zero. -/
@[simp]
theorem value_mk_zero (x : M) (A : E →L[𝕜] F) :
    value I F x (((0 : F), A) : FirstJetBundle I F V x) = (0 : V x) :=
  (value_eq_zero_iff I F x _).2 rfl

end

section Kernel

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

/-- The inclusion of the continuous linear maps `Hom(TₓM, Vₓ)` into the first jets at `x`: a
homomorphism `L` gives the jet with value `0` whose chart derivative is `L` read in the
trivialization at `x`. -/
def ofDeriv (x : M) : (TangentSpace I x →L[𝕜] V x) →L[𝕜] FirstJetBundle I F V x :=
  ContinuousLinearMap.inr 𝕜 F (E →L[𝕜] F) ∘L
    ContinuousLinearMap.postcomp (TangentSpace I x)
      ((trivializationAt F V x).continuousLinearMapAt 𝕜 x)

/-- The jet of `L` has value coordinate `0` and derivative coordinate `L` read in the
trivialization at `x`. -/
theorem ofDeriv_apply (x : M) (L : TangentSpace I x →L[𝕜] V x) :
    ofDeriv I F x L =
      (((0 : F), ((trivializationAt F V x).continuousLinearMapAt 𝕜 x).comp L) :
        FirstJetBundle I F V x) :=
  (rfl)

/-- The value coordinate of the jet of a homomorphism is zero. -/
@[simp]
theorem ofDeriv_fst (x : M) (L : TangentSpace I x →L[𝕜] V x) : (ofDeriv I F x L).1 = 0 :=
  (rfl)

/-- The derivative coordinate of the jet of `L` is `L` read in the trivialization at `x`. -/
@[simp]
theorem ofDeriv_snd (x : M) (L : TangentSpace I x →L[𝕜] V x) :
    (ofDeriv I F x L).2 = ((trivializationAt F V x).continuousLinearMapAt 𝕜 x).comp L :=
  (rfl)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
variable {I F} in
/-- The first-jet Leibniz rule; the derivative term lies in the kernel of the value projection. -/
theorem jet_smul {f : M → 𝕜} {s : ∀ x, V x} {x : M}
    (hf : MDiffAt f x) (hs : MDiffAt (T% s) x) :
    letI := VectorBundle.isTopologicalAddGroup 𝕜 F V
    letI := VectorBundle.continuousSMul 𝕜 F V
    jet I F (f • s) x = f x • jet I F s x +
      ofDeriv I F x ((mvfderiv I f x).smulRight (s x)) := by
  have hx := mem_baseSet_self (H := H) F V x
  have hrep : writtenInExtChartAt I 𝓘(𝕜) x f = f ∘ (extChartAt I x).symm :=
    writtenInExtChartAt_modelWithCornersSelf f x
  have hf' : DifferentiableWithinAt 𝕜 (f ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x x) := by
    rw [← hrep]
    exact hf.differentiableWithinAt_writtenInExtChartAt
  have hdf : fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) =
      mvfderiv I f x := by
    rw [hf.mvfderiv, hrep]
  have hmem := extChartAt_target_subset_range x (mem_extChartAt_target (I := I) x)
  apply Prod.ext
  · rw [fst_add, smul_fst, jet_fst, jet_fst, ofDeriv_fst, add_zero]
    exact (trivializationAt F V x).linear 𝕜 hx.1 |>.map_smul (f x) (s x)
  · have hrep_smul : localRep I F (f • s) x =ᶠ[𝓝 (extChartAt I x x)]
        (f ∘ (extChartAt I x).symm) • localRep I F s x :=
      localRep_smul_eventuallyEq I F f s hx
    rw [snd_add, smul_snd, jet_snd, jet_snd, ofDeriv_snd, hrep_smul.fderivWithin_eq_of_nhds,
      fderivWithin_smul (I.uniqueDiffOn _ hmem) hf'
        (differentiableWithinAt_localRep I F hs hx), hdf,
      Function.comp_apply, (extChartAt I x).left_inv (mem_extChartAt_source x),
      localRep_extChartAt I F s hx.2]
    congr 1
    ext v
    -- The domain is the tangent-space type synonym; evaluating both linear maps
    -- exposes the scalar multiplication in the fibre.
    change mvfderiv I f x v • (trivializationAt F V x ⟨x, s x⟩).2 =
      (trivializationAt F V x).continuousLinearMapAt 𝕜 x (mvfderiv I f x v • s x)
    rw [map_smul, Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hx.1]

/-- The inclusion of `Hom(TₓM, Vₓ)` into the first jets is injective. -/
theorem ofDeriv_injective (x : M) : Function.Injective (ofDeriv I F (V := V) x) := by
  intro L L' h
  ext v
  have h2 : (trivializationAt F V x).continuousLinearMapAt 𝕜 x (L v) =
      (trivializationAt F V x).continuousLinearMapAt 𝕜 x (L' v) :=
    congrArg (fun j : FirstJetBundle I F V x ↦ j.2 v) h
  have hx := mem_baseSet_trivializationAt F V x
  rw [← (trivializationAt F V x).symmL_continuousLinearMapAt (R := 𝕜) hx (L v), h2,
    (trivializationAt F V x).symmL_continuousLinearMapAt hx]

/-- The value of the jet of a homomorphism `L` is zero. -/
@[simp]
theorem value_ofDeriv (x : M) (L : TangentSpace I x →L[𝕜] V x) :
    value I F x (ofDeriv I F x L) = 0 :=
  (value_eq_zero_iff I F x _).2 rfl

/-- The composite `Hom(TₓM, Vₓ) → J¹Vₓ → Vₓ` of the first-jet sequence is zero. -/
@[simp]
theorem value_comp_ofDeriv (x : M) : value I F x ∘L ofDeriv I F (V := V) x = 0 :=
  ContinuousLinearMap.ext (value_ofDeriv I F x)

/-- **The first-jet sequence `0 → Hom(TₓM, Vₓ) → J¹Vₓ → Vₓ → 0` is exact in the middle**: the
first jets with value zero are exactly the images of `Hom(TₓM, Vₓ)`. -/
theorem range_ofDeriv (x : M) :
    LinearMap.range (ofDeriv I F (V := V) x).toLinearMap =
      LinearMap.ker (value I F x).toLinearMap := by
  have hx := mem_baseSet_trivializationAt F V x
  ext j
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [value_eq_zero_iff]
  refine ⟨?_, fun hj ↦ ⟨((trivializationAt F V x).symmL 𝕜 x).comp j.2, Prod.ext hj.symm ?_⟩⟩
  · rintro ⟨L, rfl⟩
    rfl
  · ext v
    exact Trivialization.continuousLinearMapAt_symmL _ hx (j.2 v)

/-- The inclusion of `Hom(TM, V)` is intrinsic: in the chart and trivialization at `i`, the jet
of `L` has value zero and its chart derivative is `L` read in that chart and trivialization. -/
theorem coordChange_ofDeriv {y i : M} (hi : y ∈ baseSet (H := H) F V i)
    (L : TangentSpace I y →L[𝕜] V y) :
    coordChange I F V y i y (ofDeriv I F y L) =
      ((0 : F), ((trivializationAt F V i).continuousLinearMapAt 𝕜 y).comp
        (L.comp (tangentCoordChange I i y y : E →L[𝕜] TangentSpace I y))) := by
  have hy := mem_baseSet_trivializationAt F V y
  refine (coordChange_apply I F V y i y _).trans (Prod.ext (map_zero _) ?_)
  ext v
  have hL : (trivializationAt F V y).symm y ((trivializationAt F V y).continuousLinearMapAt 𝕜 y
      (L (tangentCoordChange I i y y v))) = L (tangentCoordChange I i y y v) := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hy,
      Trivialization.symm_apply_apply_mk _ hy]
  simp only [ofDeriv_apply, map_zero, zero_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [Trivialization.coordChangeL_apply _ _ ⟨hy, hi.1⟩,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hi.1]
  exact congrArg (fun w ↦ (trivializationAt F V i ⟨y, w⟩).2) hL

end Kernel

section Trivial

section

variable [TopologicalSpace F]

/-- For the trivial bundle over a model space, the local representative of a section is the
section itself. -/
@[simp]
theorem localRep_trivial (s : ∀ x : E, Bundle.Trivial E F x) (x : E) :
    localRep 𝓘(𝕜, E) F s x = s := by
  funext z
  simp [localRep_apply]

end

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For the trivial bundle over a model space, the value coordinate of a first jet is the value
of the section. -/
theorem jet_trivial_fst (s : ∀ x : E, Bundle.Trivial E F x) (x : E) :
    (jet 𝓘(𝕜, E) F s x).1 = s x := by
  simp

/-- For the trivial bundle over a model space, the derivative coordinate of a first jet is the
Fréchet derivative of the section. -/
theorem jet_trivial_snd (s : ∀ x : E, Bundle.Trivial E F x) (x : E) :
    (jet 𝓘(𝕜, E) F s x).2 = fderiv 𝕜 s x := by
  simp [fderivWithin_univ]

section

variable [IsManifold I 1 M]

/-- For a trivial bundle, the derivative coordinate of the first jet of a section is its
vector-valued manifold derivative. -/
theorem jet_trivial_snd_eq_mvfderiv (σ : M → F) (x : M) :
    (jet I F (σ : ∀ y, Bundle.Trivial M F y) x).2 = mvfderiv I σ x := by
  rw [jet_snd_eq_mvfderiv]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]
  -- What remains is `mvfderiv I (fun y ↦ σ y) x = mvfderiv I σ x`, an eta-expansion.
  rfl

/-- For a trivial bundle, the first jet of a section is its value and its vector-valued manifold
derivative. -/
theorem jet_trivial (σ : M → F) (x : M) :
    jet I F (σ : ∀ y, Bundle.Trivial M F y) x =
      ((σ x, mvfderiv I σ x) : FirstJetBundle I F (Bundle.Trivial M F) x) :=
  Prod.ext (by simp) (jet_trivial_snd_eq_mvfderiv I F σ x)

/-- The first jet of a constant section of a trivial bundle has value coordinate the constant
and derivative coordinate zero. -/
theorem jet_trivial_const (v : F) (x : M) :
    jet I F (fun _ ↦ v : ∀ y, Bundle.Trivial M F y) x =
      ((v, 0) : FirstJetBundle I F (Bundle.Trivial M F) x) :=
  Prod.ext (by simp) ((jet_trivial_snd_eq_mvfderiv I F _ x).trans (mvfderiv_const v))

/-- For a trivial bundle, the value of a first jet is its value coordinate. -/
theorem value_trivial (x : M) (j : FirstJetBundle I F (Bundle.Trivial M F) x) :
    value I F x j = j.1 := by
  rw [value_apply]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_symm_apply]

/-- For a trivial bundle, the jet of a homomorphism `L` has value coordinate zero and derivative
coordinate `L`. -/
theorem ofDeriv_trivial (x : M) (L : TangentSpace I x →L[𝕜] Bundle.Trivial M F x) :
    ofDeriv I F x L = ((0, L) : FirstJetBundle I F (Bundle.Trivial M F) x) := by
  refine Prod.ext (ofDeriv_fst I F x L) (ContinuousLinearMap.ext fun v ↦ ?_)
  -- The trivialization of a trivial bundle reads a vector as itself.
  exact (trivializationAt F (Bundle.Trivial M F) x).continuousLinearMapAt_apply_of_mem (R := 𝕜)
    (mem_univ x) (L v)

end

end Trivial

end FirstJetBundle

end TauCeti
