/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import Mathlib.Geometry.Manifold.Immersion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Manifolds glued from open pieces

Let `M` be a topological space covered by the images of open embeddings `φ j : U j → M` of
charted spaces modelled on a common space `H`. Transporting the charts of each piece along its
embedding gives a charted-space structure on `M`, `TauCeti.chartedSpaceOfIsOpenEmbedding`. This is
how a space glued from manifolds along open subsets, such as `TopCat.GlueData.glued`, receives its
atlas.

The atlas is a `C^n` manifold as soon as the pieces are `C^n` manifolds and are glued along `C^n`
maps. The gluing condition is phrased without inverses: whenever `φ j x = φ k y`, some map
`T : U j → U k` that is `C^n` at `x` satisfies `φ k ∘ T = φ j` near `x` (so `T` sends `x` to `y`,
as `φ k` is injective). For a space glued along transition maps, `T` is the transition itself. Each
embedding `φ j` is then a `C^n` diffeomorphism onto its open image.

Up to its maximal atlas, the glued structure is the only `C^n` manifold structure on `M` for which
every `φ j` is a local diffeomorphism. A chart belongs to the maximal atlas of a `C^n`
manifold structure on `M` for which every `φ j` is a local diffeomorphism exactly when its
composites with the maps `φ j` are local diffeomorphisms, a condition that does not mention the
structure on `M`. Hence any such structure has the same maximal atlas as the glued one: both
define the same `C^n` structure on `M`. Dually, a map out of `M` is a local diffeomorphism exactly
when its composites with the embeddings are, so a bijection onto another manifold with this
property is a diffeomorphism (`IsLocalDiffeomorph.diffeomorphOfBijective`). More generally, without
assuming `IsManifold`, any bijection `e : N ≃ M` intertwining a jointly surjective family
`φ j : U j → M` of `C^n` local diffeomorphisms with `C^n` local diffeomorphisms `e.symm ∘ φ j`
upgrades to a `C^n` diffeomorphism (`TauCeti.diffeomorphOfForallIsLocalDiffeomorphEquiv`), giving in
particular the identity `C^n` diffeomorphism between two charted-space structures on `M` for which
every `φ j` is a local diffeomorphism (`TauCeti.diffeomorphOfForallIsLocalDiffeomorph`).

The gluing condition has the shape of Mathlib's `ContMDiffTransitions`, the hypothesis of
`IsLocalHomeomorph.isManifold_of_rightInverse`.

## Main declarations

* `TauCeti.chartedSpaceOfIsOpenEmbedding`: the charts transported from the pieces.
* `TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding`: pieces glued along `C^n` maps give a `C^n`
  manifold.
* `TauCeti.partialDiffeomorphOfIsOpenEmbedding`: each embedding of a piece is a `C^n`
  diffeomorphism onto its image.
* `TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding`: a map out of `M` is `C^n` exactly when
  its composite with every embedding is.
* `TauCeti.isLocalDiffeomorph_iff_forall_comp`: if every map of a jointly surjective family is a
  local diffeomorphism, a map out of `M` is a local diffeomorphism exactly when its composite with
  every map of the family is.
* `TauCeti.isLocalDiffeomorph_iff_chartedSpaceOfIsOpenEmbedding`: a map out of `M` is a `C^n` local
  diffeomorphism exactly when its composite with every embedding is.
* `TauCeti.maximalAtlas_eq_of_forall_isLocalDiffeomorph`: two `C^n` manifold structures making
  every map of a jointly surjective family a local diffeomorphism have the same maximal atlas.
* `TauCeti.exists_contMDiffAt_transition_of_isLocalDiffeomorph`: maps that are local
  diffeomorphisms for a smooth structure on the target have smooth overlap transitions.
* `TauCeti.mfderiv_overlap_apply`: the overlap derivative identifies tangent vectors with the
  same image under the parametrization derivatives.
* `TauCeti.exists_contMDiffAt_transition_of_isLocalDiffeomorphAt`: a transition that is a local
  diffeomorphism gives a smooth transition in the opposite direction.
* `TauCeti.maximalAtlas_chartedSpaceOfIsOpenEmbedding_eq`: uniqueness of the glued atlas.
* `TauCeti.diffeomorphOfForallIsLocalDiffeomorphEquiv`,
  `TauCeti.diffeomorphOfForallIsLocalDiffeomorph`: comparison `C^n` diffeomorphisms determined by a
  jointly surjective family of local diffeomorphisms.

## Implementation notes

Pieces may be empty. The chart at a point is taken from a piece containing it, which is nonempty,
so that its embedding is an open partial homeomorphism defined on the whole piece. Only the
statements that invert the embedding of a given piece assume that piece is nonempty.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 1 (the smooth manifold chart lemma).
-/

public section

open Set Filter Topology IsManifold
open scoped Manifold ContDiff

namespace TauCeti

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {J : Type*} {U : J → Type*} [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace H (U j)]
  {M : Type*} [TopologicalSpace M] {φ : ∀ j, U j → M}
  (hφ : ∀ j, IsOpenEmbedding (φ j)) (hcover : ∀ x, ∃ j y, φ j y = x)

include hφ in
/-- Open embeddings into a common topological space have smooth overlap transitions if their
composites with a common map into an ambient manifold are smooth immersions. -/
theorem exists_contMDiffAt_transition_of_isImmersion
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] {g : M → N}
    (hg : ∀ j, Manifold.IsImmersion I I' n (g ∘ φ j))
    (j k : J) (x : U j) (y : U k) (hxy : φ j x = φ k y) :
    ∃ T : U j → U k, ContMDiffAt I I n T x ∧ φ k ∘ T =ᶠ[𝓝 x] φ j := by
  have : Nonempty (U k) := ⟨y⟩
  let e := (hφ k).toOpenPartialHomeomorph (φ k)
  let T := e.symm ∘ φ j
  have hx : φ j x ∈ range (φ k) := ⟨y, hxy.symm⟩
  have hT : ContinuousAt T x :=
    (e.continuousOn_symm.continuousAt (by
      simpa only [e, IsOpenEmbedding.toOpenPartialHomeomorph_target] using
        (hφ k).isOpen_range.mem_nhds hx)).comp (hφ j).continuous.continuousAt
  have hEq : φ k ∘ T =ᶠ[𝓝 x] φ j := by
    filter_upwards [(hφ j).continuous.continuousAt.preimage_mem_nhds
      ((hφ k).isOpen_range.mem_nhds hx)] with z hz
    exact (hφ k).toOpenPartialHomeomorph_right_inv _ hz
  refine ⟨T, ?_, hEq⟩
  rw [ContMDiffAt.iff_comp_isImmersionAt ((hg k).isImmersionAt (T x))]
  exact ⟨hT, ((hg j).contMDiff x).congr_of_eventuallyEq (hEq.fun_comp g)⟩

/-- Maps into a common topological space have `C^n` overlap transitions if each of them is a `C^n`
local diffeomorphism for some `C^n` manifold structure on that space. -/
theorem exists_contMDiffAt_transition_of_isLocalDiffeomorph {c : ChartedSpace H M}
    (hφc : ∀ j, letI := c; IsLocalDiffeomorph I I n (φ j))
    (j k : J) (x : U j) (y : U k) (hxy : φ j x = φ k y) :
    ∃ T : U j → U k, ContMDiffAt I I n T x ∧ φ k ∘ T =ᶠ[𝓝 x] φ j := by
  let := c
  have hk := hφc k y
  refine ⟨hk.localInverse ∘ φ j, ?_, ?_⟩
  · have h1 := hk.contMDiffAt_localInverse
    rw [← hxy] at h1
    exact h1.comp x (hφc j x).contMDiffAt
  · have h2 := hk.localInverse_eventuallyEq_right
    rw [← hxy] at h2
    exact (hφc j x).contMDiffAt.continuousAt.eventually h2

/-- **Inverting a transition.** If a map `T` from a piece `Y` to a piece `X` is a `C^n` local
diffeomorphism at `y` and intertwines their maps `g` and `f` into a common space near `y`, then a
local inverse of `T` is a `C^n` transition from `X` to `Y` at `T y`. -/
theorem exists_contMDiffAt_transition_of_isLocalDiffeomorphAt {X Y P : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H Y] {f : X → P} {g : Y → P}
    {T : Y → X} {y : Y} (hT : IsLocalDiffeomorphAt I I n T y) (h : f ∘ T =ᶠ[𝓝 y] g) :
    ∃ S : X → Y, ContMDiffAt I I n S (T y) ∧ g ∘ S =ᶠ[𝓝 (T y)] f := by
  refine ⟨hT.localInverse, hT.contMDiffAt_localInverse, ?_⟩
  have hS : Tendsto hT.localInverse (𝓝 (T y)) (𝓝 y) := by
    have := hT.continuousAt_localInverse
    rwa [ContinuousAt, hT.localInverse_left_inv hT.localInverse_mem_target] at this
  filter_upwards [hS.eventually h, hT.localInverse_eventuallyEq_right] with z hz hz'
  simp only [Function.comp_apply, id_eq] at hz hz' ⊢
  rw [← hz, hz']

/-- The charted-space structure on a space covered by open embeddings of charted spaces: the chart
at a point is the inverse of the embedding of a piece containing it, followed by a chart of that
piece. -/
@[instance_reducible]
noncomputable def chartedSpaceOfIsOpenEmbedding : ChartedSpace H M where
  atlas := range fun x ↦
    haveI : Nonempty (U (hcover x).choose) := ⟨(hcover x).choose_spec.choose⟩
    ((hφ (hcover x).choose).toOpenPartialHomeomorph _).symm.trans
      (chartAt H (hcover x).choose_spec.choose)
  chartAt x :=
    haveI : Nonempty (U (hcover x).choose) := ⟨(hcover x).choose_spec.choose⟩
    ((hφ (hcover x).choose).toOpenPartialHomeomorph _).symm.trans
      (chartAt H (hcover x).choose_spec.choose)
  mem_chart_source x := by
    have : Nonempty (U (hcover x).choose) := ⟨(hcover x).choose_spec.choose⟩
    have hx := (hcover x).choose_spec.choose_spec
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage]
    refine ⟨⟨_, hx⟩, ?_⟩
    have h := (hφ _).toOpenPartialHomeomorph_left_inv _ (x := (hcover x).choose_spec.choose)
    rw [hx] at h
    rw [h]
    exact mem_chart_source H _
  chart_mem_atlas x := mem_range_self x

include hcover in
/-- Every chart of `chartedSpaceOfIsOpenEmbedding` is the inverse of the embedding of a piece
followed by a chart of that piece. -/
theorem exists_chartAt_chartedSpaceOfIsOpenEmbedding_eq (x : M) :
    ∃ (j : J) (y : U j), φ j y = x ∧
      haveI : Nonempty (U j) := ⟨y⟩
      @chartAt H _ M _ (chartedSpaceOfIsOpenEmbedding hφ hcover) x =
        ((hφ j).toOpenPartialHomeomorph _).symm.trans (chartAt H y) :=
  ⟨_, _, (hcover x).choose_spec.choose_spec, rfl⟩

variable (hdeck : ∀ (j k : J) (x : U j) (y : U k), φ j x = φ k y →
  ∃ T : U j → U k, ContMDiffAt I I n T x ∧ φ k ∘ T =ᶠ[𝓝 x] φ j)

include hdeck in
/-- If the pieces are glued along `C^n` maps, then the inverse of the embedding of one piece,
composed with the embedding of another, is `C^n` wherever it is defined. -/
theorem contMDiffAt_toOpenPartialHomeomorph_symm_comp {j k : J} [Nonempty (U k)] {x : U j}
    (hx : φ j x ∈ range (φ k)) :
    ContMDiffAt I I n (((hφ k).toOpenPartialHomeomorph _).symm ∘ φ j) x := by
  obtain ⟨T, hT, hTφ⟩ := hdeck j k x _ ((hφ k).toOpenPartialHomeomorph_right_inv _ hx).symm
  exact hT.congr_of_eventuallyEq ((hφ k).toOpenPartialHomeomorph_symm_comp_eventuallyEq hTφ)

/-- At two points with the same image, the derivative of the overlap map identifies tangent
vectors with the same image under the derivatives of the local diffeomorphisms. -/
theorem mfderiv_overlap_apply {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Y] [ChartedSpace H Y] [Nonempty Y] [ChartedSpace H M]
    {f : X → M} {g : Y → M} {x : X} {y : Y} (hf : IsLocalDiffeomorphAt I I 1 f x)
    (hg : IsLocalDiffeomorphAt I I 1 g y) (hgo : IsOpenEmbedding g) (hxy : f x = g y)
    (u u' : E) (hu : mfderiv I I f x u = mfderiv I I g y u') :
    mfderiv I I ((hgo.toOpenPartialHomeomorph g).symm ∘ f) x u = u' := by
  let t := (hgo.toOpenPartialHomeomorph g).symm ∘ f
  let T := hg.localInverse ∘ f
  have htx : t x = y := by
    exact congrArg (hgo.toOpenPartialHomeomorph g).symm hxy |>.trans
      (hgo.toOpenPartialHomeomorph_left_inv g)
  have hT : g ∘ T =ᶠ[𝓝 x] f := by
    have h := hg.localInverse_eventuallyEq_right
    rw [← hxy] at h
    exact hf.contMDiffAt.continuousAt.eventually h
  have hEq : t =ᶠ[𝓝 x] T := hgo.toOpenPartialHomeomorph_symm_comp_eventuallyEq hT
  have hdT : ContMDiffAt I I 1 T x := by
    have h := hg.contMDiffAt_localInverse
    rw [← hxy] at h
    exact h.comp x hf.contMDiffAt
  have hd := (hdT.congr_of_eventuallyEq hEq).mdifferentiableAt (by simp)
  have heq : g ∘ t =ᶠ[𝓝 x] f := (hEq.fun_comp g).trans hT
  have hdg : MDifferentiableAt I I g (t x) := htx ▸ hg.mdifferentiableAt (by simp)
  have hc := mfderiv_apply_mfderiv_of_eventuallyEq_comp heq hdg hd u
  rw [htx] at hc
  exact (hg.isInvertible_mfderiv (by simp)).injective (hc.trans hu)

include hdeck in
/-- Pieces that are `C^n` manifolds glued along `C^n` maps give a `C^n` manifold. -/
theorem isManifold_chartedSpaceOfIsOpenEmbedding [∀ j, IsManifold I n (U j)] :
    letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
    IsManifold I n M := by
  let := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
  refine isManifold_of_contDiffOn I n M ?_
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ u hu
  set a := (hcover p).choose
  set b := (hcover q).choose
  have : Nonempty (U a) := ⟨(hcover p).choose_spec.choose⟩
  have : Nonempty (U b) := ⟨(hcover q).choose_spec.choose⟩
  set ψa := (hφ a).toOpenPartialHomeomorph _
  set ψb := (hφ b).toOpenPartialHomeomorph _
  set ca := chartAt H (hcover p).choose_spec.choose
  set cb := chartAt H (hcover q).choose_spec.choose
  have hmem := hu
  simp only [mfld_simps] at hmem
  obtain ⟨⟨hva, hvb, hvcb⟩, huI⟩ := hmem
  set z := ca.symm (I.symm u)
  have hz : z ∈ ca.source := ca.map_target hva
  have key := (contMDiffAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas _)
    (chart_mem_maximalAtlas _) hz hvcb).1
    (contMDiffAt_toOpenPartialHomeomorph_symm_comp hφ hdeck hvb) |>.2
  have hu' : ca.extend I z = u := by
    simp [z, ca.right_inv hva, I.right_inv huI]
  rw [hu'] at key
  refine (key.mono inter_subset_right).congr_of_mem (fun y _ ↦ ?_) hu
  simp only [mfld_simps]

include hdeck in
/-- The inverse of the embedding of a piece is `C^n` on its image. -/
theorem contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding [∀ j, IsManifold I n (U j)] (j : J)
    [Nonempty (U j)] :
    letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
    ContMDiffOn I I n ((hφ j).toOpenPartialHomeomorph _).symm (range (φ j)) := by
  let := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
  have := isManifold_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck
  rintro _ ⟨z, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨a, y, hy, hc⟩ :=
    exists_chartAt_chartedSpaceOfIsOpenEmbedding_eq (H := H) hφ hcover (φ j z)
  have : Nonempty (U a) := ⟨y⟩
  set ψa := (hφ a).toOpenPartialHomeomorph _
  have hright : ∀ w ∈ range (φ a), φ a (ψa.symm w) = w := fun w hw ↦
    (hφ a).toOpenPartialHomeomorph_right_inv _ hw
  have hψy : ψa.symm (φ j z) = y := by
    rw [← hy]
    exact (hφ a).toOpenPartialHomeomorph_left_inv _
  have hmem : ψa.symm.trans (chartAt H y) ∈ maximalAtlas I n M :=
    hc ▸ chart_mem_maximalAtlas (φ j z)
  have hsrc : φ j z ∈ (ψa.symm.trans (chartAt H y)).source := hc ▸ mem_chart_source H (φ j z)
  -- Near `φ j z`, the inverse of `φ a` is the chart of `M` followed by the inverse chart of `U a`.
  have hψa : ContMDiffAt I I n ψa.symm (φ j z) := by
    have h₁ := contMDiffAt_of_mem_maximalAtlas hmem hsrc
    have h₂ : ContMDiffAt I I n (chartAt H y).symm ((ψa.symm.trans (chartAt H y)) (φ j z)) := by
      refine contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas y) ?_
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hψy]
      exact (chartAt H y).map_source (mem_chart_source H y)
    refine (h₂.comp _ h₁).congr_of_eventuallyEq ?_
    filter_upwards [(ψa.symm.trans (chartAt H y)).open_source.mem_nhds hsrc] with w hw
    exact ((chartAt H y).left_inv hw.2).symm
  -- The inverse of `φ j` is the inverse of `φ a` followed by a transition map.
  have hza : φ a (ψa.symm (φ j z)) ∈ range (φ j) := by
    rw [hψy, hy]
    exact mem_range_self z
  have htrans := contMDiffAt_toOpenPartialHomeomorph_symm_comp hφ hdeck hza
  refine (htrans.comp _ hψa).congr_of_eventuallyEq ?_
  filter_upwards [(hφ a).isOpen_range.mem_nhds ⟨y, hy⟩] with w hw
  rw [Function.comp_apply, Function.comp_apply, hright w hw]

include hdeck in
/-- The embedding of a piece is `C^n`. -/
theorem contMDiff_chartedSpaceOfIsOpenEmbedding [∀ j, IsManifold I n (U j)] (j : J) :
    letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
    ContMDiff I I n (φ j) := by
  let := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
  have := isManifold_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck
  intro z
  have : Nonempty (U j) := ⟨z⟩
  obtain ⟨a, y, hy, hc⟩ :=
    exists_chartAt_chartedSpaceOfIsOpenEmbedding_eq (H := H) hφ hcover (φ j z)
  have : Nonempty (U a) := ⟨y⟩
  set ψa := (hφ a).toOpenPartialHomeomorph _
  have hright : ∀ w ∈ range (φ a), φ a (ψa.symm w) = w := fun w hw ↦
    (hφ a).toOpenPartialHomeomorph_right_inv _ hw
  have hψy : ψa.symm (φ j z) = y := by
    rw [← hy]
    exact (hφ a).toOpenPartialHomeomorph_left_inv _
  have hmem : ψa.symm.trans (chartAt H y) ∈ maximalAtlas I n M :=
    hc ▸ chart_mem_maximalAtlas (φ j z)
  have hsrc : φ j z ∈ (ψa.symm.trans (chartAt H y)).source := hc ▸ mem_chart_source H (φ j z)
  -- Near `y`, the embedding `φ a` is the chart of `U a` followed by the inverse chart of `M`.
  have hφa : ContMDiffAt I I n (φ a) ((ψa.symm ∘ φ j) z) := by
    rw [Function.comp_apply, hψy]
    have h₁ := contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := I) (n := n) y)
      (mem_chart_source H y)
    have h₂ : ContMDiffAt I I n (ψa.symm.trans (chartAt H y)).symm (chartAt H y y) := by
      refine contMDiffAt_symm_of_mem_maximalAtlas hmem ?_
      have h := (ψa.symm.trans (chartAt H y)).map_source hsrc
      rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hψy] at h
    refine (h₂.comp y h₁).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H y).open_source.mem_nhds (mem_chart_source H y)] with v hv
    simp [(chartAt H y).left_inv hv, ψa]
  -- The embedding `φ j` is a transition map followed by `φ a`.
  have htrans := contMDiffAt_toOpenPartialHomeomorph_symm_comp hφ hdeck ⟨y, hy⟩
  refine (hφa.comp z htrans).congr_of_eventuallyEq ?_
  filter_upwards [(hφ j).continuous.continuousAt.preimage_mem_nhds
    ((hφ a).isOpen_range.mem_nhds ⟨y, hy⟩)] with v hv
  exact (hright _ hv).symm

include hdeck in
/-- The embedding of a piece, as a `C^n` diffeomorphism from the piece onto its open image. -/
noncomputable def partialDiffeomorphOfIsOpenEmbedding [∀ j, IsManifold I n (U j)] (j : J)
    [Nonempty (U j)] :
    letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
    PartialDiffeomorph I I (U j) M n :=
  letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
  { toPartialEquiv := ((hφ j).toOpenPartialHomeomorph (φ j)).toPartialEquiv
    open_source := ((hφ j).toOpenPartialHomeomorph (φ j)).open_source
    open_target := ((hφ j).toOpenPartialHomeomorph (φ j)).open_target
    contMDiffOn_toFun := (contMDiff_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck j).contMDiffOn
    contMDiffOn_invFun := by
      simpa using contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck j }

/-- The diffeomorphism of a piece onto its image is defined on the whole piece. -/
@[simp]
theorem partialDiffeomorphOfIsOpenEmbedding_source [∀ j, IsManifold I n (U j)] (j : J)
    [Nonempty (U j)] :
    (partialDiffeomorphOfIsOpenEmbedding hφ hcover hdeck j).source = univ :=
  (rfl)

/-- The diffeomorphism of a piece onto its image has the image of the embedding as its target. -/
@[simp]
theorem partialDiffeomorphOfIsOpenEmbedding_target [∀ j, IsManifold I n (U j)] (j : J)
    [Nonempty (U j)] :
    (partialDiffeomorphOfIsOpenEmbedding hφ hcover hdeck j).target = range (φ j) :=
  (hφ j).toOpenPartialHomeomorph_target _

/-- The diffeomorphism of a piece onto its image is the embedding of the piece. -/
@[simp]
theorem coe_partialDiffeomorphOfIsOpenEmbedding [∀ j, IsManifold I n (U j)] (j : J)
    [Nonempty (U j)] :
    ⇑(partialDiffeomorphOfIsOpenEmbedding hφ hcover hdeck j) = φ j :=
  (rfl)

include hdeck in
/-- The embedding of a piece is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding [∀ j, IsManifold I n (U j)] (j : J) :
    letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
    IsLocalDiffeomorph I I n (φ j) := by
  let := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
  intro x
  have : Nonempty (U j) := ⟨x⟩
  simpa using (partialDiffeomorphOfIsOpenEmbedding hφ hcover hdeck j).isLocalDiffeomorphAt _ _ _
    (x := x) (by simp)

include hdeck in
/-- **Smooth maps out of a glued space.** A map out of `M` is `C^n` exactly when its composite
with the embedding of every piece is `C^n`. -/
theorem contMDiff_iff_chartedSpaceOfIsOpenEmbedding [∀ j, IsManifold I n (U j)] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {g : M → N} :
    letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
    ContMDiff I I' n g ↔ ∀ j, ContMDiff I I' n (g ∘ φ j) := by
  let := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
  refine ⟨fun hg j ↦ hg.comp (contMDiff_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck j),
    fun hg x ↦ ?_⟩
  obtain ⟨j, y, rfl⟩ := hcover x
  have : Nonempty (U j) := ⟨y⟩
  have hrange : range (φ j) ∈ 𝓝 (φ j y) := (hφ j).isOpen_range.mem_nhds (mem_range_self y)
  -- Near a point of the image of `U j`, `g` is `g ∘ φ j` composed with the inverse of `φ j`.
  refine ((hg j y).comp_of_eq
    ((contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck j).contMDiffAt hrange)
    ((hφ j).toOpenPartialHomeomorph_left_inv _)).congr_of_eventuallyEq ?_
  filter_upwards [hrange] with w hw
  simp [(hφ j).toOpenPartialHomeomorph_right_inv _ hw]

include hcover in
/-- **Local diffeomorphisms out of a jointly surjective family.** If every map `φ j` of a jointly
surjective family is a `C^n` local diffeomorphism, then a map out of `M` is a `C^n` local
diffeomorphism exactly when its composite with every `φ j` is one. -/
theorem isLocalDiffeomorph_iff_forall_comp [ChartedSpace H M]
    (hφM : ∀ j, IsLocalDiffeomorph I I n (φ j)) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {g : M → N} :
    IsLocalDiffeomorph I I' n g ↔ ∀ j, IsLocalDiffeomorph I I' n (g ∘ φ j) := by
  refine ⟨fun hg j y ↦ (hφM j y).comp_iff_right.2 (hg _), fun hg x ↦ ?_⟩
  obtain ⟨j, y, rfl⟩ := hcover x
  exact (hφM j y).comp_iff_right.1 (hg j y)

include hdeck in
/-- **Local diffeomorphisms out of a glued space.** A map out of `M` is a `C^n` local
diffeomorphism exactly when its composite with the embedding of every piece is one. -/
theorem isLocalDiffeomorph_iff_chartedSpaceOfIsOpenEmbedding [∀ j, IsManifold I n (U j)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {g : M → N} :
    letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
    IsLocalDiffeomorph I I' n g ↔ ∀ j, IsLocalDiffeomorph I I' n (g ∘ φ j) :=
  letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover
  isLocalDiffeomorph_iff_forall_comp hcover
    (isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck)

include hcover in
/-- **Uniqueness of glued atlases.** Two `C^n` manifold structures on `M` for which every map
`φ j` of a jointly surjective family is a `C^n` local diffeomorphism have the same maximal atlas.
The maps `φ j` need not be embeddings. -/
theorem maximalAtlas_eq_of_forall_isLocalDiffeomorph {c c' : ChartedSpace H M}
    (hc : letI := c; IsManifold I n M) (hc' : letI := c'; IsManifold I n M)
    (hφc : ∀ j, letI := c; IsLocalDiffeomorph I I n (φ j))
    (hφc' : ∀ j, letI := c'; IsLocalDiffeomorph I I n (φ j)) :
    (letI := c; maximalAtlas I n M) = (letI := c'; maximalAtlas I n M) := by
  -- For either structure, a chart `e` belongs to the maximal atlas exactly when every `e ∘ φ j`
  -- is a local diffeomorphism on the preimage of its source, a condition independent of the
  -- structure.
  have key (c : ChartedSpace H M) (hc : letI := c; IsManifold I n M)
      (hφc : ∀ j, letI := c; IsLocalDiffeomorph I I n (φ j)) (e : OpenPartialHomeomorph M H) :
      (letI := c; e ∈ maximalAtlas I n M) ↔
        ∀ j y, φ j y ∈ e.source → IsLocalDiffeomorphAt I I n (e ∘ φ j) y := by
    let := c
    rw [IsManifold.mem_maximalAtlas_iff_forall_isLocalDiffeomorphAt]
    refine ⟨fun h j y hy ↦ (hφc j y).comp_iff_right.2 (h _ hy), fun h x hx ↦ ?_⟩
    obtain ⟨j, y, rfl⟩ := hcover x
    exact (hφc j y).comp_iff_right.1 (h j y hx)
  ext e
  rw [key c hc hφc, key c' hc' hφc']

omit hdeck in
/-- **Uniqueness of the glued atlas.** A `C^n` manifold structure on `M` for which the embedding
of every piece is a `C^n` local diffeomorphism has the same maximal atlas as
`chartedSpaceOfIsOpenEmbedding`. -/
theorem maximalAtlas_chartedSpaceOfIsOpenEmbedding_eq [∀ j, IsManifold I n (U j)]
    {c : ChartedSpace H M} (hc : letI := c; IsManifold I n M)
    (hφc : ∀ j, letI := c; IsLocalDiffeomorph I I n (φ j)) :
    (letI := chartedSpaceOfIsOpenEmbedding (H := H) hφ hcover; maximalAtlas I n M) =
      (letI := c; maximalAtlas I n M) := by
  -- The transition maps are `C^n` because each `φ k` is a local diffeomorphism for `c`.
  have hdeck := exists_contMDiffAt_transition_of_isLocalDiffeomorph hφc
  exact maximalAtlas_eq_of_forall_isLocalDiffeomorph hcover
    (isManifold_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck) hc
    (isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck) hφc

end

section Comparison

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H₀ : Type*} [TopologicalSpace H₀]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I₀ : ModelWithCorners 𝕜 E₀ H₀}
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {J : Type*} {U : J → Type*} [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace H₀ (U j)]

/-- **Diffeomorphism from a jointly surjective family.** If `φ j : U j → M` is jointly surjective,
`e : N ≃ M` is a bijection, every `φ j` is a `C^n` local diffeomorphism into `M`, and every
`e.symm ∘ φ j` is a `C^n` local diffeomorphism into `N`, then `e` is a `C^n` diffeomorphism
`N ≃ₘ^n⟮I', I⟯ M`. Neither `IsManifold` nor continuity of `e` needs to be assumed separately. -/
def diffeomorphOfForallIsLocalDiffeomorphEquiv
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x) (e : N ≃ M)
    (hφM : ∀ j, IsLocalDiffeomorph I₀ I n (φ j))
    (hφN : ∀ j, IsLocalDiffeomorph I₀ I' n (e.symm ∘ φ j)) :
    N ≃ₘ^n⟮I', I⟯ M where
  toEquiv := e
  contMDiff_toFun z := by
    obtain ⟨j, y, hy⟩ := hcover (e z)
    have hyz : (e.symm ∘ φ j) y = z := by
      simp only [Function.comp_apply, hy, e.symm_apply_apply]
    have hcomp : ContMDiffAt I₀ I n (⇑e ∘ (⇑e.symm ∘ φ j)) y := by
      have heq : ⇑e ∘ (⇑e.symm ∘ φ j) = φ j :=
        funext fun w ↦ e.apply_symm_apply (φ j w)
      rw [heq]
      exact (hφM j y).contMDiffAt
    rw [← hyz]
    exact ((hφN j y).contMDiffAt_comp_iff le_rfl).1 hcomp
  contMDiff_invFun x := by
    obtain ⟨j, y, rfl⟩ := hcover x
    exact ((hφM j y).contMDiffAt_comp_iff le_rfl).1 (hφN j y).contMDiffAt

/-- The underlying equivalence of `diffeomorphOfForallIsLocalDiffeomorphEquiv` is `e`. -/
@[simp]
theorem diffeomorphOfForallIsLocalDiffeomorphEquiv_toEquiv
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x) (e : N ≃ M)
    (hφM : ∀ j, IsLocalDiffeomorph I₀ I n (φ j))
    (hφN : ∀ j, IsLocalDiffeomorph I₀ I' n (e.symm ∘ φ j)) :
    (diffeomorphOfForallIsLocalDiffeomorphEquiv hcover e hφM hφN).toEquiv = e :=
  (rfl)

/-- The forward map of `diffeomorphOfForallIsLocalDiffeomorphEquiv` is `e`. -/
@[simp]
theorem coe_diffeomorphOfForallIsLocalDiffeomorphEquiv
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x) (e : N ≃ M)
    (hφM : ∀ j, IsLocalDiffeomorph I₀ I n (φ j))
    (hφN : ∀ j, IsLocalDiffeomorph I₀ I' n (e.symm ∘ φ j)) :
    ⇑(diffeomorphOfForallIsLocalDiffeomorphEquiv hcover e hφM hφN) = e :=
  (rfl)

/-- The inverse map of `diffeomorphOfForallIsLocalDiffeomorphEquiv` is `e.symm`. -/
@[simp]
theorem coe_diffeomorphOfForallIsLocalDiffeomorphEquiv_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x) (e : N ≃ M)
    (hφM : ∀ j, IsLocalDiffeomorph I₀ I n (φ j))
    (hφN : ∀ j, IsLocalDiffeomorph I₀ I' n (e.symm ∘ φ j)) :
    ⇑(diffeomorphOfForallIsLocalDiffeomorphEquiv hcover e hφM hφN).symm = e.symm :=
  (rfl)

/-- Evaluating `diffeomorphOfForallIsLocalDiffeomorphEquiv` at `z` gives `e z`. -/
@[simp]
theorem diffeomorphOfForallIsLocalDiffeomorphEquiv_apply
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x) (e : N ≃ M)
    (hφM : ∀ j, IsLocalDiffeomorph I₀ I n (φ j))
    (hφN : ∀ j, IsLocalDiffeomorph I₀ I' n (e.symm ∘ φ j)) (z : N) :
    diffeomorphOfForallIsLocalDiffeomorphEquiv hcover e hφM hφN z = e z :=
  (rfl)

/-- Evaluating the inverse of `diffeomorphOfForallIsLocalDiffeomorphEquiv` at `x` gives
`e.symm x`. -/
@[simp]
theorem diffeomorphOfForallIsLocalDiffeomorphEquiv_symm_apply
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x) (e : N ≃ M)
    (hφM : ∀ j, IsLocalDiffeomorph I₀ I n (φ j))
    (hφN : ∀ j, IsLocalDiffeomorph I₀ I' n (e.symm ∘ φ j)) (x : M) :
    (diffeomorphOfForallIsLocalDiffeomorphEquiv hcover e hφM hφN).symm x = e.symm x :=
  (rfl)

/-- **Identity diffeomorphism between two atlases on the same carrier.** Two charted-space
structures `c` and `c'` on `M` for which every map `φ j` of a jointly surjective family is a `C^n`
local diffeomorphism are `C^n` diffeomorphic via the identity map. -/
def diffeomorphOfForallIsLocalDiffeomorph
    {M : Type*} [TopologicalSpace M] (c : ChartedSpace H M) (c' : ChartedSpace H' M)
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x)
    (hφc : ∀ j, letI := c; IsLocalDiffeomorph I₀ I n (φ j))
    (hφc' : ∀ j, letI := c'; IsLocalDiffeomorph I₀ I' n (φ j)) :
    @Diffeomorph 𝕜 _ E _ _ E' _ _ H _ H' _ I I' M _ c M _ c' n :=
  @diffeomorphOfForallIsLocalDiffeomorphEquiv 𝕜 _ E₀ _ _ E' _ _ E _ _ H₀ _ H' _ H _ I₀ I' I n
    J U _ _ M _ c' M _ c φ hcover (Equiv.refl M) hφc' hφc

/-- The underlying map of `diffeomorphOfForallIsLocalDiffeomorph` is the identity. -/
@[simp]
theorem coe_diffeomorphOfForallIsLocalDiffeomorph
    {M : Type*} [TopologicalSpace M] (c : ChartedSpace H M) (c' : ChartedSpace H' M)
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x)
    (hφc : ∀ j, letI := c; IsLocalDiffeomorph I₀ I n (φ j))
    (hφc' : ∀ j, letI := c'; IsLocalDiffeomorph I₀ I' n (φ j)) :
    ⇑(diffeomorphOfForallIsLocalDiffeomorph c c' hcover hφc hφc') = id :=
  (rfl)

/-- `diffeomorphOfForallIsLocalDiffeomorph` fixes every point. -/
@[simp]
theorem diffeomorphOfForallIsLocalDiffeomorph_apply
    {M : Type*} [TopologicalSpace M] (c : ChartedSpace H M) (c' : ChartedSpace H' M)
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x)
    (hφc : ∀ j, letI := c; IsLocalDiffeomorph I₀ I n (φ j))
    (hφc' : ∀ j, letI := c'; IsLocalDiffeomorph I₀ I' n (φ j)) (x : M) :
    diffeomorphOfForallIsLocalDiffeomorph c c' hcover hφc hφc' x = x :=
  (rfl)

/-- The inverse of `diffeomorphOfForallIsLocalDiffeomorph` fixes every point. -/
@[simp]
theorem diffeomorphOfForallIsLocalDiffeomorph_symm_apply
    {M : Type*} [TopologicalSpace M] (c : ChartedSpace H M) (c' : ChartedSpace H' M)
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x)
    (hφc : ∀ j, letI := c; IsLocalDiffeomorph I₀ I n (φ j))
    (hφc' : ∀ j, letI := c'; IsLocalDiffeomorph I₀ I' n (φ j)) (x : M) :
    @Diffeomorph.symm 𝕜 _ E _ _ E' _ _ H _ H' _ I I' M _ c M _ c' n
      (diffeomorphOfForallIsLocalDiffeomorph c c' hcover hφc hφc') x = x :=
  (rfl)

/-- Forgetting smoothness of `diffeomorphOfForallIsLocalDiffeomorph` gives `Equiv.refl M`. -/
@[simp]
theorem diffeomorphOfForallIsLocalDiffeomorph_toEquiv
    {M : Type*} [TopologicalSpace M] (c : ChartedSpace H M) (c' : ChartedSpace H' M)
    {φ : ∀ j, U j → M} (hcover : ∀ x, ∃ j y, φ j y = x)
    (hφc : ∀ j, letI := c; IsLocalDiffeomorph I₀ I n (φ j))
    (hφc' : ∀ j, letI := c'; IsLocalDiffeomorph I₀ I' n (φ j)) :
    @Diffeomorph.toEquiv 𝕜 _ E _ _ E' _ _ H _ H' _ I I' M _ c M _ c' n
      (diffeomorphOfForallIsLocalDiffeomorph c c' hcover hφc hφc') = Equiv.refl M :=
  (rfl)

end Comparison

end TauCeti
