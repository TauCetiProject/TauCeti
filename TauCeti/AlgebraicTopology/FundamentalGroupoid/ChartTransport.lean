/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall

/-!
# Transport along paths of a presheaf on the subsets of a manifold

Let `M` be a topological space modelled on a finite-dimensional real normed space `E`, and let
`F : (Set M)ᵒᵖ ⥤ A` assign to every subset `S` of `M` an object `F S` of a category `A`, with
restriction maps `F T ⟶ F S` for `S ⊆ T`. Suppose that `F` is constant along compact convex sets
of charts: for every open partial homeomorphism `φ : M → E` and every compact convex `K` in the
target of `φ`, the restriction `F (φ.symm '' K) ⟶ F {x}` is an isomorphism for each point `x` over
`K` (`TauCeti.IsChartConstant`). Then the values `F {x}` at the points of `M` form a functor out
of the fundamental groupoid of `M`, `TauCeti.chartTransport E F hF`: along a path inside such a
set `φ.symm '' K`, the transport is the unique map compatible with the restrictions from
`F (φ.symm '' K)` to the two endpoints
(`TauCeti.map_comp_chartTransportMap`), and this property together with compatibility with
composition characterizes the transport (`TauCeti.eq_chartTransportMap`). Restrictions from `F M`
to the points of `M` are parallel for this transport
(`TauCeti.map_univ_comp_chartTransportMap`). Conversely, in a concrete category, a family of
elements of `F {x}` over an open set `V` that is invariant under transport along paths in `V` is
represented on a closed ball of the chart at every point of `V`
(`TauCeti.exists_map_eq_of_transport`).

The main examples are the local homology groups `Hₖ(M, M ∖ S)`: with constant coefficients this is
`TauCeti.localHomologySystem`, the orientation local system of `M` in the top degree, and with
twisted coefficients `TauCeti.LocalCoefficientSystem.twistedLocalHomologySystem`.

## Implementation notes

On each open convex patch of a chart there is a functor sending a path to the comparison of its
endpoints through the closure of the patch. Two patches give the same comparison near each point
of their overlap, since both factor through a small ball in one chart. So the local functors
agree on overlaps, and they glue (`TauCeti.FundamentalGroupoid.glue`) to a functor out of the
fundamental groupoid of `M`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, the local homology groups `Hₙ(M | x)`, local
  orientations, and the comparison through `Hₙ(M | B)` for balls `B` in charts, which Hatcher
  uses to topologize the orientation covering `M_R`.
-/

public section

noncomputable section

open CategoryTheory Metric Opposite Set Topology

universe v u w w'

namespace TauCeti

variable {A : Type u} [Category.{v} A] {M : Type w} [TopologicalSpace M] {E : Type w'}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (Set M)ᵒᵖ ⥤ A)

omit [TopologicalSpace M] in
/-- Restrictions along `S ⊆ T ⊆ W` compose. -/
private lemma map_homOfLE_op_comp {S T W : Set M} (h₁ : S ⊆ T) (h₂ : T ⊆ W) :
    F.map (homOfLE h₂).op ≫ F.map (homOfLE h₁).op = F.map (homOfLE (h₁.trans h₂)).op := by
  rw [← F.map_comp]
  rfl

omit [TopologicalSpace M] in
/-- Let `S ⊆ T` contain `x` and `y`, and let the restrictions from `S` and from `T` to `x` be
isomorphisms. Then comparing `x` with `y` through `T` and restricting from `S` to `x` gives the
restriction from `S` to `y`. -/
private lemma map_homOfLE_comp_inv_comp {S T : Set M} (hST : S ⊆ T) {x y : M}
    (hx : {x} ⊆ S) (hy : {y} ⊆ S) [IsIso (F.map (homOfLE hx).op)]
    [IsIso (F.map (homOfLE (hx.trans hST)).op)] :
    F.map (homOfLE hx).op ≫ inv (F.map (homOfLE (hx.trans hST)).op) ≫
        F.map (homOfLE (hy.trans hST)).op =
      F.map (homOfLE hy).op := by
  have hfac := map_homOfLE_op_comp F hx hST
  have := IsIso.of_isIso_fac_right hfac
  have hinv : F.map (homOfLE hx).op ≫ inv (F.map (homOfLE (hx.trans hST)).op) =
      inv (F.map (homOfLE hST).op) :=
    IsIso.eq_inv_of_hom_inv_id (by rw [← Category.assoc, hfac, IsIso.hom_inv_id])
  rw [← Category.assoc, hinv, ← map_homOfLE_op_comp F hy hST, IsIso.inv_hom_id_assoc]

variable (E) in
/-- **Constancy along compact convex sets of charts.** A presheaf `F` on the subsets of `M` is
constant along compact convex sets of charts into `E` if, for every open partial homeomorphism
`φ : M → E`, every compact convex `K ⊆ φ.target` and every `x ∈ φ.source` with `φ x ∈ K`, the
restriction `F (φ.symm '' K) ⟶ F {x}` is an isomorphism. -/
@[expose]
def IsChartConstant : Prop :=
  ∀ (φ : OpenPartialHomeomorph M E) {K : Set E}, Convex ℝ K → IsCompact K → K ⊆ φ.target →
    ∀ {x : M} (hx : x ∈ φ.source) (hxK : φ x ∈ K),
      IsIso (F.map (homOfLE (singleton_subset_iff.2 ⟨φ x, hxK, φ.left_inv hx⟩ :
        {x} ⊆ φ.symm '' K)).op)

/-- An open, bounded, convex subset of the target of a chart whose closure also lies in the
target. These patches index the cover over which the transport is glued. -/
private structure Patch (M : Type w) (E : Type w') [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  chart : OpenPartialHomeomorph M E
  set : Set E
  isOpen : IsOpen set
  convex : Convex ℝ set
  isBounded : Bornology.IsBounded set
  closure_subset : closure set ⊆ chart.target

/-- The part of `M` lying over a patch. -/
private def Patch.domain (P : Patch M E) : Set M := P.chart.source ∩ P.chart ⁻¹' P.set

/-- The image in `M` of the closure of a patch. -/
private def Patch.closedImage (P : Patch M E) : Set M := P.chart.symm '' closure P.set

private lemma Patch.isOpen_domain (P : Patch M E) : IsOpen P.domain :=
  P.chart.isOpen_inter_preimage P.isOpen

private lemma Patch.singleton_subset_closedImage (P : Patch M E) {x : M} (hx : x ∈ P.domain) :
    {x} ⊆ P.closedImage :=
  singleton_subset_iff.2 ⟨P.chart x, subset_closure hx.2, P.chart.left_inv hx.1⟩

private lemma Patch.domain_subset_closedImage (P : Patch M E) : P.domain ⊆ P.closedImage :=
  fun _ hx ↦ P.singleton_subset_closedImage hx rfl

omit [NormedSpace ℝ E] in
private lemma closure_ball_half_subset_ball (c : E) {ε : ℝ} (hε : 0 < ε) :
    closure (ball c (ε / 2)) ⊆ ball c ε :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))

/-- The patch of `φ` given by the ball of radius `ε / 2` about `c`, where the ball of radius `ε`
lies in the target of `φ`. -/
private def Patch.ofBall (φ : OpenPartialHomeomorph M E) (c : E) {ε : ℝ} (hε : 0 < ε)
    (h : ball c ε ⊆ φ.target) : Patch M E where
  chart := φ
  set := ball c (ε / 2)
  isOpen := isOpen_ball
  convex := convex_ball _ _
  isBounded := isBounded_ball
  closure_subset := (closure_ball_half_subset_ball c hε).trans h

private lemma Patch.mem_domain_ofBall (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {ε : ℝ} (hε : 0 < ε) (h : ball (φ x) ε ⊆ φ.target) :
    x ∈ (Patch.ofBall φ (φ x) hε h).domain :=
  ⟨hx, mem_ball_self (by linarith)⟩

/-- Every point of `M` lies in the domain of a patch of a chart at that point. -/
private lemma Patch.exists_domain_mem_nhds [ChartedSpace E M] (x : M) :
    ∃ P : Patch M E, P.domain ∈ 𝓝 x := by
  let φ := chartAt E x
  obtain ⟨ε, hε, hεφ⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source
    (mem_chart_source E x))
  let P := Patch.ofBall φ (φ x) hε hεφ
  exact ⟨P, P.isOpen_domain.mem_nhds (Patch.mem_domain_ofBall φ (mem_chart_source E x) hε hεφ)⟩

/-- Near a point `z` of the domain of `P` lying in an open set `U`, there is a patch of the same
chart whose closed image lies in `U`. -/
private lemma Patch.exists_closedImage_subset (P : Patch M E) {z : M} (hz : z ∈ P.domain)
    {U : Set M} (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ Q : Patch M E, z ∈ Q.domain ∧ Q.closedImage ⊆ U := by
  have hopen : IsOpen (P.chart.target ∩ P.chart.symm ⁻¹' U) :=
    P.chart.isOpen_inter_preimage_symm hU
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hopen (P.chart z)
    ⟨P.chart.map_source hz.1, by rwa [Set.mem_preimage, P.chart.left_inv hz.1]⟩
  have hεφ := hεU.trans inter_subset_left
  refine ⟨Patch.ofBall P.chart (P.chart z) hε hεφ, Patch.mem_domain_ofBall _ hz.1 hε hεφ, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hεU (closure_ball_half_subset_ball _ hε hy)).2

variable [FiniteDimensional ℝ E]

private lemma Patch.isCompact_closure (P : Patch M E) : IsCompact (closure P.set) :=
  isCompact_of_isClosed_isBounded isClosed_closure P.isBounded.closure

variable {F} (hF : IsChartConstant E F)
include hF

private lemma Patch.isIso_map (P : Patch M E) {x : M} (hx : x ∈ P.domain) :
    IsIso (F.map (homOfLE (P.singleton_subset_closedImage hx)).op) :=
  hF P.chart P.convex.closure P.isCompact_closure P.closure_subset hx.1 (subset_closure hx.2)

/-- The restriction from the closed image of a patch to a point of its domain, as an
isomorphism. -/
private def Patch.iso (P : Patch M E) {x : M} (hx : x ∈ P.domain) :
    F.obj (op P.closedImage) ≅ F.obj (op {x}) :=
  haveI := P.isIso_map hF hx
  asIso (F.map (homOfLE (P.singleton_subset_closedImage hx)).op)

private lemma Patch.iso_hom (P : Patch M E) {x : M} (hx : x ∈ P.domain) :
    (P.iso hF hx).hom = F.map (homOfLE (P.singleton_subset_closedImage hx)).op :=
  rfl

private lemma Patch.iso_inv (P : Patch M E) {x : M} (hx : x ∈ P.domain)
    [IsIso (F.map (homOfLE (P.singleton_subset_closedImage hx)).op)] :
    (P.iso hF hx).inv = inv (F.map (homOfLE (P.singleton_subset_closedImage hx)).op) :=
  asIso_inv _

/-- The functor on the fundamental groupoid of the domain of a patch: a path is sent to the
comparison of the values at its endpoints through the value on the closed image of the patch. -/
private def Patch.functor (P : Patch M E) : FundamentalGroupoid P.domain ⥤ A where
  obj a := F.obj (op {a.as.val})
  map {a b} _ := (P.iso hF a.as.property).inv ≫ (P.iso hF b.as.property).hom
  map_id _ := Iso.inv_hom_id _
  map_comp _ _ := by simp

/-- Comparing two points through a patch `P` agrees with comparing them through a patch `S`
whose closed image lies in that of `P`. -/
private lemma Patch.iso_inv_comp_iso_hom (P S : Patch M E) {x y : M} (hxP : x ∈ P.domain)
    (hyP : y ∈ P.domain) (hxS : x ∈ S.domain) (hyS : y ∈ S.domain)
    (hSP : S.closedImage ⊆ P.closedImage) :
    (P.iso hF hxP).inv ≫ (P.iso hF hyP).hom = (S.iso hF hxS).inv ≫ (S.iso hF hyS).hom := by
  have : IsIso (F.map (homOfLE (S.singleton_subset_closedImage hxS)).op) :=
    (S.iso hF hxS).isIso_hom
  have : IsIso (F.map (homOfLE
      (Set.Subset.trans (S.singleton_subset_closedImage hxS) hSP)).op) :=
    (P.iso hF hxP).isIso_hom
  rw [Iso.eq_inv_comp]
  simp only [Patch.iso_hom, Patch.iso_inv]
  exact map_homOfLE_comp_inv_comp F hSP (S.singleton_subset_closedImage hxS)
    (S.singleton_subset_closedImage hyS)

/-- The local functors of two patches agree on the fundamental groupoid of the intersection of
their domains. -/
private lemma Patch.map_inclusion_comp_functor (P Q : Patch M E) :
    FundamentalGroupoid.map (ContinuousMap.inclusion
        (inter_subset_left : P.domain ∩ Q.domain ⊆ P.domain)) ⋙ P.functor hF =
      FundamentalGroupoid.map (ContinuousMap.inclusion
        (inter_subset_right : P.domain ∩ Q.domain ⊆ Q.domain)) ⋙ Q.functor hF := by
  -- Near each point of the overlap, a small patch of the chart of `P` has closed image inside
  -- the overlap, and both local functors agree with its comparison maps.
  let W : {S : Patch M E // S.closedImage ⊆ P.domain ∩ Q.domain} → Set ↥(P.domain ∩ Q.domain) :=
    fun S ↦ Subtype.val ⁻¹' S.val.domain
  refine FundamentalGroupoid.functor_ext (U := W) (fun z ↦ ?_) fun S ↦ ?_
  · obtain ⟨S, hzS, hS⟩ := P.exists_closedImage_subset z.property.1
      (P.isOpen_domain.inter Q.isOpen_domain) z.property
    exact ⟨⟨S, hS⟩, continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (S.isOpen_domain.mem_nhds hzS)⟩
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b _ ↦ heq_of_eq ?_
  exact (P.iso_inv_comp_iso_hom hF S.val _ _ a.as.property b.as.property
    (S.property.trans (inter_subset_left.trans P.domain_subset_closedImage))).trans
    (Q.iso_inv_comp_iso_hom hF S.val _ _ a.as.property b.as.property
      (S.property.trans (inter_subset_right.trans Q.domain_subset_closedImage))).symm

variable [ChartedSpace E M]

/-- The functor out of the fundamental groupoid of `M` glued from the local functors of the
patches. Its object at `x` is only propositionally `F {x}`. -/
private def gluedSystem : FundamentalGroupoid M ⥤ A :=
  FundamentalGroupoid.glue Patch.exists_domain_mem_nhds (fun P : Patch M E ↦ P.functor hF)
    fun P Q ↦ P.map_inclusion_comp_functor hF Q

private lemma gluedSystem_obj (x : FundamentalGroupoid M) :
    (gluedSystem hF).obj x = F.obj (op {x.as}) := by
  obtain ⟨P, hP⟩ := Patch.exists_domain_mem_nhds (E := E) x.as
  exact FundamentalGroupoid.glue_obj_mk _ _ _ P (mem_of_mem_nhds hP)

variable (E F) in
/-- The transport `F {x} ⟶ F {y}` along a path class from `x` to `y`, for a presheaf `F` on the
subsets of a topological space `M` modelled on a finite-dimensional real normed space `E` which is
constant along compact convex sets of charts. Along a path inside a compact convex set of a chart
it is described by `TauCeti.map_comp_chartTransportMap`, which characterizes it
(`TauCeti.eq_chartTransportMap`). -/
def chartTransportMap {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    F.obj (op {x.as}) ⟶ F.obj (op {y.as}) :=
  eqToHom (gluedSystem_obj hF x).symm ≫ (gluedSystem hF).map f ≫ eqToHom (gluedSystem_obj hF y)

@[simp]
theorem chartTransportMap_id (x : FundamentalGroupoid M) :
    chartTransportMap E F hF (𝟙 x) = 𝟙 _ := by
  simp [chartTransportMap]

@[simp]
theorem chartTransportMap_comp {x y z : FundamentalGroupoid M} (f : x ⟶ y) (g : y ⟶ z) :
    chartTransportMap E F hF (f ≫ g) = chartTransportMap E F hF f ≫ chartTransportMap E F hF g := by
  simp [chartTransportMap]

variable (E F) in
/-- **Transport along paths of a presheaf constant along chart sets.** For a topological space `M`
modelled on a finite-dimensional real normed space `E` and a presheaf `F` on the subsets of `M`
which is constant along compact convex sets of charts, the values `F {x}` at the points of `M`
form a functor out of the fundamental groupoid of `M`, with the transport maps
`TauCeti.chartTransportMap`. -/
@[expose, simps]
def chartTransport : FundamentalGroupoid M ⥤ A where
  obj x := F.obj (op {x.as})
  map f := chartTransportMap E F hF f
  map_id := chartTransportMap_id hF
  map_comp := chartTransportMap_comp hF

/-- Along a path inside the domain of a patch, the transport is the comparison of the endpoints
through the closed image of the patch. -/
private lemma Patch.chartTransportMap_mk (P : Patch M E) {x y : M} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ P.domain) :
    chartTransportMap E F hF
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
      (P.iso hF (γ.source ▸ hγ 0)).inv ≫ (P.iso hF (γ.target ▸ hγ 1)).hom := by
  let γ' : Path (⟨x, γ.source ▸ hγ 0⟩ : P.domain) ⟨y, γ.target ▸ hγ 1⟩ := γ.codRestrict hγ
  have hγ' : (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal P.domain)).map
        (Path.Homotopic.Quotient.mk γ') :=
    congrArg Path.Homotopic.Quotient.mk
      (Path.map_codRestrict (x := ⟨x, γ.source ▸ hγ 0⟩) (y := ⟨y, γ.target ▸ hγ 1⟩) γ hγ).symm
  have h := Functor.hcongr_hom (FundamentalGroupoid.map_subtypeVal_comp_glue
    Patch.exists_domain_mem_nhds (fun P : Patch M E ↦ P.functor hF)
    (fun P Q ↦ P.map_inclusion_comp_functor hF Q) P) (Path.Homotopic.Quotient.mk γ')
  apply eq_of_heq
  rw [chartTransportMap, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, hγ']
  -- `gluedSystem` is the glued functor, and the local functor of `P` sends a path to the
  -- comparison through `P`.
  exact h

/-- **Transport along a path in a chart.** Let `K ⊆ φ.target` be compact and convex, and let `γ`
be a path from `x` to `y` inside `φ.symm '' K`. Then the transport along `γ` is compatible with
the restrictions `F (φ.symm '' K) ⟶ F {x}` and `F (φ.symm '' K) ⟶ F {y}`. Since the first of these
is an isomorphism, this determines the transport. -/
theorem map_comp_chartTransportMap (φ : OpenPartialHomeomorph M E) {K : Set E}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKφ : K ⊆ φ.target) {x y : M} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ φ.symm '' K) :
    F.map (homOfLE (singleton_subset_iff.2 (γ.source ▸ hγ 0))).op ≫
        chartTransportMap E F hF
          (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
      F.map (homOfLE (singleton_subset_iff.2 (γ.target ▸ hγ 1))).op := by
  -- A thickening of `K` is a patch of `φ` containing `γ`; compare through its closed image.
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_cthickening_subset_open φ.open_target hKφ
  let P : Patch M E :=
    { chart := φ
      set := thickening δ K
      isOpen := isOpen_thickening
      convex := hK.thickening δ
      isBounded := hKc.isBounded.thickening
      closure_subset := (closure_thickening_subset_cthickening δ K).trans hδK }
  have hγP (t : unitInterval) : γ t ∈ P.domain := by
    obtain ⟨z, hz, hzt⟩ := hγ t
    refine hzt ▸ ⟨φ.map_target (hKφ hz), ?_⟩
    rw [Set.mem_preimage, φ.right_inv (hKφ hz)]
    exact self_subset_thickening hδ K hz
  have hKP : φ.symm '' K ⊆ P.closedImage :=
    image_mono fun z hz ↦ subset_closure (self_subset_thickening hδ K hz)
  rw [P.chartTransportMap_mk hF γ hγP]
  obtain ⟨z, hz, hzx⟩ := γ.source ▸ hγ 0
  have : IsIso (F.map (homOfLE (singleton_subset_iff.2 (γ.source ▸ hγ 0))).op) := by
    subst hzx
    exact hF φ hK hKc hKφ (φ.map_target (hKφ hz)) ((φ.right_inv (hKφ hz)).symm ▸ hz)
  have : IsIso (F.map (homOfLE
      (Set.Subset.trans (singleton_subset_iff.2 (γ.source ▸ hγ 0)) hKP)).op) :=
    (P.iso hF (γ.source ▸ hγP 0)).isIso_hom
  rw [Patch.iso_inv, Patch.iso_hom]
  exact map_homOfLE_comp_inv_comp F hKP _ _

/-- **Uniqueness of the transport.** A family of maps `F {x} ⟶ F {y}` indexed by path classes from
`x` to `y`, compatible with composition and satisfying the conclusion of
`TauCeti.map_comp_chartTransportMap` along paths inside compact convex sets of charts, is the
transport `TauCeti.chartTransport`. -/
theorem eq_chartTransportMap
    (t : ∀ {x y : FundamentalGroupoid M}, (x ⟶ y) → (F.obj (op {x.as}) ⟶ F.obj (op {y.as})))
    (ht : ∀ {x y z : FundamentalGroupoid M} (f : x ⟶ y) (g : y ⟶ z), t (f ≫ g) = t f ≫ t g)
    (hchart : ∀ (φ : OpenPartialHomeomorph M E) {K : Set E}, Convex ℝ K → IsCompact K →
      K ⊆ φ.target → ∀ {x y : M} (γ : Path x y) (hγ : ∀ s, γ s ∈ φ.symm '' K),
        F.map (homOfLE (singleton_subset_iff.2 (γ.source ▸ hγ 0))).op ≫
            t (Path.Homotopic.Quotient.mk γ :
              FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
          F.map (homOfLE (singleton_subset_iff.2 (γ.target ▸ hγ 1))).op)
    {x y : FundamentalGroupoid M} (f : x ⟶ y) : t f = chartTransportMap E F hF f := by
  -- Along a path in the domain of a patch, `t` is the comparison through the patch.
  have hpatch (P : Patch M E) {a b : M} (γ : Path a b) (hγ : ∀ s, γ s ∈ P.domain) :
      t (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
        (P.iso hF (γ.source ▸ hγ 0)).inv ≫ (P.iso hF (γ.target ▸ hγ 1)).hom := by
    rw [Iso.eq_inv_comp, Patch.iso_hom, Patch.iso_hom]
    exact hchart P.chart P.convex.closure P.isCompact_closure P.closure_subset γ
      fun s ↦ P.domain_subset_closedImage (hγ s)
  -- The maps `t` form a functor, which agrees with the transport on every patch.
  let G : FundamentalGroupoid M ⥤ A :=
    { obj x := F.obj (op {x.as})
      map := t
      map_id x := by
        obtain ⟨P, hP⟩ := Patch.exists_domain_mem_nhds (E := E) x.as
        have hx := mem_of_mem_nhds hP
        -- The identity of `x` is the class of the constant path, which lies in `P`.
        rw [FundamentalGroupoid.id_eq_path_refl]
        refine (hpatch P (Path.refl x.as) fun _ ↦ hx).trans ?_
        exact Iso.inv_hom_id _
      map_comp := ht }
  have hG : G = chartTransport E F hF := by
    refine FundamentalGroupoid.functor_ext (U := Patch.domain (M := M) (E := E))
      Patch.exists_domain_mem_nhds
      fun P ↦ CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b g ↦ heq_of_eq ?_
    induction g using Path.Homotopic.Quotient.ind with | mk γ =>
    -- The image of `γ` in `M` is `γ.map continuous_subtype_val`, a path in the domain of `P`.
    exact (hpatch P (γ.map continuous_subtypeVal) fun s ↦ (γ s).property).trans
      (P.chartTransportMap_mk hF (γ.map continuous_subtypeVal) fun s ↦ (γ s).property).symm
  exact eq_of_heq (Functor.hcongr_hom hG f)

/-- **Transport-invariant families are represented on chart balls.** Let `F` take values in a
concrete category, let `t` be a family of maps `F {x} ⟶ F {y}` along path classes satisfying the
conclusion of `TauCeti.map_comp_chartTransportMap` along paths inside compact convex sets of
charts (for instance the transport `TauCeti.chartTransportMap`), let `V` be open, and let
`s x ∈ F {x}`, `x ∈ V`, be carried to each other by `t` along every path in `V`. Then every
`x ∈ V` is the centre of a closed ball `K` of its chart, with `K` in the target of the chart and
its image a neighbourhood of `x` inside `V`, such that some element of `F (φ.symm '' K)` restricts
to `s y` at every point `y` of the image. -/
theorem exists_map_eq_of_transport {FA : A → A → Type*} {CA : A → Type*}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
    (t : ∀ {x y : FundamentalGroupoid M}, (x ⟶ y) → (F.obj (op {x.as}) ⟶ F.obj (op {y.as})))
    (hchart : ∀ (φ : OpenPartialHomeomorph M E) {K : Set E}, Convex ℝ K → IsCompact K →
      K ⊆ φ.target → ∀ {x y : M} (γ : Path x y) (hγ : ∀ s, γ s ∈ φ.symm '' K),
        F.map (homOfLE (singleton_subset_iff.2 (γ.source ▸ hγ 0))).op ≫
            t (Path.Homotopic.Quotient.mk γ :
              FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
          F.map (homOfLE (singleton_subset_iff.2 (γ.target ▸ hγ 1))).op)
    {V : Set M} (hV : IsOpen V) {s : ∀ x : V, ToType (F.obj (op {x.val}))}
    (hs : ∀ {a b : M} (γ : Path a b) (hγ : ∀ τ, γ τ ∈ V),
      t (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)
        (s ⟨a, γ.source ▸ hγ 0⟩) = s ⟨b, γ.target ▸ hγ 1⟩)
    (x : V) :
    ∃ r > 0, closedBall (chartAt E (x : M) x) r ⊆ (chartAt E (x : M)).target ∧
      ∃ hKV : (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r ⊆ V,
      (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r ∈ 𝓝 (x : M) ∧
      ∃ β : ToType (F.obj (op ((chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r))),
        ∀ y (hy : y ∈ (chartAt E (x : M)).symm '' closedBall (chartAt E (x : M) x) r),
          F.map (homOfLE (singleton_subset_iff.2 hy)).op β = s ⟨y, hKV hy⟩ := by
  let φ := chartAt E (x : M)
  have hx : (x : M) ∈ φ.source := mem_chart_source E (x : M)
  obtain ⟨r, hr, hrt, hrV, hrn⟩ :=
    φ.exists_symm_image_closedBall_subset hx (hV.mem_nhds x.property)
  let K := closedBall (φ x) r
  have hxK : φ x ∈ K := mem_closedBall_self hr.le
  have hxS : (x : M) ∈ φ.symm '' K := ⟨φ x, hxK, φ.left_inv hx⟩
  -- The restriction to the centre is an isomorphism; lift `s x` through it.
  have hiso := hF φ (convex_closedBall _ _) (isCompact_closedBall _ _) hrt hx hxK
  let e := asIso (F.map (homOfLE (singleton_subset_iff.2 hxS)).op)
  refine ⟨r, hr, hrt, hrV, hrn, e.inv (s x), fun y hy ↦ ?_⟩
  -- Transport along a path from the centre inside the ball.
  have hpc : IsPathConnected (φ.symm '' K) :=
    ((convex_closedBall _ _).isPathConnected ⟨φ x, hxK⟩).image'
      (φ.symm.continuousOn.mono hrt)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ hxS y hy
  have h := ConcreteCategory.congr_hom
    (hchart φ (convex_closedBall _ _) (isCompact_closedBall _ _) hrt γ hγ) (e.inv (s x))
  rw [ConcreteCategory.comp_apply] at h
  rw [← h, ← hs γ fun τ ↦ hrV (hγ τ)]
  exact congrArg _ (e.inv_hom_id_apply (s x))

/-- **Restrictions of a global section are parallel.** The restrictions `F M ⟶ F {x}` to the points
of `M` are compatible with the transport along every path class. -/
@[reassoc (attr := simp)]
theorem map_univ_comp_chartTransportMap {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    F.map (homOfLE (subset_univ {x.as})).op ≫ chartTransportMap E F hF f =
      F.map (homOfLE (subset_univ {y.as})).op := by
  -- Along a path in the domain of a patch, compare through the closed image of the patch.
  have hpatch (P : Patch M E) {a b : M} (γ : Path a b) (hγ : ∀ s, γ s ∈ P.domain) :
      F.map (homOfLE (subset_univ {a})).op ≫
        chartTransportMap E F hF
          (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) =
        F.map (homOfLE (subset_univ {b})).op := by
    have ha : a ∈ P.domain := γ.source ▸ hγ 0
    rw [P.chartTransportMap_mk hF γ hγ,
      ← map_homOfLE_op_comp F (P.singleton_subset_closedImage ha) (subset_univ _),
      ← P.iso_hom hF ha, Category.assoc, Iso.hom_inv_id_assoc, Patch.iso_hom,
      map_homOfLE_op_comp]
  -- Compatibility is preserved by inverses and composites, and holds along paths inside the
  -- domains of patches, which generate everything.
  refine FundamentalGroupoid.hom_induction (U := Patch.domain (M := M) (E := E))
    Patch.exists_domain_mem_nhds
    (motive := fun c d f ↦ F.map (homOfLE (subset_univ {c.as})).op ≫
      chartTransportMap E F hF f = F.map (homOfLE (subset_univ {d.as})).op)
    ?_ ?_ (fun P _ _ γ hγ ↦ hpatch P γ hγ) f
  · intro c d f hf
    rw [← hf, Category.assoc, ← chartTransportMap_comp, Groupoid.comp_inv, chartTransportMap_id,
      Category.comp_id]
  · intro c d e f g hf hg
    rw [chartTransportMap_comp, ← Category.assoc, hf, hg]

end TauCeti
