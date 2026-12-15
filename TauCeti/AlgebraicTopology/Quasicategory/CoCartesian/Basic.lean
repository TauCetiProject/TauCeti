/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Op
public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# CoCartesian edges and coCartesian fibrations

Let `p : X ⟶ S` be a map of simplicial sets. An edge `f : x ⟶ y` of `X` is `p`-coCartesian when
the reversed edge `y ⟶ x` of the opposite simplicial set `Xᵒᵖ` is Cartesian for the opposite map
`pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ` (`SSet.Edge.IsCartesian`). Since slices of `Xᵒᵖ` are the opposites of coslices
of `X` (`SSet.coslice.opSliceIso`), this says that the map of coslices
`X_{f/} ⟶ X_{x/} ×_{S_{p x/}} S_{p f/}` is a trivial fibration. A coCartesian fibration is an
inner fibration `p` along which every edge of `S` starting at the image of a vertex `x` of `X`
lifts to a `p`-coCartesian edge starting at `x`.

CoCartesian fibrations over `S` are the fibrations which straightening identifies with covariant
functors from `S` to `∞`-categories. For instance, symmetric monoidal quasicategories are
coCartesian fibrations over the nerve of the category of finite pointed sets. This file sets up
the definitions and their formal properties: stability under isomorphisms, base change and
composition, deduced from the corresponding properties of Cartesian edges.

An edge `e : s ⟶ t` of `S` acts on the fibers of a coCartesian fibration through the functors
associated to it: a map `F : X_s ⟶ X_t` of fibers is associated to `e` when it is the end of a
homotopy `X_s × Δ[1] ⟶ X` over `e`, starting at the inclusion of `X_s`, whose edges
`{x} × Δ[1]` are all `p`-coCartesian. Such a homotopy, with its end, is recorded by the structure
`SSet.CoCartesianTransport p e`.

## Main definitions

* `SSet.Edge.IsCoCartesian f p`: the edge `f` is `p`-coCartesian.
* `SSet.CoCartesianFibration p`: the inner fibration `p` admits coCartesian lifts of all edges
  with specified source.
* `SSet.CoCartesianTransport.piFunctor`: the map to the product of target fibres of a family
  of transports with a common source.
* `SSet.CoCartesianTransport p e`: a functor `X_s ⟶ X_t` of fibers associated to the edge
  `e : s ⟶ t`, with a coCartesian homotopy exhibiting it.
* `SSet.CoCartesianTransport.toHomotopy`: the homotopy underlying a coCartesian transport, whose
  components are coCartesian lifts of `e` (`SSet.CoCartesianTransport.isCoCartesian_component`,
  `SSet.CoCartesianTransport.component_map_edge`).

## Main results

* `SSet.Edge.isCoCartesian_of_isIso`: every edge is coCartesian along an isomorphism.
* `SSet.Edge.IsCoCartesian.of_isPullback`: in a pullback square, an edge is coCartesian along the
  pulled-back map when its image is coCartesian along the original one.
* `SSet.Edge.IsCoCartesian.comp`: if `f` is `p`-coCartesian and `p f` is `r`-coCartesian, then
  `f` is `p ≫ r`-coCartesian.
* `SSet.CoCartesianFibration.of_isPullback`, `SSet.CoCartesianFibration.comp`: coCartesian
  fibrations are stable under base change and composition, and isomorphisms are coCartesian
  fibrations.

## References

* J. Lurie, *Higher Topos Theory*, Remark 2.4.1.9 and Definition 2.4.2.1 (the dual notions),
  and §2.4.1 for the functors associated to an edge.
-/
public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u v

namespace SSet

namespace Edge

variable {X S : SSet.{u}} {x y : X _⦋0⦌}

/-- An edge `f : x ⟶ y` of `X` is `p`-coCartesian for `p : X ⟶ S` if the reversed edge
`y ⟶ x` of `Xᵒᵖ` is Cartesian for `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ`, that is, if the map of coslices
`X_{f/} ⟶ X_{x/} ×_{S_{p x/}} S_{p f/}` is a trivial fibration. -/
def IsCoCartesian (f : Edge x y) (p : X ⟶ S) : Prop :=
  (opEquiv f).IsCartesian (opFunctor.map p)

/-- An edge is `p`-coCartesian exactly when the reversed edge of the opposite simplicial set is
Cartesian for the opposite of `p`. -/
lemma isCoCartesian_iff_isCartesian_opEquiv (f : Edge x y) (p : X ⟶ S) :
    f.IsCoCartesian p ↔ (opEquiv f).IsCartesian (opFunctor.map p) :=
  Iff.rfl

/-- An edge is Cartesian exactly when its reversal is coCartesian over the opposite base. -/
lemma isCartesian_iff_isCoCartesian_opEquiv (f : Edge x y) (p : X ⟶ S) :
    f.IsCartesian p ↔ (opEquiv f).IsCoCartesian (opFunctor.map p) := by
  let i : X ≅ X.op.op := opFunctorCompOpFunctorIso.symm.app X
  let j : S ≅ S.op.op := opFunctorCompOpFunctorIso.symm.app S
  have sq : CommSq i.hom p (opFunctor.map (opFunctor.map p)) j.hom :=
    ⟨(opFunctorCompOpFunctorIso.inv.naturality p).symm⟩
  have he : (opEquiv (opEquiv f)).edge = (f.map i.hom).edge := by
    rw [map_edge, opEquiv_edge, opEquiv_edge]
    exact (opFunctorCompOpFunctorIso_inv_app_app_hom_apply X _ f.edge).symm
  rw [isCoCartesian_iff_isCartesian_opEquiv, ← isCartesian_map_iff_of_iso sq f]
  exact ⟨fun h ↦ h.of_edge_eq he.symm, fun h ↦ h.of_edge_eq he⟩

/-- Being `p`-coCartesian only depends on the underlying `1`-simplex of an edge. -/
lemma IsCoCartesian.of_edge_eq {x' y' : X _⦋0⦌} {f : Edge x y} {f' : Edge x' y'} {p : X ⟶ S}
    (hf : f.IsCoCartesian p) (h : f.edge = f'.edge) : f'.IsCoCartesian p :=
  IsCartesian.of_edge_eq hf (by simp [h])

/-- Reversing an edge of `Xᵒᵖ` gives a `p`-coCartesian edge exactly when the original edge is
Cartesian for the opposite of `p`. -/
lemma isCoCartesian_opEquiv_symm_iff
    (f : X.op.Edge (X.opObjEquiv.symm y) (X.opObjEquiv.symm x)) (p : X ⟶ S) :
    (opEquiv.symm f).IsCoCartesian p ↔ f.IsCartesian (opFunctor.map p) := by
  rw [isCoCartesian_iff_isCartesian_opEquiv, Equiv.apply_symm_apply]

/-- Every edge is coCartesian along an isomorphism. -/
lemma isCoCartesian_of_isIso (f : Edge x y) (p : X ⟶ S) [IsIso p] : f.IsCoCartesian p :=
  isCartesian_of_isIso _ _

/-- CoCartesian edges are stable under base change: given a pullback square with sides
`t : X' ⟶ X`, `p' : X' ⟶ S'`, `p : X ⟶ S` and `b : S' ⟶ S`, an edge of `X'` is `p'`-coCartesian
when its image in `X` is `p`-coCartesian. -/
lemma IsCoCartesian.of_isPullback {X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S}
    {b : S' ⟶ S} (sq : IsPullback t p' p b) {x' y' : X' _⦋0⦌} {f : Edge x' y'}
    (hf : (f.map t).IsCoCartesian p) : f.IsCoCartesian p' :=
  IsCartesian.of_isPullback (sq.map opFunctor) (IsCartesian.of_edge_eq hf (opEquiv_map_edge f t))

/-- If `f` is `p`-coCartesian and its image `p f` is `r`-coCartesian, then `f` is
`p ≫ r`-coCartesian. -/
lemma IsCoCartesian.comp {Z : SSet.{u}} {f : Edge x y} {p : X ⟶ S} {r : S ⟶ Z}
    (hf : f.IsCoCartesian p) (hpf : (f.map p).IsCoCartesian r) : f.IsCoCartesian (p ≫ r) := by
  rw [IsCoCartesian, Functor.map_comp]
  exact IsCartesian.comp hf (IsCartesian.of_edge_eq hpf (opEquiv_map_edge f p))

end Edge

/-- A map `p : X ⟶ S` is a coCartesian fibration if it is an inner fibration and every edge
`e : p x ⟶ t` of `S` starting at the image of a vertex `x` of `X` lifts to a `p`-coCartesian edge
`f : x ⟶ y` with `p f = e`. -/
class CoCartesianFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop extends InnerFibration p where
  exists_isCoCartesian_lift {x : X _⦋0⦌} {t : S _⦋0⦌} (e : Edge (p.app _ x) t) :
    ∃ (y : X _⦋0⦌) (f : Edge x y), f.IsCoCartesian p ∧ (f.map p).edge = e.edge

/-- The opposite of a map is a Cartesian fibration if and only if the map is a
coCartesian fibration. -/
theorem cartesianFibration_opFunctor_map_iff {X S : SSet.{u}} (p : X ⟶ S) :
    CartesianFibration (opFunctor.map p) ↔ CoCartesianFibration p := by
  constructor
  · intro hp
    have := (innerFibration_opFunctor_map_iff p).1 hp.toInnerFibration
    refine { exists_isCoCartesian_lift := fun {x t} e ↦ ?_ }
    obtain ⟨y, f, hf, h⟩ := CartesianFibration.exists_isCartesian_lift
      (p := opFunctor.map p) (y := X.opObjEquiv.symm x) (Edge.opEquiv e)
    -- At the endpoints `opObjEquiv` is the identity on the underlying vertices, so
    -- `X.opObjEquiv.symm (X.opObjEquiv y)` reduces to `y` in the type of `f`.
    refine ⟨X.opObjEquiv y, Edge.opEquiv.symm f, ?_, ?_⟩
    · exact (Edge.isCoCartesian_opEquiv_symm_iff (x := x) (y := X.opObjEquiv y) f p).2 hf
    · rw [Edge.map_edge, opFunctor_map] at h
      rw [Edge.map_edge]
      refine (congrArg (p.app _) (Edge.opEquiv_symm_edge _)).trans ?_
      exact S.opObjEquiv.symm.injective (h.trans (Edge.opEquiv_edge e))
  · intro hp
    refine { exists_isCartesian_lift := fun {y s} e ↦ ?_ }
    -- The endpoints of `e` reduce to those of the reversal since `opFunctor.map`
    -- acts by the original map on underlying vertices and `opObjEquiv` is the identity.
    obtain ⟨x, f, hf, h⟩ := CoCartesianFibration.exists_isCoCartesian_lift
      (p := p) (x := X.opObjEquiv y) (t := S.opObjEquiv s) (Edge.opEquiv.symm e)
    refine ⟨_, Edge.opEquiv f, (Edge.isCoCartesian_iff_isCartesian_opEquiv f p).1 hf, ?_⟩
    refine (Edge.opEquiv_map_edge f p).symm.trans ?_
    rw [Edge.opEquiv_edge, h]
    exact (Equiv.symm_apply_eq _).2 (Edge.opEquiv_symm_edge _)

namespace CoCartesianFibration

variable {X S : SSet.{u}}

/-- An isomorphism is a coCartesian fibration. -/
instance of_isIso (p : X ⟶ S) [IsIso p] : CoCartesianFibration p where
  mem := innerFibrations.of_isIso p
  exists_isCoCartesian_lift {x t} e :=
    ⟨_, Edge.mk ((inv p).app _ e.edge)
      (by rw [← δ_naturality_apply, e.src_eq]; simp) rfl,
      Edge.isCoCartesian_of_isIso _ _, by simp⟩

/-- CoCartesian fibrations are stable under base change: in a pullback square with sides
`t : X' ⟶ X`, `p' : X' ⟶ S'`, `p : X ⟶ S` and `b : S' ⟶ S`, the map `p'` is a coCartesian
fibration when `p` is. A coCartesian lift of an edge `e` of `S'` is assembled from `e` and a
coCartesian lift of its image in `S`. -/
lemma of_isPullback {X' S' : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S}
    (sq : IsPullback t p' p b) [CoCartesianFibration p] : CoCartesianFibration p' where
  toInnerFibration := InnerFibration.of_isPullback sq
  exists_isCoCartesian_lift {x' t'} e' := by
    have hx : b.app _ (p'.app _ x') = p.app _ (t.app _ x') := by
      simpa using (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x').symm
    obtain ⟨y, f, hf, hfe⟩ := exists_isCoCartesian_lift (p := p) (x := t.app _ x')
      (Edge.mk (b.app _ e'.edge) (by rw [← δ_naturality_apply, e'.src_eq, hx])
        (by rw [← δ_naturality_apply, e'.tgt_eq]))
    simp only [Edge.map_edge, Edge.mk_edge] at hfe
    -- The lift in `X'` of the edge `f` of `X` and the edge `e'` of `S'`.
    let φ : Δ[1] ⟶ X' := sq.lift (yonedaEquiv.symm f.edge) (yonedaEquiv.symm e'.edge)
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hfe])
    have hsrc : X'.δ 1 (yonedaEquiv φ) = x' := by
      apply yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq,
          yonedaEquiv_symm_comp]
      · rw [Category.assoc, sq.lift_snd, stdSimplex.δ_comp_yonedaEquiv_symm, e'.src_eq,
          yonedaEquiv_symm_comp]
    refine ⟨_, Edge.mk (yonedaEquiv φ) hsrc rfl, Edge.IsCoCartesian.of_isPullback sq
      (hf.of_edge_eq ?_), ?_⟩
    · simp only [Edge.map_edge, Edge.mk_edge]
      rw [← yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
    · simp only [Edge.map_edge, Edge.mk_edge]
      rw [← yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]

/-- A composite of coCartesian fibrations is a coCartesian fibration: lift an edge first along
`r` and then along `p`. -/
instance comp {Z : SSet.{u}} (p : X ⟶ S) (r : S ⟶ Z) [CoCartesianFibration p]
    [CoCartesianFibration r] : CoCartesianFibration (p ≫ r) where
  mem := innerFibrations.comp_mem _ _ (mem_innerFibrations p) (mem_innerFibrations r)
  exists_isCoCartesian_lift {x z} e := by
    obtain ⟨s, g, hg, hge⟩ := exists_isCoCartesian_lift (p := r) (x := p.app _ x)
      (Edge.mk e.edge (by rw [e.src_eq]; simp) e.tgt_eq)
    obtain ⟨y, f, hf, hfe⟩ := exists_isCoCartesian_lift (p := p) (x := x) g
    refine ⟨y, f, hf.comp (hg.of_edge_eq hfe.symm), ?_⟩
    simp only [Edge.map_edge, Edge.mk_edge] at hge hfe ⊢
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hfe, hge]

end CoCartesianFibration

/-- Reversing a Cartesian fibration gives a coCartesian fibration. -/
instance CartesianFibration.op {X S : SSet.{u}} (p : X ⟶ S) [CartesianFibration p] :
    CoCartesianFibration (opFunctor.map p) where
  exists_isCoCartesian_lift {y t} e := by
    let e' : Edge (S.opObjEquiv t) (p.app _ (X.opObjEquiv y)) := Edge.opEquiv.symm e
    obtain ⟨x, f, hf, h⟩ := CartesianFibration.exists_isCartesian_lift (p := p) e'
    refine ⟨_, Edge.opEquiv f, (Edge.isCartesian_iff_isCoCartesian_opEquiv f p).1 hf, ?_⟩
    refine (Edge.opEquiv_map_edge f p).symm.trans ?_
    rw [Edge.opEquiv_edge, h]
    exact Edge.opObjEquiv_symm_opEquiv_symm_edge e

/-- Reversing a coCartesian fibration gives a Cartesian fibration. -/
instance CoCartesianFibration.op {X S : SSet.{u}} (p : X ⟶ S) [CoCartesianFibration p] :
    CartesianFibration (opFunctor.map p) where
  exists_isCartesian_lift {y t} e := by
    let e' : Edge (p.app _ (X.opObjEquiv y)) (S.opObjEquiv t) := Edge.opEquiv.symm e
    obtain ⟨x, f, hf, h⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) e'
    refine ⟨_, Edge.opEquiv f, (Edge.isCoCartesian_iff_isCartesian_opEquiv f p).1 hf, ?_⟩
    refine (Edge.opEquiv_map_edge f p).symm.trans ?_
    rw [Edge.opEquiv_edge, h]
    exact Edge.opObjEquiv_symm_opEquiv_symm_edge e

/-- A coCartesian transport of the fibers of `p : X ⟶ S` along an edge `e : s ⟶ t` of `S`: a
map of fibers `X_s ⟶ X_t` together with a homotopy `X_s × Δ[1] ⟶ X` lying over `e`, from the
inclusion of the fiber `X_s` to this map, whose edge `{x} × Δ[1]` is `p`-coCartesian for every
vertex `x` of `X_s`. The map of fibers is then a functor *associated to* `e`. -/
structure CoCartesianTransport {X S : SSet.{u}} (p : X ⟶ S) {s t : S _⦋0⦌} (e : Edge s t) where
  /-- The functor `X_s ⟶ X_t` of fibers associated to the edge `e`. -/
  functor : (fiber p s : SSet) ⟶ (fiber p t : SSet)
  /-- The homotopy from the inclusion of the fiber `X_s` to `functor`. -/
  homotopy : (fiber p s : SSet) ⊗ Δ[1] ⟶ X
  ι₀_homotopy : ι₀ ≫ homotopy = (fiber p s).ι
  ι₁_homotopy : ι₁ ≫ homotopy = functor ≫ (fiber p t).ι
  homotopy_comp : homotopy ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge
  /-- The edges `{x} × Δ[1]` of the homotopy are `p`-coCartesian. -/
  isCoCartesian (x : (fiber p s : SSet) _⦋0⦌) :
    (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ homotopy))).IsCoCartesian p

namespace CoCartesianTransport

attribute [reassoc (attr := simp)] ι₀_homotopy ι₁_homotopy homotopy_comp

variable {X S : SSet.{u}}

/-- CoCartesian transports agree when their homotopies agree: their functors are determined
by the final endpoint of the homotopy. -/
@[ext]
lemma ext {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t} {T U : CoCartesianTransport p e}
    (h : T.homotopy = U.homotopy) : T = U := by
  have hf : T.functor = U.functor := by
    rw [← cancel_mono (fiber p t).ι, ← T.ι₁_homotopy, ← U.ι₁_homotopy, h]
  cases T
  cases U
  congr

/-- Reindex a chosen transport along an equality of base edges, retaining its functor
and homotopy. -/
def ofEdgeEq {p : X ⟶ S} {s t : S _⦋0⦌} {e e' : Edge s t}
    (T : CoCartesianTransport p e) (h : e = e') : CoCartesianTransport p e' where
  functor := T.functor
  homotopy := T.homotopy
  ι₀_homotopy := T.ι₀_homotopy
  ι₁_homotopy := T.ι₁_homotopy
  homotopy_comp := by rw [← h]; exact T.homotopy_comp
  isCoCartesian := T.isCoCartesian

@[simp]
lemma ofEdgeEq_functor {p : X ⟶ S} {s t : S _⦋0⦌} {e e' : Edge s t}
    (T : CoCartesianTransport p e) (h : e = e') :
    (T.ofEdgeEq h).functor = T.functor := (rfl)

@[simp]
lemma ofEdgeEq_homotopy {p : X ⟶ S} {s t : S _⦋0⦌} {e e' : Edge s t}
    (T : CoCartesianTransport p e) (h : e = e') :
    (T.ofEdgeEq h).homotopy = T.homotopy := (rfl)

@[simp]
lemma ofEdgeEq_rfl {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport p e) :
    T.ofEdgeEq rfl = T :=
  ext rfl

@[simp]
lemma ofEdgeEq_ofEdgeEq {p : X ⟶ S} {s t : S _⦋0⦌} {e e' e'' : Edge s t}
    (T : CoCartesianTransport p e) (h : e = e') (k : e' = e'') :
    (T.ofEdgeEq h).ofEdgeEq k = T.ofEdgeEq (h.trans k) :=
  ext rfl

/-- The map to the product of target fibres defined by a family of chosen transports with
a common source, whenever that product exists. -/
noncomputable def piFunctor {ι : Type v} {s : S _⦋0⦌} {r : ι → S _⦋0⦌}
    {e : ∀ i, Edge s (r i)} (T : ∀ i, CoCartesianTransport p (e i))
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] :
    (fiber p s : SSet) ⟶ ∏ᶜ fun i ↦ (fiber p (r i) : SSet) :=
  Pi.lift fun i ↦ (T i).functor

@[reassoc (attr := simp)]
lemma piFunctor_π {ι : Type v} {s : S _⦋0⦌} {r : ι → S _⦋0⦌}
    {e : ∀ i, Edge s (r i)} (T : ∀ i, CoCartesianTransport p (e i))
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] (i : ι) :
    piFunctor T ≫ Pi.π _ i = (T i).functor := by
  simp [piFunctor]

/-- Reindexing a family of transports along equalities of base edges does not change its map to
the product of target fibres. -/
@[simp]
lemma piFunctor_ofEdgeEq {ι : Type v} {s : S _⦋0⦌} {r : ι → S _⦋0⦌}
    {e e' : ∀ i, Edge s (r i)} (T : ∀ i, CoCartesianTransport p (e i)) (h : ∀ i, e i = e' i)
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] :
    piFunctor (fun i ↦ (T i).ofEdgeEq (h i)) = piFunctor T :=
  Pi.hom_ext _ _ fun i ↦ by simp

/-- Along an isomorphism `p`, every edge `e` of the base has a coCartesian transport: the
fibers are terminal, and the homotopy is `e` lifted along the inverse of `p`. -/
noncomputable def ofIsIso (p : X ⟶ S) [IsIso p] {s t : S _⦋0⦌} (e : Edge s t) :
    CoCartesianTransport p e where
  functor := (fiber.isTerminalOfIsIso p t).from _
  homotopy := snd _ _ ≫ yonedaEquiv.symm e.edge ≫ inv p
  ι₀_homotopy := by
    rw [← cancel_mono p]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [ι₀_snd_assoc, const_comp, Edge.yonedaEquiv_symm_edge_app_zero, fiber.ι_comp]
  ι₁_homotopy := by
    rw [← cancel_mono p]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [ι₁_snd_assoc, const_comp, Edge.yonedaEquiv_symm_edge_app_one, fiber.ι_comp,
      comp_const]
  homotopy_comp := by simp
  isCoCartesian _ := Edge.isCoCartesian_of_isIso _ _

section toHomotopy

variable {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport p e)

/-- The homotopy from the inclusion of the fiber `X_s` to the transport functor `X_s ⟶ X_t`
underlying a coCartesian transport. -/
noncomputable def toHomotopy : SSet.Homotopy (fiber p s).ι (T.functor ≫ (fiber p t).ι) :=
  .mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy

/-- The map underlying the homotopy of a transport. -/
@[simp]
lemma toHomotopy_h : T.toHomotopy.h = T.homotopy :=
  Homotopy.mk'_h ..

/-- The component at `a` of the homotopy of a transport is its restriction to `{a} × Δ[1]`. -/
lemma component_toHomotopy_edge (a : (fiber p s : SSet) _⦋0⦌) :
    (T.toHomotopy.component a).edge =
      yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ T.homotopy) := by
  rw [Homotopy.component_edge, yonedaEquiv_comp]
  exact congrArg (T.homotopy.app _) (Prod.ext
    ((verticalEdge_fst a).trans (yonedaEquiv_const_one a).symm)
      ((verticalEdge_snd a).trans stdSimplex.edge_one_zero_one))

/-- The components of the homotopy of a transport are coCartesian. -/
lemma isCoCartesian_component (a : (fiber p s : SSet) _⦋0⦌) :
    (T.toHomotopy.component a).IsCoCartesian p :=
  (T.isCoCartesian a).of_edge_eq ((Edge.mk'_edge _).trans (T.component_toHomotopy_edge a).symm)

/-- The components of the homotopy of a transport along `e` lie over `e`. -/
lemma component_map_edge (a : (fiber p s : SSet) _⦋0⦌) :
    ((T.toHomotopy.component a).map p).edge = e.edge := by
  rw [Edge.map_edge, component_toHomotopy_edge, ← yonedaEquiv_comp, Category.assoc, homotopy_comp,
    lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

end toHomotopy

end CoCartesianTransport

end SSet
