/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation

/-!
# CoCartesian fibrations of `∞`-operads

Let `q : O^⊗ ⟶ N(Fin_*)` be an `∞`-operad. A coCartesian fibration of `∞`-operads over `q`, also
called an `O`-monoidal quasicategory, is a coCartesian fibration `p : C^⊗ ⟶ O^⊗` satisfying the
*Segal condition*: for every vertex `y` of `O^⊗` over `⟨n⟩` and every family of coCartesian lifts
`y ⟶ cᵢ` of the inert projections `ρ i : ⟨n⟩ ⟶ ⟨1⟩`, the associated functors of fibres together give
a categorical equivalence `C_y ⟶ ∏ᵢ C_{cᵢ}`. Thus `C^⊗` assigns a quasicategory `C_c` to each color
`c` of `O`, and to each multi-operation from `(c₁, …, cₙ)` to `c` a functor `∏ᵢ C_{cᵢ} ⟶ C_c`.

Lurie defines these fibrations by the condition that the composite `p ≫ q : C^⊗ ⟶ N(Fin_*)` is an
`∞`-operad, and proves that, for a coCartesian fibration `p` over an `∞`-operad, this condition is
equivalent to the Segal condition (*Higher Algebra*, Proposition 2.1.2.12). As for symmetric
monoidal quasicategories, we take the Segal condition as the definition; the equivalence is not
proved here. For `O^⊗ = N(Fin_*)` the definition gives the symmetric monoidal quasicategories
(`SSet.symmetricMonoidal_iff_operadicCoCartesianFibration`).

Such fibrations pull back along maps of `∞`-operads
(`SSet.OperadicCoCartesianFibration.of_isPullback`). In particular a symmetric monoidal
quasicategory pulls back to an `O`-monoidal one for every `∞`-operad `O`
(`SSet.SymmetricMonoidal.operadicCoCartesianFibration_of_isPullback`).

An `O`-monoidal functor is a map over `O^⊗` preserving coCartesian edges, that is a
`SSet.CoCartesianFunctor`. A lax `O`-monoidal functor is a map of `∞`-operads over `O^⊗`
(`SSet.InfinityOperad.HomOver`). These are the maps over `O^⊗` preserving `p`-coCartesian edges
whose images are inert in `O^⊗` (`SSet.InfinityOperad.HomOver.equivInert`). In particular,
`O`-monoidal functors are lax `O`-monoidal (`SSet.CoCartesianFunctor.toHomOver`).

## Main definitions

* `SSet.OperadicCoCartesianFibration q p`: the map `p : C^⊗ ⟶ O^⊗` is a coCartesian fibration of
  `∞`-operads over `q : O^⊗ ⟶ N(Fin_*)`.
* `SSet.InfinityOperad.HomOver q p p'`: maps of `∞`-operads over `O^⊗`, with their identities,
  composites and induced maps of fibres.
* `SSet.InfinityOperad.HomOver.equivHom`: over the commutative `∞`-operad these are the maps of
  `∞`-operads.
* `SSet.InfinityOperad.HomOver.equivInert`: these are the maps over `O^⊗` preserving the coCartesian
  edges over inert edges of `O^⊗`.
* `SSet.CoCartesianFunctor.toHomOver`: the lax `O`-monoidal functor underlying an `O`-monoidal one.

## Main results

* `SSet.symmetricMonoidal_iff_operadicCoCartesianFibration`: over the commutative `∞`-operad, these
  are the symmetric monoidal quasicategories.
* `SSet.operadicCoCartesianFibration_nerveMap_iff`: over the nerve of a category of operators, the
  Segal condition along chosen lifts of the inert projections at every object.
* `SSet.OperadicCoCartesianFibration.of_isPullback`: stability under base change along maps of
  `∞`-operads.
* `SSet.Edge.IsCoCartesian.map_of_comp_of_inert`: for a coCartesian fibration `p` over an inner
  fibration `q` with coCartesian lifts of inert maps, such as an `∞`-operad, a
  `(p ≫ q)`-coCartesian edge over an inert map has a `q`-coCartesian image.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.1.2.12, Definition 2.1.2.13, Definition 2.1.2.7 and
  Definition 2.1.3.7.
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace SSet

variable {O O' X X' Y Z : SSet.{u}}

/-- A coCartesian fibration of `∞`-operads `p : C^⊗ ⟶ O^⊗` over `q : O^⊗ ⟶ N(Fin_*)`, exhibiting
`C^⊗` as an `O`-monoidal quasicategory: a coCartesian fibration satisfying the Segal condition along
every family of coCartesian lifts `y ⟶ cᵢ` of the inert projections `ρ i : ⟨n⟩ ⟶ ⟨1⟩`. -/
class OperadicCoCartesianFibration (q : O ⟶ nerve FinPointed.{u}) [InfinityOperad q]
    (p : X ⟶ O) : Prop
    extends CoCartesianFibration p where
  isSegalAlong {n : FinPointed.{u}} {y : O _⦋0⦌} (L : InertProjectionLifts q n y) :
    IsSegalAlong p L.edge

/-- **Over the commutative `∞`-operad `N(Fin_*)`, coCartesian fibrations of `∞`-operads are the
symmetric monoidal quasicategories.** -/
theorem symmetricMonoidal_iff_operadicCoCartesianFibration (p : X ⟶ nerve FinPointed.{u}) :
    SymmetricMonoidal p ↔ OperadicCoCartesianFibration (𝟙 (nerve FinPointed.{u})) p := by
  refine ⟨fun h ↦ { isSegalAlong := fun {n y} L ↦ ?_ }, fun h ↦ { isSegal := ?_ }⟩
  · have hy := L.app_eq
    rw [NatTrans.id_app, ConcreteCategory.id_apply] at hy
    subst hy
    exact ((isSegal_iff_isSegalAlong p).1 h.isSegal n).of_edge_eq fun i ↦ (L.map_edge i).symm
  · exact (isSegal_iff_isSegalAlong p).2 fun n ↦ h.isSegalAlong (y := n.vertex)
      { app_eq := by rw [NatTrans.id_app, ConcreteCategory.id_apply]
        color := _
        edge i := nerve.edgeMk (FinPointed.ρ i)
        isCoCartesian _ := Edge.isCoCartesian_of_isIso _ _
        map_edge _ := congrArg Edge.edge (Edge.map_id_hom _) }

/-- **The Segal condition over the nerve of a category of operators.** Let `F : E ⥤ Fin_*` have an
`∞`-operad as its nerve, and choose at every object `a` of `E` morphisms `ρ a i : a ⟶ c a i` whose
edges are coCartesian lifts of the inert projections `ρ i` and are the only edges out of `a` over
them. Then a coCartesian fibration `p : C^⊗ ⟶ N(E)` is a coCartesian fibration of `∞`-operads
exactly when, at every object `a`, it satisfies the Segal condition along the edges of the
`ρ a i`. -/
theorem operadicCoCartesianFibration_nerveMap_iff {E : Type u} [SmallCategory E]
    (F : E ⥤ FinPointed.{u}) [InfinityOperad.{u} (nerveMap F)] (p : X ⟶ nerve E)
    [CoCartesianFibration p] {c : ∀ a : E, Fin (F.obj a).len → E} (ρ : ∀ a i, a ⟶ c a i)
    (isCoCartesian : ∀ a i, (nerve.edgeMk (ρ a i)).IsCoCartesian (nerveMap F))
    (map_edge : ∀ a i,
      ((nerve.edgeMk (ρ a i)).map (nerveMap F)).edge = (nerve.edgeMk (FinPointed.ρ i)).edge)
    (edge_eq : ∀ a i {x : (nerve E) _⦋0⦌} (e : Edge (nerveEquiv.symm a) x),
      (e.map (nerveMap F)).edge = (nerve.edgeMk (FinPointed.ρ i)).edge →
        e.edge = (nerve.edgeMk (ρ a i)).edge) :
    OperadicCoCartesianFibration.{u} (nerveMap F) p ↔
      ∀ a, IsSegalAlong p fun i ↦ nerve.edgeMk (ρ a i) := by
  refine ⟨fun h a ↦ ?_, fun h ↦ { isSegalAlong := fun {n y} L ↦ ?_ }⟩
  · exact h.isSegalAlong (n := F.obj a) (y := nerveEquiv.symm a)
      { app_eq := nerveMap_app_nerveEquiv_symm _ _
        color i := nerveEquiv.symm (c a i)
        edge i := nerve.edgeMk (ρ a i)
        isCoCartesian := isCoCartesian a
        map_edge := map_edge a }
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective y
    obtain rfl : F.obj a = n := nerveEquiv.symm.injective
      ((nerveMap_app_nerveEquiv_symm _ _).symm.trans L.app_eq)
    exact (h a).of_edge_eq fun i ↦ (edge_eq a i (L.edge i) (L.map_edge i)).symm

/-! ### Base change -/

namespace OperadicCoCartesianFibration

variable {q : O ⟶ nerve FinPointed.{u}} {q' : O' ⟶ nerve FinPointed.{u}}

/-- An isomorphism `p : C^⊗ ⟶ O^⊗` is a coCartesian fibration of `∞`-operads. For instance the
identity of `O^⊗` is the terminal `O`-monoidal quasicategory. -/
instance of_isIso (q : O ⟶ nerve FinPointed.{u}) [InfinityOperad q] (p : X ⟶ O) [IsIso p] :
    OperadicCoCartesianFibration q p where
  isSegalAlong _ := isSegalAlong_of_isIso _ _

/-- **CoCartesian fibrations of `∞`-operads are stable under base change along maps of
`∞`-operads**: for a map of `∞`-operads `F` from `q'` to `q`, an `O`-monoidal quasicategory pulls
back along `F` to an `O'`-monoidal one. -/
theorem of_isPullback [InfinityOperad q] [InfinityOperad q']
    (F : InfinityOperad.Hom q' q) {t : X' ⟶ X} {p' : X' ⟶ O'} {p : X ⟶ O}
    (sq : IsPullback t p' p F.hom) [h : OperadicCoCartesianFibration q p] :
    OperadicCoCartesianFibration q' p' :=
  { CoCartesianFibration.of_isPullback sq with
    isSegalAlong := fun L ↦
      have := CoCartesianFibration.of_isPullback sq
      .of_isPullback sq ((h.isSegalAlong (F.mapInertProjectionLifts L)).of_edge_eq fun i ↦
        F.mapInertProjectionLifts_edge L i) }

end OperadicCoCartesianFibration

/-- **A symmetric monoidal quasicategory restricts to an `O`-monoidal quasicategory** for every
`∞`-operad `q : O^⊗ ⟶ N(Fin_*)`, by base change along `q`. The fibre over a color of `O` is
identified with the underlying quasicategory by `SSet.fiber.isoOfIsPullback`. -/
theorem SymmetricMonoidal.operadicCoCartesianFibration_of_isPullback
    {p : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal p] {q : O ⟶ nerve FinPointed.{u}}
    [InfinityOperad q] {t : X' ⟶ X} {p' : X' ⟶ O} (sq : IsPullback t p' p q) :
    OperadicCoCartesianFibration q p' :=
  have := (symmetricMonoidal_iff_operadicCoCartesianFibration p).1 inferInstance
  .of_isPullback (.toBase q) (t := t) (p := p) (by rwa [InfinityOperad.Hom.toBase_hom])

/-! ### CoCartesian edges over inert maps -/

/-- Let `p : C^⊗ ⟶ O^⊗` be a coCartesian fibration and `q : O^⊗ ⟶ N(Fin_*)` an inner fibration with
coCartesian lifts of inert maps, such as an `∞`-operad or a coCartesian fibration. A
`(p ≫ q)`-coCartesian edge of `C^⊗` lying over an inert map of finite pointed sets has a
`q`-coCartesian image in `O^⊗`. -/
lemma Edge.IsCoCartesian.map_of_comp_of_inert {q : O ⟶ nerve FinPointed.{u}} {p : X ⟶ O}
    [CoCartesianFibration p] [InnerFibration q] [HasInertCoCartesianLifts q]
    {x y : X _⦋0⦌} {e : Edge x y}
    (he : e.IsCoCartesian (p ≫ q)) (hinert : FinPointed.inert (e.map (p ≫ q)).edge.hom) :
    (e.map p).IsCoCartesian q := by
  -- Lift the same edge first along `q` and then along `p`.
  obtain ⟨s, g, hg, hge⟩ := HasInertCoCartesianLifts.exists_isCoCartesian_lift_of_inert
    (p := q) ((e.map p).map q) (by rwa [← Edge.map_comp])
  obtain ⟨z, f, hf, hfg⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) g
  have hfe : (f.map (p ≫ q)).edge = (e.map (p ≫ q)).edge := calc
    _ = ((f.map p).map q).edge := (f.map_map_edge_of_comp_eq rfl).symm
    _ = (g.map q).edge := by rw [Edge.map_edge (f.map p) q, Edge.map_edge g q, hfg]
    _ = ((e.map p).map q).edge := hge
    _ = _ := e.map_map_edge_of_comp_eq rfl
  exact he.map_of_comp hf (hg.of_edge_eq hfg.symm) hfe

/-! ### Lax monoidal functors -/

namespace InfinityOperad

variable (q : O ⟶ nerve FinPointed.{u}) (p : X ⟶ O) (p' : Y ⟶ O) (p'' : Z ⟶ O)

/-- A map of `∞`-operads over `O^⊗` from `p : C^⊗ ⟶ O^⊗` to `p' : D^⊗ ⟶ O^⊗`, where
`q : O^⊗ ⟶ N(Fin_*)`: a map `C^⊗ ⟶ D^⊗` over `O^⊗` sending the `(p ≫ q)`-coCartesian edges lying
over inert maps to `(p' ≫ q)`-coCartesian edges. Between `O`-monoidal quasicategories, these are
the lax `O`-monoidal functors. -/
@[ext]
structure HomOver where
  /-- The underlying map `C^⊗ ⟶ D^⊗`. -/
  hom : X ⟶ Y
  hom_comp : hom ≫ p' = p
  isCoCartesian_map {x y : X _⦋0⦌} (f : Edge x y) (hf : f.IsCoCartesian (p ≫ q))
    (hinert : FinPointed.inert (f.map (p ≫ q)).edge.hom) : (f.map hom).IsCoCartesian (p' ≫ q)

attribute [reassoc (attr := simp)] HomOver.hom_comp

namespace HomOver

variable {q p p' p''}

/-- The underlying map of `∞`-operads, forgetting the maps to `O^⊗`. -/
def toOperadHom (F : HomOver q p p') : Hom (p ≫ q) (p' ≫ q) where
  hom := F.hom
  hom_comp := by simp
  isCoCartesian_map := F.isCoCartesian_map

@[simp]
lemma toOperadHom_hom (F : HomOver q p p') : F.toOperadHom.hom = F.hom :=
  (rfl)

/-- Over the commutative `∞`-operad, the identity of `N(Fin_*)`, the maps of `∞`-operads over it
are the maps of `∞`-operads. -/
def equivHom (r : X ⟶ nerve FinPointed.{u}) (r' : Y ⟶ nerve FinPointed.{u}) :
    HomOver (𝟙 _) r r' ≃ Hom r r' where
  toFun F := ⟨F.hom, F.hom_comp, F.isCoCartesian_map⟩
  invFun F := ⟨F.hom, F.hom_comp, F.isCoCartesian_map⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma equivHom_apply_hom {r : X ⟶ nerve FinPointed.{u}} {r' : Y ⟶ nerve FinPointed.{u}}
    (F : HomOver (𝟙 _) r r') : (equivHom r r' F).hom = F.hom :=
  (rfl)

@[simp]
lemma equivHom_symm_apply_hom {r : X ⟶ nerve FinPointed.{u}} {r' : Y ⟶ nerve FinPointed.{u}}
    (F : Hom r r') : ((equivHom r r').symm F).hom = F.hom :=
  (rfl)

variable (q p) in
/-- The identity map of `∞`-operads over `O^⊗`. -/
def id : HomOver q p p where
  hom := 𝟙 X
  hom_comp := Category.id_comp p
  isCoCartesian_map _ hf _ := hf.of_edge_eq (by simp)

@[simp]
lemma id_hom : (id q p).hom = 𝟙 X :=
  (rfl)

/-- The composite of two maps of `∞`-operads over `O^⊗`. -/
def comp (F : HomOver q p p') (G : HomOver q p' p'') : HomOver q p p'' where
  hom := F.hom ≫ G.hom
  hom_comp := by simp
  isCoCartesian_map f hf hinert :=
    ((F.toOperadHom.comp G.toOperadHom).isCoCartesian_map f hf hinert).of_edge_eq (by simp)

@[simp]
lemma comp_hom (F : HomOver q p p') (G : HomOver q p' p'') : (F.comp G).hom = F.hom ≫ G.hom :=
  (rfl)

@[simp]
lemma id_comp (F : HomOver q p p') : (id q p).comp F = F :=
  HomOver.ext (Category.id_comp _)

@[simp]
lemma comp_id (F : HomOver q p p') : F.comp (id q p') = F :=
  HomOver.ext (Category.comp_id _)

lemma comp_assoc {W : SSet.{u}} {s : W ⟶ O} (F : HomOver q p p') (G : HomOver q p' p'')
    (H : HomOver q p'' s) : (F.comp G).comp H = F.comp (G.comp H) :=
  HomOver.ext (Category.assoc _ _ _)

@[simp]
lemma toOperadHom_id : (id q p).toOperadHom = Hom.id (p ≫ q) :=
  Hom.ext (by simp)

@[simp]
lemma toOperadHom_comp (F : HomOver q p p') (G : HomOver q p' p'') :
    (F.comp G).toOperadHom = F.toOperadHom.comp G.toOperadHom :=
  Hom.ext (by simp)

/-- The map `C_b ⟶ D_b` of fibres over a vertex `b` of `O^⊗` induced by a map of `∞`-operads over
`O^⊗`. -/
abbrev fiberMap (F : HomOver q p p') (b : O _⦋0⦌) : (fiber p b : SSet) ⟶ (fiber p' b : SSet) :=
  fiber.map F.hom F.hom_comp b

/-- The identity induces the identity on fibres. -/
@[simp]
lemma id_fiberMap (b : O _⦋0⦌) : (id q p).fiberMap b = 𝟙 _ :=
  fiber.map_id _ _

/-- A composite induces the composite on fibres. -/
@[simp]
lemma comp_fiberMap (F : HomOver q p p') (G : HomOver q p' p'') (b : O _⦋0⦌) :
    (F.comp G).fiberMap b = F.fiberMap b ≫ G.fiberMap b :=
  fiber.map_comp _ _ _ _ _

/-! ### Edges over inert edges of the base -/

/-- A map of `∞`-operads over `O^⊗` sends `p`-coCartesian edges lying over inert edges of `O^⊗`
to `p'`-coCartesian edges. -/
lemma isCoCartesian_map_of_inert [InnerFibration p'] (F : HomOver q p p') {x y : X _⦋0⦌}
    (f : Edge x y) (hf : f.IsCoCartesian p) (hbase : (f.map p).IsCoCartesian q)
    (hinert : FinPointed.inert (f.map (p ≫ q)).edge.hom) : (f.map F.hom).IsCoCartesian p' :=
  (F.isCoCartesian_map f (hf.comp hbase) hinert).of_comp
    (hbase.of_edge_eq (f.map_map_edge_of_comp_eq F.hom_comp).symm)

/-- A map over `O^⊗` sending `p`-coCartesian edges over inert edges of `O^⊗` to `p'`-coCartesian
edges is a map of `∞`-operads over `O^⊗`. -/
def ofInert [CoCartesianFibration p] [InnerFibration q] [HasInertCoCartesianLifts q]
    (f : X ⟶ Y) (hf : f ≫ p' = p)
    (H : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p → (e.map p).IsCoCartesian q →
      FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map f).IsCoCartesian p') :
    HomOver q p p' where
  hom := f
  hom_comp := hf
  isCoCartesian_map e he hinert :=
    have hbase := he.map_of_comp_of_inert hinert
    (H e (he.of_comp hbase) hbase hinert).comp
      (hbase.of_edge_eq (e.map_map_edge_of_comp_eq hf).symm)

@[simp]
lemma ofInert_hom [CoCartesianFibration p] [InnerFibration q] [HasInertCoCartesianLifts q]
    (f : X ⟶ Y) (hf : f ≫ p' = p)
    (H : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p → (e.map p).IsCoCartesian q →
      FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map f).IsCoCartesian p') :
    (ofInert f hf H).hom = f :=
  (rfl)

/-- **Lax `O`-monoidal functors are the maps over `O^⊗` preserving the coCartesian edges over inert
edges of `O^⊗`.** -/
def equivInert [CoCartesianFibration p] [InnerFibration p'] [InnerFibration q]
    [HasInertCoCartesianLifts q] :
    HomOver q p p' ≃ {f : {f : X ⟶ Y // f ≫ p' = p} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p → (e.map p).IsCoCartesian q →
        FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map f.val).IsCoCartesian p'} where
  toFun F := ⟨⟨F.hom, F.hom_comp⟩, fun _ _ ↦ F.isCoCartesian_map_of_inert⟩
  invFun f := ofInert f.val.val f.val.property f.property
  left_inv _ := HomOver.ext (ofInert_hom _ _ _)
  right_inv f := Subtype.ext (Subtype.ext (ofInert_hom f.val.val f.val.property f.property))

/-- The preserving map of a map of `∞`-operads over `O^⊗` is its underlying map. -/
@[simp]
lemma equivInert_apply_val_val [CoCartesianFibration p] [InnerFibration p']
    [InnerFibration q] [HasInertCoCartesianLifts q] (F : HomOver q p p') :
    dsimp% (equivInert F).val.val = F.hom :=
  (rfl)

/-- The map of `∞`-operads over `O^⊗` given by a map preserving the coCartesian edges over inert
maps has that underlying map. -/
@[simp]
lemma equivInert_symm_apply_hom [CoCartesianFibration p] [InnerFibration p']
    [InnerFibration q] [HasInertCoCartesianLifts q]
    (f : {f : {f : X ⟶ Y // f ≫ p' = p} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p → (e.map p).IsCoCartesian q →
        FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map f.val).IsCoCartesian p'}) :
    dsimp% (equivInert.symm f).hom = f.val.val :=
  ofInert_hom f.val.val f.val.property f.property

end HomOver

end InfinityOperad

namespace CoCartesianFunctor

variable {q : O ⟶ nerve FinPointed.{u}} {p : X ⟶ O} {p' : Y ⟶ O} {p'' : Z ⟶ O}
  [CoCartesianFibration p] [InnerFibration q] [HasInertCoCartesianLifts q]

/-- An `O`-monoidal functor is lax `O`-monoidal. -/
def toHomOver (F : CoCartesianFunctor p p') : InfinityOperad.HomOver q p p' :=
  .ofInert F.hom F.hom_comp fun _ _ e he _ _ ↦ F.isCoCartesian_map e he

@[simp]
lemma toHomOver_hom (F : CoCartesianFunctor p p') : (F.toHomOver (q := q)).hom = F.hom :=
  (rfl)

@[simp]
lemma toHomOver_id : (CoCartesianFunctor.id p).toHomOver = .id q p :=
  InfinityOperad.HomOver.ext (by simp)

@[simp]
lemma toHomOver_comp [CoCartesianFibration p'] (F : CoCartesianFunctor p p')
    (G : CoCartesianFunctor p' p'') :
    (F.comp G).toHomOver (q := q) = F.toHomOver.comp G.toHomOver :=
  InfinityOperad.HomOver.ext (by simp)

end CoCartesianFunctor

end SSet
