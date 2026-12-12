/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
(`SSet.InfinityOperad.HomOver`). When every edge of `O^⊗` over an inert map is coCartesian, as for
the associative operad, the lax `O`-monoidal functors are the maps over `O^⊗` preserving the
`p`-coCartesian edges over inert maps (`SSet.InfinityOperad.HomOver.equivInert`), so that
`O`-monoidal functors are lax `O`-monoidal (`SSet.CoCartesianFunctor.toHomOver`).

## Main definitions

* `SSet.OperadicCoCartesianFibration q p`: the map `p : C^⊗ ⟶ O^⊗` is a coCartesian fibration of
  `∞`-operads over `q : O^⊗ ⟶ N(Fin_*)`.
* `SSet.InfinityOperad.HomOver q p p'`: maps of `∞`-operads over `O^⊗`, with their identities,
  composites and induced maps of fibres.
* `SSet.InfinityOperad.HomOver.equivInert`: if every edge of `O^⊗` over an inert map is coCartesian,
  these are the maps over `O^⊗` preserving the coCartesian edges over inert maps.
* `SSet.CoCartesianFunctor.toHomOver`: the lax `O`-monoidal functor underlying an `O`-monoidal one.

## Main results

* `SSet.symmetricMonoidal_iff_operadicCoCartesianFibration`: over the commutative `∞`-operad, these
  are the symmetric monoidal quasicategories.
* `SSet.OperadicCoCartesianFibration.of_isPullback`: stability under base change along maps of
  `∞`-operads.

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
every family of coCartesian lifts `y ⟶ cᵢ` of the inert projections `ρ i : ⟨n⟩ ⟶ ⟨1⟩`. It is meant
for an `∞`-operad `q`, over which every family of colors is the family of targets of such lifts. -/
class OperadicCoCartesianFibration (q : O ⟶ nerve FinPointed.{u}) (p : X ⟶ O) : Prop
    extends CoCartesianFibration p where
  isSegalAlong {n : FinPointed.{u}} {y : O _⦋0⦌} (L : InertProjectionLifts q n y) :
    IsSegalAlong p L.edge

/-- **Over the commutative `∞`-operad `N(Fin_*)`, coCartesian fibrations of `∞`-operads are the
symmetric monoidal quasicategories.** -/
theorem symmetricMonoidal_iff_operadicCoCartesianFibration (p : X ⟶ nerve FinPointed.{u}) :
    SymmetricMonoidal p ↔ OperadicCoCartesianFibration (𝟙 (nerve FinPointed.{u})) p := by
  refine ⟨fun h ↦ { isSegalAlong := fun {n y} L ↦ ?_ }, fun h ↦ { isSegal := ?_ }⟩
  · obtain rfl : y = n.vertex := L.app_eq
    exact ((isSegal_iff_isSegalAlong p).1 h.isSegal n).of_edge_eq fun i ↦ (L.map_edge i).symm
  · exact (isSegal_iff_isSegalAlong p).2 fun n ↦ h.isSegalAlong (y := n.vertex)
      { app_eq := rfl
        color := _
        edge i := nerve.edgeMk (FinPointed.ρ i)
        isCoCartesian _ := Edge.isCoCartesian_of_isIso _ _
        map_edge _ := rfl }

/-! ### Base change -/

namespace OperadicCoCartesianFibration

variable {q : O ⟶ nerve FinPointed.{u}} {q' : O' ⟶ nerve FinPointed.{u}}

/-- An isomorphism `p : C^⊗ ⟶ O^⊗` is a coCartesian fibration of `∞`-operads. For instance the
identity of `O^⊗` is the terminal `O`-monoidal quasicategory. -/
instance of_isIso (q : O ⟶ nerve FinPointed.{u}) (p : X ⟶ O) [IsIso p] :
    OperadicCoCartesianFibration q p where
  isSegalAlong _ := isSegalAlong_of_isIso _ _

/-- **CoCartesian fibrations of `∞`-operads are stable under base change along maps of
`∞`-operads**: for a map of `∞`-operads `F` from `q'` to `q`, an `O`-monoidal quasicategory pulls
back along `F` to an `O'`-monoidal one. -/
theorem of_isPullback (F : InfinityOperad.Hom q' q) {t : X' ⟶ X} {p' : X' ⟶ O'} {p : X ⟶ O}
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
    {t : X' ⟶ X} {p' : X' ⟶ O} (sq : IsPullback t p' p q) : OperadicCoCartesianFibration q p' :=
  have := (symmetricMonoidal_iff_operadicCoCartesianFibration p).1 inferInstance
  .of_isPullback (.toBase q) (t := t) (p := p) (by rwa [InfinityOperad.Hom.toBase_hom])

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

/-! ### Edges over inert maps -/

section

variable
  (hq : ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y), FinPointed.inert (e.map q).edge.hom → e.IsCoCartesian q)

include hq in
/-- Suppose that every edge of `O^⊗` over an inert map is coCartesian. Then a map of `∞`-operads
over `O^⊗` sends `p`-coCartesian edges over inert maps to `p'`-coCartesian edges. -/
lemma isCoCartesian_map_of_inert [InnerFibration p'] (F : HomOver q p p') {x y : X _⦋0⦌}
    (f : Edge x y) (hf : f.IsCoCartesian p)
    (hinert : FinPointed.inert (f.map (p ≫ q)).edge.hom) : (f.map F.hom).IsCoCartesian p' := by
  refine (F.isCoCartesian_map f (hf.comp (hq _ hinert)) hinert).of_comp (hq _ ?_)
  rwa [← F.hom_comp, Category.assoc] at hinert

/-- Suppose that every edge of `O^⊗` over an inert map is coCartesian. Then a map `C^⊗ ⟶ D^⊗` over
`O^⊗` sending `p`-coCartesian edges over inert maps to `p'`-coCartesian edges is a map of
`∞`-operads over `O^⊗`. -/
def ofInert [InnerFibration p] (f : X ⟶ Y) (hf : f ≫ p' = p)
    (H : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map f).IsCoCartesian p') :
    HomOver q p p' where
  hom := f
  hom_comp := hf
  isCoCartesian_map e he hinert :=
    (H e (he.of_comp (hq _ hinert)) hinert).comp (hq _ (by
      rwa [← hf, Category.assoc] at hinert))

@[simp]
lemma ofInert_hom [InnerFibration p] (f : X ⟶ Y) (hf : f ≫ p' = p)
    (H : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map f).IsCoCartesian p') :
    (ofInert hq f hf H).hom = f :=
  (rfl)

/-- **Lax `O`-monoidal functors are the maps over `O^⊗` preserving the coCartesian edges over inert
maps**, if every edge of `O^⊗` over an inert map is coCartesian. -/
def equivInert [InnerFibration p] [InnerFibration p'] :
    HomOver q p p' ≃ {f : {f : X ⟶ Y // f ≫ p' = p} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map f.val).IsCoCartesian p'} where
  toFun F := ⟨⟨F.hom, F.hom_comp⟩, fun _ _ e he hinert ↦
    F.isCoCartesian_map_of_inert hq e he hinert⟩
  invFun f := ofInert hq f.val.val f.val.property f.property
  left_inv _ := HomOver.ext (ofInert_hom hq _ _ _)
  right_inv f := Subtype.ext (Subtype.ext (ofInert_hom hq f.val.val f.val.property f.property))

/-- The preserving map of a map of `∞`-operads over `O^⊗` is its underlying map. -/
@[simp]
lemma equivInert_apply_val_val [InnerFibration p] [InnerFibration p'] (F : HomOver q p p') :
    dsimp% (equivInert hq F).val.val = F.hom :=
  (rfl)

/-- The map of `∞`-operads over `O^⊗` given by a map preserving the coCartesian edges over inert
maps has that underlying map. -/
@[simp]
lemma equivInert_symm_apply_hom [InnerFibration p] [InnerFibration p']
    (f : {f : {f : X ⟶ Y // f ≫ p' = p} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map f.val).IsCoCartesian p'}) :
    dsimp% ((equivInert hq).symm f).hom = f.val.val :=
  ofInert_hom hq f.val.val f.val.property f.property

end

end HomOver

end InfinityOperad

namespace CoCartesianFunctor

variable {q : O ⟶ nerve FinPointed.{u}} {p : X ⟶ O} {p' : Y ⟶ O} {p'' : Z ⟶ O}
  [InnerFibration p]
  (hq : ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y), FinPointed.inert (e.map q).edge.hom → e.IsCoCartesian q)

/-- An `O`-monoidal functor is lax `O`-monoidal: if every edge of `O^⊗` over an inert map is
coCartesian, a map over `O^⊗` preserving coCartesian edges is a map of `∞`-operads over `O^⊗`. -/
def toHomOver (F : CoCartesianFunctor p p') : InfinityOperad.HomOver q p p' :=
  .ofInert hq F.hom F.hom_comp fun _ _ e he _ ↦ F.isCoCartesian_map e he

@[simp]
lemma toHomOver_hom (F : CoCartesianFunctor p p') : (F.toHomOver hq).hom = F.hom :=
  (rfl)

@[simp]
lemma toHomOver_id : (CoCartesianFunctor.id p).toHomOver hq = .id q p :=
  InfinityOperad.HomOver.ext (by simp)

@[simp]
lemma toHomOver_comp [InnerFibration p'] (F : CoCartesianFunctor p p')
    (G : CoCartesianFunctor p' p'') :
    (F.comp G).toHomOver hq = (F.toHomOver hq).comp (G.toHomOver hq) :=
  InfinityOperad.HomOver.ext (by simp)

end CoCartesianFunctor

end SSet
