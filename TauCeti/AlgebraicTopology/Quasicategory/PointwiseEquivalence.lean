/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.HeteroMap
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Equivalences in functor quasicategories are detected pointwise

Let `C` be a quasicategory and `K` a simplicial set. An edge `α : F ⟶ G` of the functor
quasicategory `Fun(K, C) = (ihom K).obj C` is a natural transformation between two maps `K ⟶ C`,
and its component at a vertex `x` of `K` is its image under evaluation at `x`
(`SSet.evalAt x C`). The main result of this file is that `α` is an equivalence of `Fun(K, C)`
exactly when all of its components are equivalences of `C`. This is the input for treating
natural transformations with invertible components as equivalences of functors, as needed for
mapping spaces of functor quasicategories and for the comparison of categorical equivalences with
fully faithful and essentially surjective maps. In particular, the edge of `Fun(N A, X)` induced
by a natural transformation of functors `A ⥤ B` and a map `N B ⟶ X` is an equivalence exactly when
the map sends the components of the natural transformation to equivalences. Hence functors joined
by a zigzag of such natural transformations induce equivalent maps `N A ⟶ X`.

The proof uses Joyal's characterization of equivalences by special outer horns
(`SSet.Edge.isEquivalence_iff_hornFilling_zero`): a horn `Λ[m + 2, 0] ⟶ Fun(K, C)` with initial
edge `α` is a family of horns of `C` parametrized by `K`, and the initial edge of the horn at `x`
is the component of `α` at `x`. Such families can be filled when every member has an invertible
initial edge, by the parametrized form of Joyal's theorem
(`SSet.Quasicategory.exists_lift_pre_horn_zero`).

## Main results

* `SSet.Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt`: an edge of `Fun(K, C)` is an
  equivalence exactly when its components at all vertices of `K` are.
* `CategoryTheory.NatTrans.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff`: the edge
  of `Fun(N A, X)` induced by a natural transformation `θ` and a map `L : N B ⟶ X` is an
  equivalence exactly when `L` sends every component of `θ` to an equivalence.
* `SSet.HomotopyCategory.nonempty_iso_mk_nerveMap_comp`: functors `F` and `G` joined by a zigzag of
  natural transformations whose components `L` sends to equivalences induce equivalent maps
  `nerveMap F ≫ L` and `nerveMap G ≫ L`.
* `SSet.HomotopyCategory.nonempty_iso_mk_nerveMapHetero_comp`: the same for functors between
  categories in different universes and their maps of nerves `CategoryTheory.nerveMapHetero`.

## References

* J. Lurie, *Kerodon*, Theorem 4.4.4.4.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002).
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

variable {C : SSet.{u}}

namespace Edge

/-- **Equivalences of functors are detected pointwise** (Kerodon Theorem 4.4.4.4). Let `C` be a
quasicategory and `K` a simplicial set. An edge `α` of the functor quasicategory `Fun(K, C)`, that
is a natural transformation between maps `K ⟶ C`, is an equivalence exactly when its component
at every vertex `x` of `K`, its image under evaluation at `x`, is an equivalence of `C`. -/
theorem isEquivalence_iff_forall_isEquivalence_map_evalAt [Quasicategory C] {K : SSet.{u}}
    {F G : ((ihom K).obj C) _⦋0⦌} (α : Edge F G) :
    α.IsEquivalence ↔ ∀ x : K _⦋0⦌, (α.map (evalAt x C)).IsEquivalence := by
  refine ⟨fun h x ↦ h.map _, fun h ↦ (isEquivalence_iff_hornFilling_zero α).2 fun m σ₀ hσ₀ ↦ ?_⟩
  -- The horn `σ₀` of `Fun(K, C)` is a family of horns of `C` parametrized by `K`; the horn at a
  -- vertex `x` is `σ₀` followed by evaluation at `x`, whose initial edge is `α` at `x`.
  let φ : K ⟶ (ihom (Λ[m + 2, 0] : SSet.{u})).obj C := ihomSwapEquiv _ _ _ σ₀
  obtain ⟨l, -, hl⟩ := Quasicategory.exists_lift_pre_horn_zero (initial.to K) (initial.to _) φ
    (initial.hom_ext _ _) fun x ↦ (isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
      (e' := α.map (evalAt x C)) (by
        rw [ihomObj₀Equiv_ihomSwapEquiv_app]; exact congrArg ((evalAt x C).app _) hσ₀)).2 (h x)
  exact ⟨ihomSwapEquiv _ _ _ l,
    (comp_ihomSwapEquiv_eq_of_comp_pre Λ[m + 2, 0].ι (g := σ₀) hl).symm⟩

end Edge

end SSet

namespace CategoryTheory.NatTrans

open SSet

variable {A B : Type u} [Category.{v} A] [Category.{v} B] {F G : A ⥤ B}

/-- The edge of the functor quasicategory `Fun(N A, X)` from `nerveMap F ≫ L` to `nerveMap G ≫ L`
induced by a natural transformation `θ : F ⟶ G` and a map `L : N B ⟶ X` to a quasicategory is an
equivalence exactly when `L` sends every component of `θ` to an equivalence of `X`. -/
theorem isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff (θ : F ⟶ G)
    {X : SSet.{max u v}} [Quasicategory X] (L : nerve B ⟶ X) :
    ((ihomEdgeEquiv _ _).symm (θ.nerveHomotopy.postcomp L)).IsEquivalence ↔
      ∀ a, ((nerve.edgeMk (θ.app a)).map L).IsEquivalence := by
  -- The component at a vertex `x` is the image under `L` of the vertical edge over `x`.
  have hx (x : (nerve A) _⦋0⦌) :
      (((ihomEdgeEquiv _ _).symm (θ.nerveHomotopy.postcomp L)).map (evalAt x X)).edge =
        L.app _ (θ.nerveHomotopy.h.app _ (verticalEdge x)) := by
    rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.postcomp_h, ← yonedaEquiv_lift_const_id]
    -- `yonedaEquiv_comp`, twice, which holds by `rfl`.
    rfl
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  refine (nerveEquiv.symm.forall_congr fun a ↦ Edge.isEquivalence_iff_of_edge_eq ?_).symm
  exact (Edge.map_edge _ _).trans
    ((congrArg (L.app _) (nerveHomotopy_h_app_verticalEdge θ a)).symm.trans (hx _).symm)

end CategoryTheory.NatTrans

namespace SSet.HomotopyCategory

variable {A B : Type u} [Category.{v} A] [Category.{v} B] {F G : A ⥤ B}

/-- Let `L : N B ⟶ X` be a map to a quasicategory. If the functors `F, G : A ⥤ B` are joined by a
zigzag of natural transformations, in either direction, whose components `L` sends to equivalences,
then `nerveMap F ≫ L` and `nerveMap G ≫ L` are isomorphic in the homotopy category of the functor
quasicategory `Fun(N A, X)`. -/
theorem nonempty_iso_mk_nerveMap_comp {X : SSet.{max u v}} [Quasicategory X] {L : nerve B ⟶ X}
    (h : Relation.EqvGen (fun F G : A ⥤ B ↦
      ∃ θ : F ⟶ G, ∀ a, ((nerve.edgeMk (θ.app a)).map L).IsEquivalence) F G) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (nerveMap F ≫ L)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (nerveMap G ≫ L))) := by
  induction h with
  | rel F G h =>
    obtain ⟨θ, hθ⟩ := h
    exact nonempty_iso_mk_iff.2
      ⟨_, (θ.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff L).2 hθ⟩
  | refl F => exact ⟨Iso.refl _⟩
  | symm F G _ ih => exact ih.map Iso.symm
  | trans F G H _ _ ih₁ ih₂ => exact ih₁.map2 Iso.trans ih₂

section Hetero

variable {A : Type (max u v)} [Category.{0} A] {C : Type u} [Category.{v} C] {F G : A ⥤ C}

/-- The form of `SSet.HomotopyCategory.nonempty_iso_mk_nerveMap_comp` for functors `F, G : A ⥤ C`
between categories in different universes, `CategoryTheory.nerveMapHetero`: if `F` and `G` are
joined by a zigzag of natural transformations, in either direction, whose components a map
`L : N C ⟶ X` to a quasicategory sends to equivalences, then `nerveMapHetero F ≫ L` and
`nerveMapHetero G ≫ L` are isomorphic in the homotopy category of the functor quasicategory
`Fun(N A, X)`. -/
theorem nonempty_iso_mk_nerveMapHetero_comp {X : SSet.{max u v}} [Quasicategory X]
    {L : nerve C ⟶ X}
    (h : Relation.EqvGen (fun F G : A ⥤ C ↦
      ∃ θ : F ⟶ G, ∀ a, ((nerve.edgeMk (θ.app a)).map L).IsEquivalence) F G) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (nerveMapHetero F ≫ L)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm (nerveMapHetero G ≫ L))) := by
  -- Move both categories to `AsSmall.{0}`, where they have the same universes.
  let I (F : A ⥤ C) : AsSmall.{0} A ⥤ AsSmall.{0} C := AsSmall.down ⋙ F ⋙ AsSmall.up
  let L' : nerve (AsSmall.{0} C) ⟶ X := (nerve.asSmallZeroIso C).hom ≫ L
  have hI (F : A ⥤ C) :
      nerveMapHetero F ≫ L = (nerve.asSmallZeroIso A).inv ≫ nerveMap (I F) ≫ L' := by
    rw [nerveMap_asSmall_comp_assoc, Iso.inv_hom_id_assoc]
  have h' : Relation.EqvGen (fun F G : AsSmall.{0} A ⥤ AsSmall.{0} C ↦
      ∃ θ : F ⟶ G, ∀ a, ((nerve.edgeMk (θ.app a)).map L').IsEquivalence) (I F) (I G) := by
    induction h with
    | rel F G h =>
      obtain ⟨θ, hθ⟩ := h
      refine .rel _ _ ⟨Functor.whiskerLeft _ (Functor.whiskerRight θ _), fun a ↦ ?_⟩
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hθ (AsSmall.down.obj a))
      exact (congrArg (L.app _) (nerve.edgeMk_map_asSmallZeroIso_hom_edge
        (AsSmall.up.map (θ.app (AsSmall.down.obj a))))).symm
    | refl F => exact .refl _
    | symm F G _ ih => exact ih.symm
    | trans F G H _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  -- Precomposition with the isomorphism of the nerves of `A` and `AsSmall A` transports the result.
  obtain ⟨i⟩ := nonempty_iso_mk_nerveMap_comp h'
  have j := (mapHomotopyCategory ((pre (nerve.asSmallZeroIso A).inv).app X)).mapIso i
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
    pre_app_app_ihomObj₀Equiv_symm, ← hI, ← hI] at j
  exact ⟨j⟩

end Hetero

end SSet.HomotopyCategory
