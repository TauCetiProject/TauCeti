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
import TauCeti.AlgebraicTopology.SimplicialSet.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Colimits
import Mathlib.CategoryTheory.Limits.Types.Pushouts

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
* `SSet.Edge.isEquivalence_of_forall_exists_map_pre`: an edge of `Fun(K, C)` is an equivalence as
  soon as its restrictions along maps covering the vertices of `K` are. The cases where `K` is a
  pushout, a colimit or a coproduct are `SSet.Edge.isEquivalence_of_isPushout`,
  `SSet.Edge.isEquivalence_of_isColimit` and `SSet.Edge.isEquivalence_of_isColimit_cofan`.
* `SSet.HomotopyCategory.nonempty_iso_mk_ihomSwapEquiv_iff`: maps `B ⟶ Fun(A, E)` are equivalent
  exactly when the corresponding maps `A ⟶ Fun(B, E)` are.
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

universe w v u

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

/-- **Equivalences of functors are detected on a cover.** Let `C` be a quasicategory and `K` a
simplicial set each of whose vertices lies in the image of a map `κ : L ⟶ K` such that `α`
restricts along `κ` to an equivalence of `Fun(L, C)`. Then the edge `α` of `Fun(K, C)` is an
equivalence. -/
theorem isEquivalence_of_forall_exists_map_pre {K C : SSet.{u}} [Quasicategory C]
    {F G : ((ihom K).obj C) _⦋0⦌} (α : Edge F G)
    (h : ∀ x : K _⦋0⦌, ∃ (L : SSet.{u}) (κ : L ⟶ K) (y : L _⦋0⦌), κ.app _ y = x ∧
      (α.map ((pre κ).app C)).IsEquivalence) : α.IsEquivalence := by
  rw [isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro x
  obtain ⟨L, κ, y, rfl, hκ⟩ := h x
  refine (isEquivalence_iff_of_edge_eq ?_).1 (hκ.map (evalAt y C))
  simp only [map_edge, ← NatTrans.comp_app_apply, pre_app_comp_evalAt]

/-- An edge of the function complex out of a pushout is an equivalence if both restrictions are. -/
lemma isEquivalence_of_isPushout [Quasicategory C] {X₀ X₁ X₂ X : SSet.{u}}
    {t : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X} {b : X₂ ⟶ X} (hX : IsPushout t l r b)
    {F G : ((ihom X).obj C) _⦋0⦌} (α : Edge F G)
    (h₁ : (α.map ((pre r).app C)).IsEquivalence) (h₂ : (α.map ((pre b).app C)).IsEquivalence) :
    α.IsEquivalence := by
  refine isEquivalence_of_forall_exists_map_pre α fun x ↦ ?_
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ := Limits.Types.eq_or_eq_of_isPushout (hX.app _) x
  · exact ⟨_, r, y, hy, h₁⟩
  · exact ⟨_, b, y, hy, h₂⟩

/-- An edge of the function complex out of a colimit is an equivalence if all restrictions are. -/
lemma isEquivalence_of_isColimit [Quasicategory C] {J : Type*} [Category* J] {K : J ⥤ SSet.{u}}
    {c : Cocone K} (hc : IsColimit c) {F G : ((ihom c.pt).obj C) _⦋0⦌} (α : Edge F G)
    (h : ∀ j, (α.map ((pre (c.ι.app j)).app C)).IsEquivalence) : α.IsEquivalence :=
  isEquivalence_of_forall_exists_map_pre α fun x ↦
    have ⟨j, y, hy⟩ := exists_ι_app_eq_of_isColimit hc x
    ⟨_, c.ι.app j, y, hy, h j⟩

/-- An edge of the function complex out of a coproduct is an equivalence if its restrictions to all
summands are. Here `C` may be any simplicial set, since inverses on the summands glue. -/
lemma isEquivalence_of_isColimit_cofan {ι : Type*} {K : ι → SSet.{u}} {c : Cofan K}
    (hc : IsColimit c) {F G : ((ihom c.pt).obj C) _⦋0⦌} (α : Edge F G)
    (h : ∀ j, (α.map ((pre (c.inj j)).app C)).IsEquivalence) : α.IsEquivalence := by
  obtain ⟨β, hβ⟩ := exists_map_pre_app_eq_of_cofan hc fun j ↦ (h j).invStruct.inv
  obtain ⟨s⟩ := nonempty_compStruct_of_cofan hc (e := α) (f := β) (g := .id F) fun j ↦ by
    rw [hβ j, map_id]
    exact ⟨(h j).invStruct.homInvId⟩
  obtain ⟨t⟩ := nonempty_compStruct_of_cofan hc (e := β) (f := α) (g := .id G) fun j ↦ by
    rw [hβ j, map_id]
    exact ⟨(h j).invStruct.invHomId⟩
  exact InvStruct.isEquivalence ⟨β, s, t⟩

end Edge

namespace HomotopyCategory

/-- Exchanging the exponent and the source preserves and reflects equivalence of maps: two maps
`B ⟶ Fun(A, E)` are equivalent exactly when the corresponding maps `A ⟶ Fun(B, E)` are. -/
lemma nonempty_iso_mk_ihomSwapEquiv_iff {A B E : SSet.{u}} (g g' : B ⟶ (ihom A).obj E) :
    Nonempty (mk ((ihomObj₀Equiv _ _).symm (ihomSwapEquiv A B E g)) ≅
      mk ((ihomObj₀Equiv _ _).symm (ihomSwapEquiv A B E g'))) ↔
    Nonempty (mk ((ihomObj₀Equiv _ _).symm g) ≅
      mk ((ihomObj₀Equiv _ _).symm g')) := by
  have key {A B : SSet.{u}} (g g' : B ⟶ (ihom A).obj E)
      (h : Nonempty (mk ((ihomObj₀Equiv _ _).symm g) ≅
        mk ((ihomObj₀Equiv _ _).symm g'))) :
      Nonempty (mk ((ihomObj₀Equiv _ _).symm (ihomSwapEquiv A B E g)) ≅
        mk ((ihomObj₀Equiv _ _).symm (ihomSwapEquiv A B E g'))) := by
    rw [← ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm, ← ihomCompIhomIso_hom_app_ihomObj₀Equiv_symm]
    exact h.map (mapHomotopyCategory ((ihomCompIhomIso A B).hom.app E)).mapIso
  refine ⟨fun h ↦ ?_, key g g'⟩
  have := key _ _ h
  rwa [← ihomSwapEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

/-- Isomorphic vertices of the indexing simplicial set give isomorphic evaluations of a
family of diagrams in the homotopy category of the diagram simplicial set. -/
lemma nonempty_iso_mk_evalAt_of_iso {K S C : SSet.{u}} (f : K ⟶ (ihom S).obj C)
    {s t : S _⦋0⦌} (i : mk s ≅ mk t) :
    Nonempty (mk ((ihomObj₀Equiv K C).symm (f ≫ evalAt s C)) ≅
      mk ((ihomObj₀Equiv K C).symm (f ≫ evalAt t C))) := by
  have hv (x : S _⦋0⦌) :
      (ihomSwapEquiv _ _ _ f).app _ x = (ihomObj₀Equiv K C).symm (f ≫ evalAt x C) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihomSwapEquiv_app]
  rw [← hv s, ← hv t]
  exact ⟨(mapHomotopyCategory (ihomSwapEquiv _ _ _ f)).mapIso i⟩

end HomotopyCategory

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

variable {A : Type (max u v)} [Category.{w} A] {C : Type (max u w)} [Category.{v} C] {F G : A ⥤ C}

/-- The form of `SSet.HomotopyCategory.nonempty_iso_mk_nerveMap_comp` for functors `F, G : A ⥤ C`
between categories in different universes, `CategoryTheory.nerveMapHetero`: if `F` and `G` are
joined by a zigzag of natural transformations, in either direction, whose components a map
`L : N C ⟶ X` to a quasicategory sends to equivalences, then `nerveMapHetero F ≫ L` and
`nerveMapHetero G ≫ L` are isomorphic in the homotopy category of the functor quasicategory
`Fun(N A, X)`. -/
theorem nonempty_iso_mk_nerveMapHetero_comp {X : SSet.{max u v w}} [Quasicategory X]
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
  let R (F G : AsSmall.{0} A ⥤ AsSmall.{0} C) : Prop :=
    ∃ θ : F ⟶ G, ∀ a, ((nerve.edgeMk (θ.app a)).map L').IsEquivalence
  have h' : Relation.EqvGen R (I F) (I G) := by
    refine Relation.eqvGen_le (r' := Function.onFun (Relation.EqvGen R) I) ?_ F G h
    rintro F G ⟨θ, hθ⟩
    refine .rel _ _ ⟨Functor.whiskerLeft _ (Functor.whiskerRight θ _), fun a ↦ ?_⟩
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hθ (AsSmall.down.obj a))
    exact (congrArg (L.app _) (nerve.edgeMk_map_asSmallZeroIso_hom_edge
      (AsSmall.up.map (θ.app (AsSmall.down.obj a))))).symm
  -- Precomposition with the isomorphism of the nerves of `A` and `AsSmall A` transports the result.
  obtain ⟨i⟩ := nonempty_iso_mk_nerveMap_comp h'
  have j := (mapHomotopyCategory ((pre (nerve.asSmallZeroIso A).inv).app X)).mapIso i
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm,
    pre_app_app_ihomObj₀Equiv_symm, ← hI, ← hI] at j
  exact ⟨j⟩

end Hetero

end SSet.HomotopyCategory
