/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.LiftCone
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Units of adjunctions as universal arrows

We apply the comparison on cone spaces to the canonical cone of a comma quasicategory.
Reassociating a join turns the lift into a cone on the identity diagram with the specified
unit as its apex. The ordinary adjunction on homotopy categories forces every endomorphism
of this apex to be an equivalence. The contraction criterion then gives initiality in
the quasicategory itself.
-/

public section

open CategoryTheory Simplicial

universe u

namespace SSet

namespace slice

variable {K C : SSet.{u}} {p : K ⟶ C} {a b : (slice p) _⦋0⦌}

private noncomputable def extend (l : Edge a b) : join Δ[0] (join Δ[0] K) ⟶ C :=
  (join.associator _ _ _).inv ≫ join.map (join.stdSimplexIso 0 0).hom (𝟙 K) ≫
    (objEquiv l.edge).val

private lemma extend_inr (l : Edge a b) : join.inr _ _ ≫ extend l = (objEquiv b).val := by
  rw [extend, join.inr_associator_inv_assoc, ← join.map_comp_assoc,
    join.inr_comp_stdSimplexIso_zero_zero_hom, Category.id_comp]
  conv => rhs; rw [← l.tgt_eq]
  exact (objEquiv_map_coe _ _).symm

private lemma extend_map_inr (l : Edge a b) :
    join.map (𝟙 _) (join.inr _ _) ≫ extend l = (objEquiv a).val := by
  rw [extend, ← join.map_inl_id_associator_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← join.map_comp_assoc, join.inl_comp_stdSimplexIso_zero_zero_hom,
    Category.id_comp]
  conv => rhs; rw [← l.src_eq]
  exact (objEquiv_map_coe _ _).symm

private lemma extend_inl (l : Edge a b) : join.inl _ _ ≫ extend l = const ((π p).app _ a) := by
  rw [← Category.id_comp (join.inl Δ[0] (join Δ[0] K) ≫ _),
    ← join.inl_map_assoc (𝟙 (Δ[0] : SSet)) (join.inr Δ[0] K) (extend l),
    extend_map_inr, π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private lemma extend_map_inl (l : Edge a b) :
    (join.stdSimplexIso 0 0).inv ≫ join.map (𝟙 _) (join.inl _ _) ≫ extend l =
      yonedaEquiv.symm ((π p).app _ l.edge) := by
  rw [extend, ← join.inl_associator_hom, Category.assoc, Iso.hom_inv_id_assoc,
    join.inl_map_assoc, Iso.inv_hom_id_assoc, π_app, Equiv.symm_apply_apply]

end slice

namespace comma

variable {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory] (g : B ⟶ C)
  (b : B _⦋0⦌) {x : C _⦋0⦌} (e : Edge x (g.app _ b))

/-- When comparison is invertible for the comma projection, the given arrow is the
apex of a cone over the identity diagram of the comma quasicategory. -/
theorem exists_cone_of_isIso_coneComparison
    (h : IsIso (slice.coneComparison g (π g x) b e)) :
    ∃ v : join Δ[0] (comma g x) ⟶ comma g x, join.inr _ _ ≫ v = 𝟙 _ ∧
      (π g x).app _ (yonedaEquiv (join.inl _ _ ≫ v)) = b ∧
      (slice.leg (cone g x) (yonedaEquiv (join.inl _ _ ≫ v))).edge = e.edge := by
  obtain ⟨d, hd, l, hl⟩ :=
    slice.exists_edge_of_isIso_coneComparison g _ b e h (cone g x) (π_cone _ _)
  have h₀ := (slice.extend_inl l).trans (by rw [π_cone])
  have h₁ : join.inr _ _ ≫ slice.extend l = (slice.objEquiv d).val ≫ g := by
    rw [slice.extend_inr, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  let v := lift (slice.objEquiv d).val (slice.extend l) h₀ h₁
  refine ⟨v, hom_ext ?_ ?_, ?_, ?_⟩
  · rw [Category.assoc, lift_π, (slice.objEquiv d).property, Category.id_comp]
  · rw [← Category.id_comp (𝟙 (Δ[0] : SSet)), join.map_comp, Category.assoc,
      map_lift_coneMap, slice.extend_map_inr,
      objEquiv_cone_coe, Category.id_comp, join.map_id, Category.id_comp]
  · rw [← yonedaEquiv_comp, Category.assoc, lift_π, ← slice.π_app, hd]
  · rw [slice.leg_edge, Equiv.symm_apply_apply, objEquiv_cone_coe,
      ← Category.id_comp (𝟙 (Δ[0] : SSet)), join.map_comp,
      Category.assoc, map_lift_coneMap, slice.extend_map_inl, Equiv.apply_symm_apply, hl]

open HomotopyCategory

omit [B.Quasicategory] [C.Quasicategory] in
private lemma isEquivalence_of_comp {z : C _⦋0⦌} (a : Edge z (g.app _ b)) (t : Edge b b)
    (ha : a.edge = e.edge) (ht : homMk a ≫ homMk (t.map g) = homMk a)
    (h : ∀ f : Edge b b, homMk e ≫ homMk (f.map g) = homMk e → f.IsEquivalence) :
    t.IsEquivalence := by
  have hz : z = x := by rw [← a.src_eq, ← e.src_eq, ha]
  subst z
  have : a = e := by ext; exact ha
  exact h t (this ▸ ht)

private lemma isEquivalence_of_leg {z : (comma g x) _⦋0⦌} (hz : (π g x).app _ z = b)
    (he : (slice.leg (cone g x) z).edge = e.edge)
    (h : ∀ f : Edge b b, homMk e ≫ homMk (f.map g) = homMk e → f.IsEquivalence)
    (r : Edge z z) : r.IsEquivalence := by
  subst b
  apply (Edge.isEquivalence_map_iff_of_leftFibration (π g x) r).1
  exact isEquivalence_of_comp _ _ e (slice.leg (cone g x) z) _ he
    (homMk_comp_homMk (slice.legMapCompStruct (cone g x) r)) h

/-- To exhibit a universal arrow it suffices to compare cones on the comma projection
and to reflect invertibility of endomorphisms fixing the given arrow up to homotopy. -/
theorem exists_isInitialVertex_of_isIso_coneComparison
    (hc : IsIso (slice.coneComparison g (π g x) b e))
    (h : ∀ f : Edge b b, homMk e ≫ homMk (f.map g) = homMk e → f.IsEquivalence) :
    ∃ z : (comma g x) _⦋0⦌, (comma g x).IsInitialVertex z ∧
      (π g x).app _ z = b ∧ (slice.leg (cone g x) z).edge = e.edge := by
  obtain ⟨v, hv, hb, he⟩ := exists_cone_of_isIso_coneComparison g b e hc
  exact ⟨_, isInitialVertex_of_cone_of_isEquivalence v hv _ rfl
    (isEquivalence_of_leg _ _ e hb he h), hb, he⟩

end comma

end SSet

open SSet SSet.QCat SSet.HomotopyCategory

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  (x : C.obj _⦋0⦌)

/-- Every representative of the component of the unit of an adjunction is a universal
arrow from the given vertex to the right adjoint. -/
theorem exists_isInitialVertex_comma_of_unit (e : Edge x (G.hom.app _ (F.hom.app _ x)))
    (he : homMk e = (homotopyCategoryMap₂ adj.unit).toNatTrans.app (HomotopyCategory.mk x)) :
    ∃ z : (comma G.hom x) _⦋0⦌, (comma G.hom x).IsInitialVertex z ∧
      (comma.π G.hom x).app _ z = F.hom.app _ x ∧
      (slice.leg (comma.cone G.hom x) z).edge = e.edge := by
  apply comma.exists_isInitialVertex_of_isIso_coneComparison G.hom _ e
    (adj.isIso_coneComparison _ x e he)
  intro f hf
  have hu : adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk x) = homMk e := by
    -- Unfold the two quiver structures on QCat and the identifications at a vertex.
    erw [he, mapHomotopyCategory_unit, NatTrans.comp_app, NatTrans.comp_app,
      eqToHom_app, eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have h : homMk f = 𝟙 _ := by
    apply (adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk x)
      (HomotopyCategory.mk (F.hom.app _ x))).injective
    erw [CategoryTheory.Adjunction.homEquiv_unit, CategoryTheory.Adjunction.homEquiv_unit,
      hu, Functor.map_id, Category.comp_id]
    exact hf
  rw [h]
  infer_instance

include adj in
/-- The value of a left adjoint is the projection of an initial vertex of the comma
quasicategory under the given vertex. -/
theorem exists_isInitialVertex_comma :
    ∃ z : (comma G.hom x) _⦋0⦌, (comma G.hom x).IsInitialVertex z ∧
      (comma.π G.hom x).app _ z = F.hom.app _ x := by
  obtain ⟨H, hH⟩ := Homotopy.homotopyClass₂_surjective (f := 𝟙 C) (g := F ≫ G) adj.unit
  obtain ⟨z, hz, he, -⟩ := adj.exists_isInitialVertex_comma_of_unit x (H.component x) (by
    rw [← hH]
    symm
    exact Homotopy.homotopyCategoryMap₂_homotopyClass₂_app (f := 𝟙 C) (g := F ≫ G) H x)
  exact ⟨z, hz, he⟩

end CategoryTheory.Bicategory.Adjunction
