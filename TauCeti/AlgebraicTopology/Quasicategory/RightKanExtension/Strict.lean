/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.IdVertex
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Strict right Kan extensions

A right Kan extension of `F : A ⟶ C` along `i : A ⟶ B` is a map `G : B ⟶ C` with a homotopy from
`i ≫ G` to `F`. Here `i` is a monomorphism and we look for a strict one, with `i ≫ G = F`. It exists
if the comma diagrams have limits and if moreover, for each vertex `a` of `A`, cones over the comma
diagram at `i a` restrict to the identity vertex by a trivial fibration. Indeed the homotopy is then
a natural equivalence, so it lifts along the restriction `Fun(B, C) ⟶ Fun(A, C)`, which is a
categorical fibration, and the pointwise cones of the resulting extension are still limit cones.

## Main results

* `SSet.IsRightKanExtension.isEquivalence_map_evalAt`: the homotopy of a right Kan extension is an
  equivalence at `a`.
* `SSet.IsRightKanExtension.isLimit_pointwiseCone`: strictifying a right Kan extension along an
  equivalence.
* `SSet.exists_forall_isLimit_pointwiseCone`: the existence of strict right Kan extensions.

## References

* J. Lurie, *Higher Topos Theory*, Section 4.3.2.
-/

public section

universe u

open CategoryTheory MorphismProperty MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

namespace SSet

variable {A B C K : SSet.{u}}

namespace slice

/-- If the edges of a cone at the two ends of an edge `e` of the diagram are equivalences, then the
diagram sends `e` to an equivalence. -/
lemma isEquivalence_map_of_isEquivalence_edge [Quasicategory C] {p : K ⟶ C}
    (c : (slice p) _⦋0⦌) {x y : K _⦋0⦌} (e : K.Edge x y) (hx : (edge c x).IsEquivalence)
    (hy : (edge c y).IsEquivalence) : (e.map p).IsEquivalence := by
  -- The cone over `e` is a triangle with these three edges.
  let s : C _⦋2⦌ := yonedaEquiv ((join.coneIso 1).inv ≫
    join.map (𝟙 _) (yonedaEquiv.symm e.edge) ≫ (objEquiv c).val)
  have hs (i : Fin 2) : C.δ i.succ s = yonedaEquiv ((join.coneIso 0).inv ≫
      join.map (𝟙 _) (yonedaEquiv.symm (K.δ i e.edge)) ≫ (objEquiv c).val) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_succ_comp_coneIso_inv_assoc,
      ← join.map_comp_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, Category.comp_id]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_mk'_δ_zero s
    ((Edge.isEquivalence_iff_of_edge_eq ?_).1 hx) ((Edge.isEquivalence_iff_of_edge_eq ?_).1 hy))
  · rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, join.δ_zero_comp_coneIso_inv_assoc,
      join.inr_map_assoc, (objEquiv c).property, Edge.map_edge, yonedaEquiv_symm_comp,
      Equiv.apply_symm_apply]
  · rw [Edge.mk'_edge, edge_edge]
    refine Eq.trans ?_ (hs 1).symm
    rw [e.src_eq, join.coneIso_zero, yonedaEquiv_symm_zero]
  · rw [Edge.mk'_edge, edge_edge]
    refine Eq.trans ?_ (hs 0).symm
    rw [e.tgt_eq, join.coneIso_zero, yonedaEquiv_symm_zero]

end slice

/-- The initial end of the path `Δ[1] ⟶ Δ[0] ⊗ Δ[1]`. -/
private lemma δ_one_comp_lift_from_id :
    stdSimplex.δ 1 ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) = (ι₀ : Δ[0] ⟶ _) := by
  rw [comp_lift, Category.comp_id, stdSimplex.δ_one_eq_const, lift_const_zero_eq_comp_ι₀,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

/-- The final end of the path `Δ[1] ⟶ Δ[0] ⊗ Δ[1]`. -/
private lemma δ_zero_comp_lift_from_id :
    stdSimplex.δ 0 ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) = (ι₁ : Δ[0] ⟶ _) := by
  rw [comp_lift, Category.comp_id, stdSimplex.δ_zero_eq_const, lift_const_one_eq_comp_ι₁,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

namespace IsRightKanExtension

variable {i : A ⟶ B} {F : A ⟶ C} {G : B ⟶ C} [Quasicategory C]

/-- Let `α : i ≫ G ⟶ F` exhibit `G` as a right Kan extension of `F`. If restricting cones over the
comma diagram at `i a` to the identity vertex is a trivial fibration, then the component of `α` at
`a` is an equivalence. -/
theorem isEquivalence_map_evalAt {α : Homotopy (i ≫ G) F} (hα : IsRightKanExtension i α)
    (a : A _⦋0⦌)
    (ha : (monomorphisms SSet.{u}).rlp (comma.restrictIdVertex i a F)) :
    (((ihomEdgeEquiv _ _).symm α).map (evalAt a C)).IsEquivalence := by
  obtain ⟨c, hc, hc'⟩ := isRightKanExtension_iff.1 hα (i.app _ a)
  let v := comma.idVertex i a
  -- The path of the cylinder over the identity vertex.
  let e : (comma i (i.app _ a) ⊗ Δ[1]).Edge (ι₀.app _ v) (ι₁.app _ v) :=
    Edge.mk (yonedaEquiv (lift (const v) (𝟙 _)))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift, comp_const, Category.comp_id,
        stdSimplex.δ_one_eq_const, lift_const_zero_eq_comp_ι₀, const_comp, yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift, comp_const, Category.comp_id,
        stdSimplex.δ_zero_eq_const, lift_const_one_eq_comp_ι₁, const_comp, yonedaEquiv_const])
  have he : e.edge = yonedaEquiv (lift (const v) (𝟙 _)) := rfl
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    (slice.isEquivalence_map_of_isEquivalence_edge c e ?_ ?_)
  · rw [Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge, he, ← yonedaEquiv_comp,
      comma.cylinderDiagram_def, lift_whiskerRight_assoc, const_comp, comma.π_app_idVertex]
  · have := comma.isEquivalence_edge_pointwiseCone_idVertex i a G rfl
    rw [← hc] at this
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 this
    rw [slice.edge_map_app]
    rfl
  · rw [slice.isLimit_iff, ← isTerminalVertex_iff_of_rlp_monomorphisms ha, ← slice.isLimit_iff,
      slice.isLimit_map_const_iff_isEquivalence_edge] at hc'
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 hc'
    rw [slice.edge_map_app]
    rfl

/-- Let `α : i ≫ G ⟶ F` exhibit `G` as a right Kan extension of `F`, and let `β : G ⟶ G'` be a
homotopy which restricts to `α` along `i`. Where the component of `β` is an equivalence, the
pointwise cone of `G'` is a limit cone. -/
theorem isLimit_pointwiseCone {α : Homotopy (i ≫ G) F} (hα : IsRightKanExtension i α)
    {G' : B ⟶ C} (h : i ≫ G' = F) (β : Homotopy G G') (hβ : i ▷ Δ[1] ≫ β.h = α.h) (b : B _⦋0⦌)
    (hb : (((ihomEdgeEquiv _ _).symm β).map (evalAt b C)).IsEquivalence) :
    slice.IsLimit (comma.π i b ≫ F) (comma.pointwiseCone i b G' h) := by
  let Ψ : join Δ[0] (comma i b) ⊗ Δ[1] ⟶ C := comma.coneMap i b ▷ Δ[1] ≫ β.h
  -- The cone over the cylinder with apex `G b`.
  let c : (slice (comma.cylinderDiagram i α b)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨join.rightCylinder Δ[0] (comma i b) ≫ Ψ, by
      rw [join.inr_rightCylinder_assoc, ← comp_whiskerRight_assoc, comma.inr_coneMap,
        comp_whiskerRight_assoc, hβ, comma.cylinderDiagram_def]⟩
  have hc : (comma.restrictStart i α b).app _ c = comma.pointwiseCone i b G rfl := by
    refine slice.objEquiv.injective (Subtype.ext ?_)
    rw [slice.objEquiv_map_app_coe, Equiv.apply_symm_apply, comma.objEquiv_pointwiseCone_coe,
      Category.comp_id, join.map_id_ι₀_rightCylinder_assoc, ι₀_comp_assoc, β.h₀]
  have hc' := (isRightKanExtension_iff_forall α).1 hα b c hc
  -- The final end of this cone has an edge to the pointwise cone of `G'`, lying over the component
  -- of `β` at `b`.
  let j : Δ[1] ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let φ : Δ[1] ⟶ slice (comma.π i b ≫ F) := slice.homEquiv.symm
    ⟨join.map j (𝟙 _) ≫ join.leftCylinder Δ[0] (comma i b) ≫ Ψ, by simp [Ψ, ← h]⟩
  have hφ₀ : (slice (comma.π i b ≫ F)).δ 1 (yonedaEquiv φ) =
      (comma.restrictEnd i α b).app _ c := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine yonedaEquiv.symm.injective (slice.homEquiv.injective (Subtype.ext ?_))
    rw [Equiv.symm_apply_apply, ← slice.objEquiv_apply, slice.objEquiv_map_app_coe,
      slice.homEquiv_comp_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← join.map_comp_assoc, δ_one_comp_lift_from_id, Category.comp_id, Category.comp_id,
      join.map_ι₀_id_leftCylinder_assoc]
    exact (join.map_id_ι₁_rightCylinder_assoc _ _ _).symm
  have hφ₁ : (slice (comma.π i b ≫ F)).δ 0 (yonedaEquiv φ) = comma.pointwiseCone i b G' h := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine yonedaEquiv.symm.injective (slice.homEquiv.injective (Subtype.ext ?_))
    rw [Equiv.symm_apply_apply, ← slice.objEquiv_apply, comma.objEquiv_pointwiseCone_coe,
      slice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← join.map_comp_assoc,
      δ_zero_comp_lift_from_id, Category.comp_id, join.map_ι₁_id_leftCylinder_assoc,
      ι₁_comp_assoc, β.h₁]
  let e : (slice (comma.π i b ≫ F)).Edge _ _ := Edge.mk (yonedaEquiv φ) hφ₀ hφ₁
  have he : e.edge = yonedaEquiv φ := rfl
  rw [slice.isLimit_iff] at hc' ⊢
  refine (isTerminalVertex_iff_of_isEquivalence e ?_).1 hc'
  refine (Edge.isEquivalence_map_iff_of_rightFibration (slice.π _) e).1
    ((Edge.isEquivalence_iff_of_edge_eq ?_).1 hb)
  rw [ihomEdgeEquiv_symm_map_evalAt_edge, Edge.map_edge, he, ← yonedaEquiv_comp, slice.comp_π,
    Equiv.apply_symm_apply, join.inl_map_assoc, join.inl_leftCylinder_assoc,
    ← comp_whiskerRight_assoc, comma.inl_coneMap, lift_whiskerRight_assoc, comp_const]

end IsRightKanExtension

/-- **Existence of strict right Kan extensions.** Let `i : A ⟶ B` be a monomorphism to a
quasicategory and `F : A ⟶ C` a map to a quasicategory. Suppose that, for every vertex `a` of `A`,
restricting cones over the comma diagram at `i a` to the identity vertex is a trivial fibration, and
that the comma diagram at every other vertex of `B` has a limit cone. Then `F` has an extension
`G : B ⟶ C` along `i` all of whose pointwise cones are limit cones. -/
theorem exists_forall_isLimit_pointwiseCone [Quasicategory B] [Quasicategory C] (i : A ⟶ B)
    [Mono i] (F : A ⟶ C)
    (hi : ∀ a : A _⦋0⦌, (monomorphisms SSet.{u}).rlp (comma.restrictIdVertex i a F))
    (hF : ∀ b ∉ Set.range (i.app (.op ⦋0⦌)), ∃ c, slice.IsLimit (comma.π i b ≫ F) c) :
    ∃ (G : B ⟶ C) (h : i ≫ G = F), ∀ b : B _⦋0⦌,
      slice.IsLimit (comma.π i b ≫ F) (comma.pointwiseCone i b G h) := by
  obtain ⟨G, α, hα⟩ := exists_isRightKanExtension i F fun b ↦ by
    by_cases hb : b ∈ Set.range (i.app (.op ⦋0⦌))
    · obtain ⟨a, rfl⟩ := hb
      obtain ⟨c, hc⟩ := slice.exists_isLimit_const (F.app _ a)
      obtain ⟨c, rfl⟩ := app_surjective_of_rlp_monomorphisms (hi a) _ c
      rw [slice.isLimit_iff, isTerminalVertex_iff_of_rlp_monomorphisms (hi a)] at hc
      exact ⟨c, (slice.isLimit_iff c).2 hc⟩
    · exact hF b hb
  -- The homotopy from `i ≫ G` to `F` is a natural equivalence, so it extends to one out of `G`.
  have he := (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2
    fun a ↦ hα.isEquivalence_map_evalAt a (hi a)
  obtain ⟨G', β, hβ, hβα⟩ := CategoricalFibration.exists_isEquivalence_lift
    (p := (pre i).app C) ((ihomObj₀Equiv B C).symm G)
    (((ihomEdgeEquiv _ _).symm α).ofEq (pre_app_app_ihomObj₀Equiv_symm i G).symm rfl)
    ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  obtain ⟨G', rfl⟩ := (ihomObj₀Equiv B C).symm.surjective G'
  obtain ⟨β, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective β
  replace hβα := hβα.trans (Edge.ofEq_edge ..)
  rw [ihomEdgeEquiv_symm_apply_edge, ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp,
    yonedaEquiv.apply_eq_iff_eq, curry_pre_app, (curry_injective (A := A)).eq_iff] at hβα
  have h : i ≫ G' = F := by
    rw [← β.h₁, ← ι₁_comp_assoc, hβα, α.h₁]
  exact ⟨G', h, fun b ↦ hα.isLimit_pointwiseCone h β hβα b (hβ.map _)⟩

end SSet
