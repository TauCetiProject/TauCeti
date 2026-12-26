/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# A compact colimit is a retract of a term

If a filtered diagram presents a compact object, the identity class of the colimit comes
from a component of the comma simplicial set over the base diagram. Composing the arrows
in that component with the legs of the cocone gives a splitting in the homotopy category.
Only surjectivity on connected components is needed for this implication.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open HomotopyCategory

variable {K L C : SSet.{u}} {p : K ⟶ C} {q : L ⟶ C}

namespace comma

-- Compose the two legs at a vertex of the comma simplicial set. A commuting triangle
-- for each leg shows that the composite is constant along every edge.
private noncomputable def homToApex (q : L ⟶ C) (d : (coslice q) _⦋0⦌) (x : C _⦋0⦌) :
    π₀ (comma q x) → (mk ((slice.π _).app _ (cone q x)) ⟶ mk ((coslice.π q).app _ d)) :=
  π₀.lift (fun v ↦ homMk (slice.leg (cone q x) v) ≫ homMk (coslice.leg d ((π q x).app _ v)))
    fun v w e ↦ by
      have h := homMk_comp_homMk (slice.legMapCompStruct (cone q x) e)
      rw [← h, Category.assoc]
      exact congrArg (homMk _ ≫ ·) (homMk_comp_homMk (coslice.legMapCompStruct d
        (e.map (π q x)))).symm

private theorem isIso_homToApex_idVertex (q : L ⟶ C) (d : (coslice q) _⦋0⦌) (l : L _⦋0⦌)
    [IsIso (homMk (coslice.leg d l))] :
    IsIso (homToApex q d _ (π₀.mk (idVertex q l))) := by
  have : IsIso (homMk (slice.leg (cone q _) (idVertex q l))) := by
    refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq (e' := Edge.id (q.app _ l)) ?_).2
      (by rw [homMk_id]; infer_instance)
    rw [slice.leg_edge, objEquiv_cone_coe, yonedaEquiv_symm_zero,
      map_const_idVertex_coneMap, comp_const, yonedaEquiv_const_one]
  have : IsIso (homMk (coslice.leg d ((π q _).app _ (idVertex q l)))) := by
    rw [π_app_idVertex]
    infer_instance
  change IsIso (homMk (slice.leg (cone q _) (idVertex q l)) ≫
    homMk (coslice.leg d ((π q _).app _ (idVertex q l))))
  infer_instance

/-- Suppose a cocone under `q` has an invertible leg at `l`. If every component of the
comma simplicial set under `q l` meets the restriction to `p`, then `q l` is a retract
of some `p k` in the homotopy category. -/
theorem exists_retract_of_surjective_mapπ₀ (a : K ⟶ L) (h : a ≫ q = p)
    (d : (coslice q) _⦋0⦌) (l : L _⦋0⦌) [IsIso (homMk (coslice.leg d l))]
    (hs : Function.Surjective (mapπ₀ (map a h (b := q.app _ l)))) :
    ∃ k : K _⦋0⦌, Nonempty (Retract (mk (q.app _ l)) (mk (p.app _ k))) := by
  obtain ⟨u, hu⟩ := hs (π₀.mk (idVertex q l))
  obtain ⟨v, rfl⟩ := π₀.mk_surjective u
  let w := (map a h (b := q.app _ l)).app _ v
  let f := homMk (slice.leg (cone q _) w)
  let g := homMk (coslice.leg d ((π q _).app _ w))
  have : IsIso (f ≫ g) := by
    have H := isIso_homToApex_idVertex q d l
    rw [← hu, mapπ₀_mk] at H
    exact H
  have hr : Nonempty (Retract (mk ((slice.π _).app _ (cone q (q.app _ l))))
      (mk ((π q (q.app _ l) ≫ q).app _ w))) :=
    ⟨⟨f, g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩
  refine ⟨(π p _).app _ v, ?_⟩
  unfold w at hr
  rw [π_cone, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, map_π_assoc, h,
    NatTrans.comp_app, ConcreteCategory.comp_apply] at hr
  exact hr

end comma

namespace coslice

/-- Any cocone, viewed as a diagram on the join, has a further cocone with invertible
leg at the old apex. Collapse the last two vertices to one. -/
theorem exists_isIso_homMk_leg_inr (q : join K Δ[0] ⟶ C) :
    ∃ d : (coslice q) _⦋0⦌, IsIso (homMk (leg d (yonedaEquiv (join.inr K Δ[0])))) := by
  let t := stdSimplex.isTerminalObj₀.from (join Δ[0] Δ[0] : SSet.{u})
  let r := (join.associator K Δ[0] Δ[0]).hom ≫ join.map (𝟙 K) t
  have hr : join.inl _ _ ≫ r ≫ q = q := by
    rw [Category.assoc, join.inl_associator_hom_assoc, ← join.map_comp_assoc,
      stdSimplex.isTerminalObj₀.hom_ext (join.inl _ _ ≫ t) (𝟙 _), Category.comp_id,
      join.map_id, Category.id_comp]
  let d : (coslice q) _⦋0⦌ := objEquiv.symm ⟨r ≫ q, hr⟩
  refine ⟨d, (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq
    (e' := Edge.id (yonedaEquiv (join.inr K Δ[0] ≫ q))) ?_).2 (by rw [homMk_id]; infer_instance)⟩
  rw [leg_edge, Equiv.symm_apply_apply]
  simp only [d, r, Equiv.apply_symm_apply, Category.assoc]
  rw [← join.inr_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    join.inr_map_assoc, ← Category.assoc, ← Category.assoc]
  rw [stdSimplex.isTerminalObj₀.hom_ext ((join.stdSimplexIso 0 0).inv ≫ t)
    (const (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))), Category.assoc, const_comp, yonedaEquiv_const_one]
  rw [← yonedaEquiv_comp, Category.id_comp]

end coslice

/-- If the colimit of a small `κ`-filtered diagram is `κ`-compact, it is a retract of one
of the terms of the diagram in the homotopy category. The terms need not be compact. -/
theorem IsCardinalCompact.exists_retract (κ : Cardinal.{w})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c)
    [IsCardinalCompact ((coslice.π p).app _ c) κ] :
    ∃ k : K _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk ((coslice.π p).app _ c))
      (HomotopyCategory.mk (p.app _ k))) := by
  obtain ⟨d, hd⟩ := coslice.exists_isIso_homMk_leg_inr (coslice.objEquiv c).val
  rw [← coslice.objEquiv_coe_app_inr c]
  refine comma.exists_retract_of_surjective_mapπ₀ _ (coslice.objEquiv c).property d _ ?_
  rw [coslice.objEquiv_coe_app_inr]
  have := isWeakHomotopyEquivalence_map (x := (coslice.π p).app _ c) κ hc
  exact (IsWeakHomotopyEquivalence.bijective_mapπ₀ _).surjective

end SSet
