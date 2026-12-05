/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal.Top
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing.Duality

/-!
# Negative-to-positive horizontal composition via interval gluing

Composition of a negative endopath with a negative-to-positive path in the
walking adjunction corresponds directly to gluing the cut interval of the
negative endopath onto the right of the top-preserving ordinal of the mixed
path. Diagrammatic composition reverses the order of the two factors in
`EndpointGluing.topInterval`.

The comparisons hold for arbitrary cells and empty negative endopaths, giving
the full two-variable functor identity together with both whiskering formulas
and the postcomposition and precomposition specializations.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory Opposite
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open scoped CategoryTheory.Prod

/-- The full two-variable horizontal composition functor
`hom(-,-) × hom(-,+) ⥤ hom(-,+)` agrees with `EndpointGluing.topInterval` on the
top-preserving ordinal and cut interval, in reversed factor order. -/
theorem uncurry_precomposing_comp_topOrdinal_eq_topInterval :
    Functor.uncurry.obj (precomposing minus minus plus) ⋙ topOrdinal =
      (minusOrdinal ⋙ cut).prod topOrdinal ⋙
        CategoryTheory.Prod.swap _ _ ⋙ EndpointGluing.topInterval := by
  rw [uncurry_precomposing_comp_topOrdinal,
    EndpointGluing.ordinalSum_op_comp_botPreservingToTopPreservingOp_leftOp_eq_topInterval]
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨p, r⟩
    have hr : (botPreservingToTopPreservingOp.obj
        (topPreservingOpToBotPreserving.obj (op (topOrdinal.obj r)))).unop =
        topOrdinal.obj r :=
      congrArg unop (Functor.congr_obj
        topPreservingOpToBotPreserving_comp_botPreservingToTopPreservingOp (op (topOrdinal.obj r)))
    simp only [Functor.comp_obj, Functor.prod_obj, CategoryTheory.Prod.swap_obj,
      Functor.rightOp_obj, Functor.id_obj, prodOpEquiv_inverse_obj,
      prodOpEquiv_functor_obj, Functor.leftOp_obj, op_unop, hr]
  · rintro ⟨p, r⟩ ⟨q, s⟩ ⟨α, β⟩
    have hβ : (botPreservingToTopPreservingOp.map
        (topPreservingOpToBotPreserving.map (topOrdinal.map β).op)).unop =
        topOrdinal.map β :=
      Quiver.Hom.op_inj (eq_of_heq (Functor.hcongr_hom
        topPreservingOpToBotPreserving_comp_botPreservingToTopPreservingOp (topOrdinal.map β).op))
    dsimp only [Functor.comp_map, Functor.prod_map, CategoryTheory.Prod.swap_map,
      Functor.rightOp_map, Functor.id_map, prodOpEquiv_inverse_map,
      prodOpEquiv_functor_map, Functor.leftOp_map, Quiver.Hom.unop_op, Quiver.Hom.op_unop]
    dsimp only [Functor.comp_obj, Functor.prod_obj, CategoryTheory.Prod.swap_obj,
      Functor.rightOp_obj, Functor.id_obj, prodOpEquiv_inverse_obj,
      prodOpEquiv_functor_obj, Functor.leftOp_obj, unop_op, op_unop]
    exact heq_of_eq (congrArg (fun k ↦ EndpointGluing.topInterval.map
      (X := (topOrdinal.obj r, cut.obj (minusOrdinal.obj p)))
      (Y := (topOrdinal.obj s, cut.obj (minusOrdinal.obj q)))
      (k, cut.map (minusOrdinal.map α))) hβ)

/-- Concatenating a negative endopath with a negative-to-positive path glues the
cut interval of the negative path onto the right of the top-preserving ordinal. -/
theorem topOrdinal_obj_comp_eq_topInterval (p : minus ⟶ minus) (r : minus ⟶ plus) :
    topOrdinal.obj (p ≫ r) =
      EndpointGluing.topInterval.obj (topOrdinal.obj r, cut.obj (minusOrdinal.obj p)) :=
  Functor.congr_obj uncurry_precomposing_comp_topOrdinal_eq_topInterval (p, r)

/-- Horizontal pasting of a negative endocell and a negative-to-positive cell
acts by `EndpointGluing.topInterval` in reversed factor order. -/
theorem topOrdinal_map_whiskerRight_comp_whiskerLeft_eq_topInterval
    {p q : minus ⟶ minus} {r s : minus ⟶ plus} (α : p ⟶ q) (β : r ⟶ s) :
    topOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (topOrdinal_obj_comp_eq_topInterval p r) ≫
        EndpointGluing.topInterval.map (topOrdinal.map β, cut.map (minusOrdinal.map α)) ≫
          eqToHom (topOrdinal_obj_comp_eq_topInterval q s).symm :=
  Functor.congr_hom uncurry_precomposing_comp_topOrdinal_eq_topInterval
    (X := (p, r)) (Y := (q, s)) (α, β)

/-- Right whiskering a negative endocell by a negative-to-positive path acts on
the cut-interval factor of `EndpointGluing.topInterval`. -/
theorem topOrdinal_map_whiskerRight_eq_topInterval {p q : minus ⟶ minus}
    (α : p ⟶ q) (r : minus ⟶ plus) :
    topOrdinal.map (α ▷ r) =
      eqToHom (topOrdinal_obj_comp_eq_topInterval p r) ≫
        EndpointGluing.topInterval.map (𝟙 (topOrdinal.obj r), cut.map (minusOrdinal.map α)) ≫
          eqToHom (topOrdinal_obj_comp_eq_topInterval q r).symm := by
  have h := topOrdinal_map_whiskerRight_comp_whiskerLeft_eq_topInterval α (𝟙 r)
  simp only [whiskerLeft_id, Category.comp_id, topOrdinal.map_id] at h
  exact h

/-- Left whiskering a negative-to-positive cell by a negative endopath acts on
the top-preserving factor and fixes the cut-interval factor. -/
theorem topOrdinal_map_whiskerLeft_eq_topInterval (r : minus ⟶ minus)
    {p q : minus ⟶ plus} (α : p ⟶ q) :
    topOrdinal.map (r ◁ α) =
      eqToHom (topOrdinal_obj_comp_eq_topInterval r p) ≫
        EndpointGluing.topInterval.map (topOrdinal.map α, 𝟙 (cut.obj (minusOrdinal.obj r))) ≫
          eqToHom (topOrdinal_obj_comp_eq_topInterval r q).symm := by
  have h := topOrdinal_map_whiskerRight_comp_whiskerLeft_eq_topInterval (𝟙 r) α
  simp only [id_whiskerRight, Category.id_comp, minusOrdinal.map_id, cut.map_id] at h
  exact h

/-- Postcomposition by a negative-to-positive path agrees with gluing the cut
interval of the negative endopath onto the fixed top-preserving ordinal. -/
theorem postcomp_comp_topOrdinal_eq_topInterval (r : minus ⟶ plus) :
    postcomp minus r ⋙ topOrdinal =
      ((Functor.const (minus ⟶ minus)).obj (topOrdinal.obj r)).prod' (minusOrdinal ⋙ cut) ⋙
        EndpointGluing.topInterval := by
  refine CategoryTheory.Functor.ext (fun p ↦ topOrdinal_obj_comp_eq_topInterval p r) ?_
  intro p q α
  exact topOrdinal_map_whiskerRight_eq_topInterval α r

/-- Precomposition by a negative endopath agrees with gluing its fixed cut
interval onto the right of the top-preserving ordinal. -/
theorem precomp_comp_topOrdinal_eq_topInterval (p : minus ⟶ minus) :
    precomp plus p ⋙ topOrdinal =
      topOrdinal.prod'
          ((Functor.const (minus ⟶ plus)).obj (cut.obj (minusOrdinal.obj p))) ⋙
        EndpointGluing.topInterval := by
  refine CategoryTheory.Functor.ext (fun r ↦ topOrdinal_obj_comp_eq_topInterval p r) ?_
  intro r s α
  exact topOrdinal_map_whiskerLeft_eq_topInterval p α

end TauCeti.WalkingAdjunction
