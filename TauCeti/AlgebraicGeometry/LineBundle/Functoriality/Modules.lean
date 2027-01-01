/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# The modules underlying pullbacks of line bundles

`TauCeti/AlgebraicGeometry/LineBundle/Functoriality.lean` compares, for a commutative triangle
`g ≫ q = p`, the pullbacks `g^* q^* L` and `p^* L` of a line bundle `L` as line bundles and as
finite locally free sheaves. This file gives the same comparison for the underlying modules, where
`g^*` is the pullback of modules.

## Main declarations

* `InvertibleSheaf.pullbackToModulesCompIsoOfEq`: the isomorphism `g^* q^* L ≅ p^* L` of modules, as
  an isomorphism of monoidal functors in `L`;
* `InvertibleSheaf.pullbackToFiniteLocallyFree_comp_ι_δ`,
  `InvertibleSheaf.pullbackToFiniteLocallyFree_comp_ι_η`: the monoidal comparisons of pullback of
  line bundles, as a functor to modules.
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace InvertibleSheaf

variable {X P Q : Scheme.{u}}

/-! The next two lemmas are not `simp` lemmas, because `simp` proves them from the general lemmas on
composites of monoidal functors. -/

/-- The tensor comparison of pullback of line bundles, as a functor to modules. -/
theorem pullbackToFiniteLocallyFree_comp_ι_δ (p : P ⟶ X) (L L' : InvertibleSheaf X) :
    δ (pullbackToFiniteLocallyFree p ⋙ (Scheme.Modules.isFiniteLocallyFree P).ι) L L' =
      (δ (pullback p) L L').hom := by
  rw [comp_δ, comp_δ, toFiniteLocallyFree_δ, Category.comp_id, ObjectProperty.ι_δ]
  -- The inclusions of the full subcategories do not change the underlying morphism.
  exact Category.comp_id _

/-- The unit comparison of pullback of line bundles, as a functor to modules. -/
theorem pullbackToFiniteLocallyFree_comp_ι_η (p : P ⟶ X) :
    η (pullbackToFiniteLocallyFree p ⋙ (Scheme.Modules.isFiniteLocallyFree P).ι) =
      (η (pullback p)).hom := by
  rw [comp_η, comp_η, toFiniteLocallyFree_η, Category.comp_id, ObjectProperty.ι_η]
  -- As above.
  exact Category.comp_id _

variable {g : P ⟶ Q} {q : Q ⟶ X} {p : P ⟶ X} (w : g ≫ q = p)

/-- For a commutative triangle `g ≫ q = p`, the isomorphism `g^* q^* L ≅ p^* L` of modules,
naturally in the line bundle `L` on `X`. -/
def pullbackToModulesCompIsoOfEq :
    (pullbackToFiniteLocallyFree q ⋙ (Scheme.Modules.isFiniteLocallyFree Q).ι) ⋙
        Scheme.Modules.pullback g ≅
      pullbackToFiniteLocallyFree p ⋙ (Scheme.Modules.isFiniteLocallyFree P).ι :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullbackToFiniteLocallyFree q)
      (FiniteLocallyFreeSheaf.pullbackCompιIso g).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackToFiniteLocallyFreeCompIsoOfEq w) _

/-- The isomorphism `pullbackToModulesCompIsoOfEq` at a line bundle `L` is the comparison
`g^* q^* L ≅ p^* L` of line bundles, on the underlying modules. -/
@[simp]
theorem pullbackToModulesCompIsoOfEq_hom_app (L : InvertibleSheaf X) :
    (pullbackToModulesCompIsoOfEq w).hom.app L =
      eqToHom (InvertibleSheaf.pullback_obj_obj g _).symm ≫
        ((pullbackCompIsoOfEq w).hom.app L).hom := by
  simp [pullbackToModulesCompIsoOfEq]

/-- The inverse of `pullbackToModulesCompIsoOfEq` at a line bundle. -/
@[simp]
theorem pullbackToModulesCompIsoOfEq_inv_app (L : InvertibleSheaf X) :
    (pullbackToModulesCompIsoOfEq w).inv.app L =
      ((pullbackCompIsoOfEq w).inv.app L).hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj g _) :=
  congrArg Iso.inv (Iso.ext (pullbackToModulesCompIsoOfEq_hom_app w L) :
    (pullbackToModulesCompIsoOfEq w).app L =
      -- The `hom` and `inv` of this composite are, by definition, the right-hand sides of
      -- `pullbackToModulesCompIsoOfEq_hom_app` and of the statement.
      eqToIso (InvertibleSheaf.pullback_obj_obj g _).symm ≪≫
        (SheafOfModules.isInvertible P).ι.mapIso ((pullbackCompIsoOfEq w).app L))

/-- The comparison `pullbackToModulesCompIsoOfEq` is an isomorphism of monoidal functors. -/
instance isMonoidal_pullbackToModulesCompIsoOfEq_hom :
    NatTrans.IsMonoidal (pullbackToModulesCompIsoOfEq w).hom := by
  simp only [pullbackToModulesCompIsoOfEq, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  -- Without the regrouping, instance search does not find the fourfold composite.
  rw [← Category.assoc]
  exact .comp _ _

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry
