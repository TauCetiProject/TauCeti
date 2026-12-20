/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import TauCeti.CategoryTheory.Monoidal.Subcategory
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal

/-!
# Tensor compatibility of the affine vector-bundle equivalence

The equivalence between finite projective `R`-modules and finite locally free sheaves on
`Spec R` is monoidal. Its tensor and unit comparisons are the restrictions of the comparisons
of `AlgebraicGeometry.tilde.functor`, and the inverse functor of global sections carries the
compatible monoidal structure. The existing unit and counit are monoidal transformations.

We use `TauCeti.AlgebraicGeometry.tildeMonoidal` and Mathlib's
`CategoryTheory.Equivalence.inverseMonoidal`, so the tensor operations on both full
subcategories remain those of modules and sheaves, respectively.

Both directions preserve the symmetric braiding, by `finiteProjectiveEquivFunctorBraided`
and `finiteProjectiveEquivInverseBraided`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 (b).
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (R : CommRingCat.{u})

/-- The restriction of the associated-sheaf functor to finite projective modules is braided,
with the braiding induced by the full-subcategory lift. -/
instance finiteProjectiveEquivFunctorBraided : (finiteProjectiveEquiv R).functor.Braided := by
  unfold finiteProjectiveEquiv
  exact ObjectProperty.braidedLift _ ((finiteProjectiveModules R).ι ⋙ tilde.functor R) _

/-- The underlying unit comparison is that of the associated-sheaf functor. -/
@[simp]
theorem finiteProjectiveEquiv_functor_ε_hom :
    (ε (finiteProjectiveEquiv R).functor).hom = ε (tilde.functor R) := by
  unfold finiteProjectiveEquiv
  dsimp only [finiteProjectiveEquivFunctorBraided, ObjectProperty.braidedLift_toMonoidal]
  -- The lift proof is phrased using tilde on objects rather than the functor composite.
  erw [ObjectProperty.lift_ε_hom]
  simp only [Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The underlying tensor comparison is that of the associated-sheaf functor. -/
@[simp]
theorem finiteProjectiveEquiv_functor_μ_hom
    (M N : (finiteProjectiveModules R).FullSubcategory) :
    (μ (finiteProjectiveEquiv R).functor M N).hom = μ (tilde.functor R) M.obj N.obj := by
  unfold finiteProjectiveEquiv
  dsimp only [finiteProjectiveEquivFunctorBraided, ObjectProperty.braidedLift_toMonoidal]
  -- The lift proof is phrased using tilde on objects rather than the functor composite.
  erw [ObjectProperty.lift_μ_hom]
  simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The underlying oplax unit comparison is that of the associated-sheaf functor. -/
@[simp]
theorem finiteProjectiveEquiv_functor_η_hom :
    (η (finiteProjectiveEquiv R).functor).hom = η (tilde.functor R) := by
  unfold finiteProjectiveEquiv
  dsimp only [finiteProjectiveEquivFunctorBraided, ObjectProperty.braidedLift_toMonoidal]
  -- The lift proof is phrased using tilde on objects rather than the functor composite.
  erw [ObjectProperty.lift_η_hom]
  simp only [Functor.OplaxMonoidal.comp_η, ObjectProperty.ι_η, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The underlying oplax tensor comparison is that of the associated-sheaf functor. -/
@[simp]
theorem finiteProjectiveEquiv_functor_δ_hom
    (M N : (finiteProjectiveModules R).FullSubcategory) :
    (δ (finiteProjectiveEquiv R).functor M N).hom = δ (tilde.functor R) M.obj N.obj := by
  unfold finiteProjectiveEquiv
  dsimp only [finiteProjectiveEquivFunctorBraided, ObjectProperty.braidedLift_toMonoidal]
  -- The lift proof is phrased using tilde on objects rather than the functor composite.
  erw [ObjectProperty.lift_δ_hom]
  simp only [Functor.OplaxMonoidal.comp_δ, ObjectProperty.ι_δ, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- Global sections on finite locally free sheaves preserves the symmetric braiding. -/
instance finiteProjectiveEquivInverseBraided : (finiteProjectiveEquiv R).inverse.Braided :=
  letI := (finiteProjectiveEquiv R).inverseMonoidal
  { toMonoidal := (finiteProjectiveEquiv R).inverseMonoidal
    braided := (finiteProjectiveEquiv R).toAdjunction.rightAdjointLaxBraided.braided }

/-- The affine equivalence, with its canonical unit and counit, is monoidal. -/
instance finiteProjectiveEquiv_isMonoidal : (finiteProjectiveEquiv R).IsMonoidal := by
  infer_instance

/-- The underlying unit comparison of global sections on finite locally free sheaves is that of
`moduleSpecΓFunctor`. -/
@[simp]
theorem finiteProjectiveEquiv_inverse_ε_hom :
    (ε (finiteProjectiveEquiv R).inverse).hom = ε (moduleSpecΓFunctor (R := R)) := by
  -- The inverse unit is the adjunction unit followed by the image of the counit map.
  rw [Adjunction.IsMonoidal.leftAdjoint_ε (adj := (finiteProjectiveEquiv R).toAdjunction),
    Equivalence.toAdjunction_unit,
    ObjectProperty.FullSubcategory.comp_hom, finiteProjectiveEquiv_unitIso_hom_app_hom,
    finiteProjectiveEquiv_inverse_map_hom, finiteProjectiveEquiv_functor_η_hom]
  rw [Adjunction.IsMonoidal.leftAdjoint_ε (adj := (tilde.adjunction (R := R))),
    tilde_adjunction_unit]
  -- The inclusion sends the tensor unit to the ambient tensor unit definitionally.
  rfl

/-- The underlying tensor comparison of global sections on finite locally free sheaves is that of
`moduleSpecΓFunctor`. -/
@[simp]
theorem finiteProjectiveEquiv_inverse_μ_hom (E F : FiniteLocallyFreeSheaf (Spec R)) :
    (μ (finiteProjectiveEquiv R).inverse E F).hom =
      μ (moduleSpecΓFunctor (R := R)) E.obj F.obj := by
  -- The inverse tensor comparison uses the unit, the forward δ and both counit components.
  rw [Adjunction.IsMonoidal.leftAdjoint_μ (adj := (finiteProjectiveEquiv R).toAdjunction),
    Equivalence.toAdjunction_unit, Equivalence.toAdjunction_counit,
    ObjectProperty.FullSubcategory.comp_hom, finiteProjectiveEquiv_unitIso_hom_app_hom,
    finiteProjectiveEquiv_inverse_map_hom, ObjectProperty.FullSubcategory.comp_hom,
    finiteProjectiveEquiv_functor_δ_hom]
  rw [Adjunction.IsMonoidal.leftAdjoint_μ (adj := (tilde.adjunction (R := R))),
    tilde_adjunction_unit]
  erw [ObjectProperty.tensorHom_hom,
    finiteProjectiveEquiv_counitIso_hom_app_hom, finiteProjectiveEquiv_counitIso_hom_app_hom]
  rfl

/-- Forgetting projectivity after applying the inverse affine equivalence gives the
global sections functor on finite locally free sheaves. -/
def affineInverseCompιIso :
    (finiteProjectiveEquiv R).inverse ⋙ (finiteProjectiveModules R).ι ≅
      (Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙ moduleSpecΓFunctor :=
  ObjectProperty.liftCompιIso (finiteProjectiveModules R)
    ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙ moduleSpecΓFunctor)
    (fun E ↦ finiteProjectiveModules_iff.mpr (finite_projective_moduleSpecΓ E))

@[simp] lemma affineInverseCompιIso_hom_app (E : FiniteLocallyFreeSheaf (Spec R)) :
    (affineInverseCompιIso R).hom.app E = 𝟙 (moduleSpecΓFunctor.obj E.obj) := (rfl)

@[simp] lemma affineInverseCompιIso_inv_app (E : FiniteLocallyFreeSheaf (Spec R)) :
    (affineInverseCompιIso R).inv.app E = 𝟙 (moduleSpecΓFunctor.obj E.obj) := (rfl)

instance isMonoidal_affineInverseCompιIso_hom :
    NatTrans.IsMonoidal (affineInverseCompιIso R).hom :=
  NatTrans.IsMonoidal.of_tensor _ fun E F ↦ by
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, ObjectProperty.ι_map,
      ObjectProperty.ι_obj, finiteProjectiveEquiv_inverse_μ_hom,
      CategoryTheory.Functor.map_id, Category.comp_id]
    simp [affineInverseCompιIso, finiteProjectiveEquiv, ObjectProperty.liftCompιIso]


end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
