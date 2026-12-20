/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction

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

/-- The affine equivalence preserves tensor products and the tensor unit, using the canonical
comparisons of the associated-sheaf functor. -/
@[instance_reducible]
def finiteProjectiveEquivFunctorMonoidal : (finiteProjectiveEquiv R).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso (tilde.functor R))
      μIso M N := ObjectProperty.isoMk _ (Functor.Monoidal.μIso (tilde.functor R) M.obj N.obj)
      μIso_hom_natural_left f N := by
        apply ObjectProperty.hom_ext
        exact μ_natural_left (tilde.functor R) f.hom N.obj
      μIso_hom_natural_right M f := by
        apply ObjectProperty.hom_ext
        exact μ_natural_right (tilde.functor R) M.obj f.hom
      associativity M N P := by
        apply ObjectProperty.hom_ext
        exact Functor.LaxMonoidal.associativity (tilde.functor R) M.obj N.obj P.obj
      left_unitality M := by
        apply ObjectProperty.hom_ext
        exact Functor.LaxMonoidal.left_unitality (tilde.functor R) M.obj
      right_unitality M := by
        apply ObjectProperty.hom_ext
        exact Functor.LaxMonoidal.right_unitality (tilde.functor R) M.obj }

/-- The associated-sheaf functor on finite projective modules preserves the symmetric braiding. -/
instance finiteProjectiveEquivFunctorBraided : (finiteProjectiveEquiv R).functor.Braided :=
  letI := finiteProjectiveEquivFunctorMonoidal R
  { toMonoidal := finiteProjectiveEquivFunctorMonoidal R
    braided M N := ObjectProperty.hom_ext _ <| by
      -- Unfold the full-subcategory monoidal comparison to match `tilde.functor R`.
      change μ (tilde.functor R) M.obj N.obj ≫ (tilde.functor R).map (β_ M.obj N.obj).hom =
        (β_ ((tilde.functor R).obj M.obj) ((tilde.functor R).obj N.obj)).hom ≫
          μ (tilde.functor R) N.obj M.obj
      exact Functor.Braided.braided (F := tilde.functor R) M.obj N.obj }

/-- The underlying unit comparison is that of the associated-sheaf functor. -/
@[simp]
theorem finiteProjectiveEquiv_functor_ε_hom :
    (ε (finiteProjectiveEquiv R).functor).hom = ε (tilde.functor R) :=
  (rfl)

/-- The underlying tensor comparison is that of the associated-sheaf functor. -/
@[simp]
theorem finiteProjectiveEquiv_functor_μ_hom
    (M N : (finiteProjectiveModules R).FullSubcategory) :
    (μ (finiteProjectiveEquiv R).functor M N).hom = μ (tilde.functor R) M.obj N.obj :=
  (rfl)

/-- The underlying oplax unit comparison is that of the associated-sheaf functor. -/
@[simp]
theorem finiteProjectiveEquiv_functor_η_hom :
    (η (finiteProjectiveEquiv R).functor).hom = η (tilde.functor R) :=
  (rfl)

/-- The underlying oplax tensor comparison is that of the associated-sheaf functor. -/
@[simp]
theorem finiteProjectiveEquiv_functor_δ_hom
    (M N : (finiteProjectiveModules R).FullSubcategory) :
    (δ (finiteProjectiveEquiv R).functor M N).hom = δ (tilde.functor R) M.obj N.obj :=
  (rfl)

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
  rw [show ε (finiteProjectiveEquiv R).inverse =
      (finiteProjectiveEquiv R).unitIso.hom.app _ ≫
        (finiteProjectiveEquiv R).inverse.map (η (finiteProjectiveEquiv R).functor) from rfl,
    ObjectProperty.FullSubcategory.comp_hom, finiteProjectiveEquiv_unitIso_hom_app_hom,
    finiteProjectiveEquiv_inverse_map_hom, finiteProjectiveEquiv_functor_η_hom]
  rfl

/-- The underlying tensor comparison of global sections on finite locally free sheaves is that of
`moduleSpecΓFunctor`. -/
@[simp]
theorem finiteProjectiveEquiv_inverse_μ_hom (E F : FiniteLocallyFreeSheaf (Spec R)) :
    (μ (finiteProjectiveEquiv R).inverse E F).hom =
      μ (moduleSpecΓFunctor (R := R)) E.obj F.obj := by
  -- The inverse tensor comparison uses the unit, the forward δ and both counit components.
  rw [show μ (finiteProjectiveEquiv R).inverse E F =
      (finiteProjectiveEquiv R).unitIso.hom.app _ ≫
        (finiteProjectiveEquiv R).inverse.map
          (δ (finiteProjectiveEquiv R).functor _ _ ≫
            ((finiteProjectiveEquiv R).counitIso.hom.app E ⊗ₘ
              (finiteProjectiveEquiv R).counitIso.hom.app F)) from rfl,
    ObjectProperty.FullSubcategory.comp_hom, finiteProjectiveEquiv_unitIso_hom_app_hom,
    finiteProjectiveEquiv_inverse_map_hom, ObjectProperty.FullSubcategory.comp_hom,
    finiteProjectiveEquiv_functor_δ_hom]
  rfl

/-- The inverse unit comparison of global sections on finite locally free sheaves. -/
@[simp]
theorem finiteProjectiveEquiv_inverse_η_hom :
    (η (finiteProjectiveEquiv R).inverse).hom =
      inv (ε (finiteProjectiveEquiv R).inverse).hom := by
  rw [← Functor.Monoidal.inv_ε, ObjectProperty.hom_inv]

/-- The inverse tensor comparison of global sections on finite locally free sheaves. -/
@[simp]
theorem finiteProjectiveEquiv_inverse_δ_hom (E F : FiniteLocallyFreeSheaf (Spec R)) :
    (δ (finiteProjectiveEquiv R).inverse E F).hom =
      inv (μ (finiteProjectiveEquiv R).inverse E F).hom := by
  rw [← Functor.Monoidal.inv_μ, ObjectProperty.hom_inv]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
