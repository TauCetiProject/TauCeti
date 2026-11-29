/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Bifunctors preserving monomorphisms in one variable

Let `T : A ⥤ D ⥤ E` be a bifunctor. The objects `M` of `A` for which `T.obj M` preserves
monomorphisms are closed under coproducts preserved by `T`, provided coproducts of monomorphisms
are monomorphisms in `E`, and under retracts. Since a projective object is a retract of a
coproduct of copies of a separator, it then suffices to check the separator.

## Main results

* `CategoryTheory.Functor.preservesMonomorphisms_obj_sigma`: closure under coproducts.
* `CategoryTheory.Functor.preservesMonomorphisms_obj_of_projective`: if `T.obj G` preserves
  monomorphisms for a separator `G`, then so does `T.obj P` for every projective `P`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {A D E : Type*} [Category* A] [Category* D] [Category* E]

/-- Let `T : A ⥤ D ⥤ E` preserve, in its first variable, the coproduct of a family `M`, and let
coproducts of monomorphisms in `E` be monomorphisms. If each `T.obj (M i)` preserves
monomorphisms, then so does `T.obj (∐ M)`. -/
theorem preservesMonomorphisms_obj_sigma (T : A ⥤ D ⥤ E) {ι : Type*} (M : ι → A)
    [HasCoproduct M] [HasCoproductsOfShape ι E]
    [(MorphismProperty.monomorphisms E).IsStableUnderCoproductsOfShape ι]
    [∀ X : D, PreservesColimit (Discrete.functor M) (T.flip.obj X)]
    [∀ i, (T.obj (M i)).PreservesMonomorphisms] :
    (T.obj (∐ M)).PreservesMonomorphisms where
  preserves {X Y} f _ := by
    have h : sigmaComparison (T.flip.obj X) M ≫ (T.obj (∐ M)).map f =
        (Limits.Sigma.map fun i ↦ (T.obj (M i)).map f :
          (∐ fun i ↦ (T.flip.obj X).obj (M i)) ⟶ ∐ fun i ↦ (T.flip.obj Y).obj (M i)) ≫
            sigmaComparison (T.flip.obj Y) M :=
      Sigma.hom_ext _ _ fun i ↦ by
        rw [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map_assoc, ι_comp_sigmaComparison]
        exact ((T.map (Sigma.ι M i)).naturality f).symm
    rw [← IsIso.eq_inv_comp] at h
    rw [h]
    infer_instance

/-- Let `G` be a separator of `A` and `P` a projective object. If `T.obj G` preserves
monomorphisms, `T` preserves in its first variable the coproduct of copies of `G` indexed by
`G ⟶ P`, and coproducts of monomorphisms of this shape in `E` are monomorphisms, then `T.obj P`
preserves monomorphisms. -/
theorem preservesMonomorphisms_obj_of_projective (T : A ⥤ D ⥤ E) {G : A} (hG : IsSeparator G)
    (P : A) [Projective P] [HasCoproduct fun _ : G ⟶ P ↦ G] [HasCoproductsOfShape (G ⟶ P) E]
    [(MorphismProperty.monomorphisms E).IsStableUnderCoproductsOfShape (G ⟶ P)]
    [∀ X : D, PreservesColimit (Discrete.functor fun _ : G ⟶ P ↦ G) (T.flip.obj X)]
    [(T.obj G).PreservesMonomorphisms] :
    (T.obj P).PreservesMonomorphisms :=
  have := preservesMonomorphisms_obj_sigma T fun _ : G ⟶ P ↦ G
  .ofRetract ((Projective.retractSigmaOfIsSeparator hG P).map T)

end CategoryTheory.Functor
