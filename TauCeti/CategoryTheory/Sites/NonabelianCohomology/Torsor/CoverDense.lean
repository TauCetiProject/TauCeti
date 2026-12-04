/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Torsor morphisms from a cover-dense full subcategory

An equivariant presheaf morphism on a cover-dense full subcategory extends to a morphism
of torsors. Equivariance of the extension follows from separation on the covering sieves.
-/

public noncomputable section

open Opposite

namespace CategoryTheory.Sheaf.Torsor

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} {P Q : Torsor G}
  (W : ObjectProperty C) [W.ι.IsCoverDense J]
  (α : W.ι.op ⋙ P.sheaf.obj ⟶ W.ι.op ⋙ Q.sheaf.obj)
  (hα : ∀ (V : W.FullSubcategory) (a : G.obj.obj (op V.obj)) (p : P.sheaf.obj.obj (op V.obj)),
    let q : Q.sheaf.obj.obj (op V.obj) := α.app (op V) p
    α.app (op V) (a • p) = a • q)

/-- An equivariant map on a cover-dense full subcategory extends to a morphism of torsors. -/
def homOfCoverDense : P ⟶ Q := by
  let φ := Functor.IsCoverDense.Types.presheafHom α
  refine ⟨ObjectProperty.homMk φ, fun U a p ↦ ?_⟩
  -- Evaluate the underlying natural transformation of the torsor morphism.
  change φ.app U (a • p) = a • φ.app U p
  apply Functor.IsCoverDense.ext W.ι Q.sheaf U.unop
  intro V f
  have h (q : P.sheaf.obj.obj U) :
      Q.sheaf.obj.map f.op (φ.app U q) = α.app (op V) (P.sheaf.obj.map f.op q) :=
    Functor.IsCoverDense.Types.appHom_restrict α f.op q
  rw [h, Q.map_smul, h, P.map_smul]
  exact hα V _ _

/-- On restriction to an object of the cover-dense subcategory, the extended morphism agrees
with the original map on the restricted section. -/
theorem homOfCoverDense_app_restrict {U : C} {V : W.FullSubcategory} (f : V.obj ⟶ U)
    (p : P.sheaf.obj.obj (op U)) :
    Q.sheaf.obj.map f.op ((homOfCoverDense W α hα).hom.hom.app (op U) p) =
      α.app (op V) (P.sheaf.obj.map f.op p) :=
  Functor.IsCoverDense.Types.appHom_restrict α f.op p

end CategoryTheory.Sheaf.Torsor
