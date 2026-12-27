/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ToSheaf

/-!
# Inverse images of the underlying abelian sheaves of associated modules

For a ring map `φ : A ⟶ B`, the inverse image of the underlying abelian sheaf of `M~` maps
naturally to the underlying abelian sheaf of `(B ⊗[A] M)~`. This combines the comparison from
abelian inverse image to module pullback with the affine pullback isomorphism
`tildeFunctorCompPullbackIso`. On global sections it sends the section associated with `m` to
the section associated with `1 ⊗ m`.

The comparison allows the action of extension of scalars on module Ext classes to be compared
with geometric pullback on sheaf cohomology, including cohomology with closed supports.
-/

public section

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct ChangeOfRings

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

noncomputable section

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

/-- The natural map from the abelian inverse image of `M~` to the underlying abelian sheaf of
the associated sheaf of the extension of scalars of `M`. -/
def tildeSheafPullbackComparison :
    (tilde.functor A ⋙ Scheme.Modules.toSheaf (Spec A)) ⋙
        (Opens.map (Spec.map φ).base).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology (Spec A)) (Opens.grothendieckTopology (Spec B)) ⟶
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor B ⋙ Scheme.Modules.toSheaf (Spec B) :=
  Functor.whiskerLeft (tilde.functor A) (Scheme.Hom.toSheafPullbackComparison (Spec.map φ)) ≫
    Functor.whiskerRight (tildeFunctorCompPullbackIso φ).hom (Scheme.Modules.toSheaf (Spec B))

/-- At a module, the comparison is the map from abelian inverse image to module pullback,
followed by the affine pullback isomorphism. -/
@[simp]
lemma tildeSheafPullbackComparison_app (M : ModuleCat.{u} A) :
    (tildeSheafPullbackComparison φ).app M =
      (Scheme.Hom.toSheafPullbackComparison (Spec.map φ)).app (tilde M) ≫
        (Scheme.Modules.toSheaf (Spec B)).map ((tildeFunctorCompPullbackIso φ).hom.app M) :=
  (rfl)

/-- On global sections, the abelian inverse-image comparison sends the associated section of
`m` through the adjunction unit to the associated section of `1 ⊗ m`. -/
lemma tildeSheafPullbackComparison_unit_toOpen (M : ModuleCat.{u} A) (m : M) :
    ((tildeSheafPullbackComparison φ).app M).hom.app (op ⊤)
        ((((Opens.map (Spec.map φ).base).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology (Spec A)) (Opens.grothendieckTopology (Spec B))).unit.app
          ((Scheme.Modules.toSheaf (Spec A)).obj (tilde M))).hom.app (op ⊤)
            (tilde.toOpen M ⊤ m)) =
      tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj M) ⊤ ((1 : B) ⊗ₜ[A, φ.hom] m) := by
  -- Evaluate the two components of the comparison on the same underlying section.
  dsimp only [tildeSheafPullbackComparison, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  -- `erw` also identifies the sections of the underlying abelian sheaf with those of the
  -- associated module sheaf; ordinary rewriting does not unfold those coefficient functors.
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg
    (fun s ↦ (((Scheme.Modules.toSheaf (Spec B)).map
      ((tildeFunctorCompPullbackIso φ).hom.app M)).hom.app (op ⊤)) s)
    (((Spec.map φ).toSheafPullbackComparison_unit_apply (tilde M) ⊤
      (tilde.toOpen M ⊤ m)).trans
        ((Spec.map φ).pullbackSections_apply (tilde M) ⊤ (tilde.toOpen M ⊤ m)))).trans ?_
  exact tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ M m

end

end TauCeti.AlgebraicGeometry
