/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

/-!
# Exact pairings under strong monoidal functors

A strong monoidal functor `F : C ⥤ D` carries an exact pairing `ExactPairing X Y` in `C` to an
exact pairing `ExactPairing (F.obj X) (F.obj Y)` in `D`: its evaluation and coevaluation are the
images of those of `(X, Y)`, conjugated by the unit and tensor comparisons of `F`
(`CategoryTheory.Functor.mapExactPairing`). In particular, a strong monoidal functor preserves
objects with a left or right dual (`CategoryTheory.Functor.mapHasLeftDual` and
`CategoryTheory.Functor.mapHasRightDual`).

Since right duals are unique up to unique isomorphism, the image `F.obj Xᘁ` of a right dual of
`X` is canonically isomorphic to the right dual `(F.obj X)ᘁ` of its image
(`CategoryTheory.Functor.mapRightDualIso`). These comparisons are natural with respect to adjoint
mates, are identities for the identity functor, and compose along a composite of functors. They
are the comparisons against which a monoidal functor between pivotal categories is required to
preserve the pivotal structure. They are also natural in the functor: a monoidal natural
transformation `τ : F ⟶ G` satisfies `τ_{Xᘁ} ≫ δ^G_X ≫ (τ_X)ᘁ = δ^F_X` and
`(τ_X)ᘁ ≫ (δ^F_X)⁻¹ ≫ τ_{Xᘁ} = (δ^G_X)⁻¹`. Likewise the image
`F.obj (ᘁY)` of a left dual of `Y` is canonically isomorphic to the left dual `ᘁ(F.obj Y)`
(`CategoryTheory.Functor.mapLeftDualIso`), characterized through the two evaluations.

Between right rigid categories, applying the comparison twice gives the bidual comparison
`κ_X = δ_{Xᘁ} ≫ ((δ_X)ᘁ)⁻¹ : F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ`
(`CategoryTheory.Functor.mapDoubleRightDualIso`). It is natural in `X`, so it assembles into a
natural isomorphism `doubleRightDualFunctor C ⋙ F ≅ F ⋙ doubleRightDualFunctor D`. It is the
identity for the identity functor, satisfies `κ^{F ⋙ G}_X = G.map κ^F_X ≫ κ^G_{F X}` for a
composite, and commutes with monoidal natural isomorphisms. It is the comparison along which a
braided functor preserves Drinfeld isomorphisms and a pivotal functor preserves pivotal
structures.

Consequently, if `Y` has a left dual `X` and both `Y` and `F.obj Y` are closed, then the
internal Hom comparison `F.obj (Y ⟶[C] B) ⟶ (F.obj Y ⟶[D] F.obj B)` of `F` is an isomorphism
(`CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing`): `TauCeti.ihomIsoTensorLeft`
identifies its source with `F.obj (X ⊗ B)` through the pairing in `C`, and its target with
`F.obj X ⊗ F.obj B` through the image pairing in `D`.

A strong monoidal functor also carries the dual-tensor comparison
`TauCeti.dualTensorIhom Y : (Y ⟶[C] 𝟙_ C) ⊗ Z ⟶ (Y ⟶[C] Z)` to the dual-tensor comparison of
`F.obj Y`, up to its internal Hom comparisons
(`CategoryTheory.Functor.map_dualTensorIhom_app_comp_ihomComparison`). So when those
comparisons are invertible, invertibility of the dual-tensor comparison of `F.obj Y` reflects
back to the image of that of `Y` (`CategoryTheory.Functor.isIso_map_dualTensorIhom_app`). For
restriction of sheaves of modules to the members of a cover, this is how the dual-tensor
comparison, and hence dualizability, is checked locally.

A strong monoidal functor `F` *sends a self-duality* `ExactPairing g g` to a self-duality
`ExactPairing V V` along an isomorphism `e : F.obj g ≅ V` when the coevaluation and evaluation of
`V` are the images of those of `g`, transported along `e` and the comparisons of `F`
(`TauCeti.SendsSelfDuality`). This is the condition in universal properties of monoidal
categories presented by self-dual generators.

A strong monoidal functor from a rigid category to a right rigid one preserves epimorphisms
exactly when it preserves monomorphisms
(`CategoryTheory.Functor.preservesEpimorphisms_of_preservesMonomorphisms` and
`CategoryTheory.Functor.preservesMonomorphisms_of_preservesEpimorphisms`). So a left exact tensor
functor between rigid abelian categories is exact.

The dual transfers are the forward counterparts of Mathlib's
`CategoryTheory.hasLeftDualOfEquivalence` and `CategoryTheory.hasRightDualOfEquivalence` in
`Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence`, which pull duals back along a monoidal
equivalence.

## Main declarations

* `CategoryTheory.Functor.map_rightMate_of_evaluation` and
  `CategoryTheory.Functor.map_leftMate_of_evaluation` transport mates along a lax monoidal
  functor when the evaluations agree after applying the tensor and unit maps.
* `CategoryTheory.Functor.map_rightAdjointMate` and `CategoryTheory.Functor.map_leftAdjointMate`:
  a strong monoidal functor sends the adjoint mates `fᘁ` and `ᘁf` to the mates of the image of `f`
  for the image pairings.
* `CategoryTheory.Functor.mapExactPairing`: the image of an exact pairing under a strong monoidal
  functor, with evaluation and coevaluation computed by
  `CategoryTheory.Functor.mapExactPairing_evaluation` and
  `CategoryTheory.Functor.mapExactPairing_coevaluation`, and computed for composites by
  `CategoryTheory.Functor.mapExactPairing_comp`;
* `CategoryTheory.Functor.mapExactPairing_unit_coevaluation` and
  `CategoryTheory.Functor.mapExactPairing_unit_evaluation`: the image of the pairing of the unit
  with itself, in terms of the unit comparison of `F`;
* `CategoryTheory.Functor.tensorHom_δ_comp_tensor_evaluation`: `F` carries the evaluation of a
  tensor product pairing to that of the image pairings;
* `CategoryTheory.Functor.map_tensorLeftAdjunction_counit_app`: `F` carries the counit of the
  adjunction attached to an exact pairing to the counit for the image pairing;
* `CategoryTheory.Functor.map_inv_tensorHom_map_leftAdjointMate_hom_comp_evaluation`: for
  `u : R ≅ 𝟙_ C`, the images of `u.inv` and `ᘁu.hom` pair to the identity of `𝟙_ D` under the
  image of the evaluation of `(ᘁR, R)`;
* `CategoryTheory.Functor.mapHasLeftDual` and `CategoryTheory.Functor.mapHasRightDual`: the image
  of an object with a left or right dual has the image of that dual as a dual;
* `CategoryTheory.Functor.nonempty_hasRightDual_of_essImage`: if every object of `C` has a right
  dual, then so does every object in the essential image of `F`;
* `CategoryTheory.Functor.mapRightDualIso`: the comparison `F.obj Xᘁ ≅ (F.obj X)ᘁ`, characterized
  by `CategoryTheory.Functor.mapRightDualIso_hom_whiskerRight_evaluation`, natural by
  `CategoryTheory.Functor.mapRightDualIso_hom_naturality`, and computed for identities and
  composites by `CategoryTheory.Functor.mapRightDualIso_id` and
  `CategoryTheory.Functor.mapRightDualIso_comp`; as a mate of the identity it is
  `CategoryTheory.Functor.mapRightDualIso_hom_eq_rightMate`;
* `CategoryTheory.Functor.preservesEpimorphisms_of_preservesMonomorphisms` and
  `CategoryTheory.Functor.preservesMonomorphisms_of_preservesEpimorphisms`: from a rigid category
  to a right rigid one, `F` preserves epimorphisms exactly when it preserves monomorphisms;
* `CategoryTheory.Functor.rightDualIso_eq_mapIso`: `F` carries the comparison between two right
  duals of `X` to the comparison between right duals of `F.obj X` evaluating through the images;
* `CategoryTheory.Functor.rightDualIso_tensor_eq_mapIso`: likewise for the comparison between a
  right dual of `X₁ ⊗ X₂` and the tensor product of right duals of `X₂` and `X₁`;
* `CategoryTheory.Functor.mapLeftDualIso`: the comparison `F.obj (ᘁY) ≅ ᘁ(F.obj Y)`,
  characterized by `CategoryTheory.Functor.whiskerLeft_mapLeftDualIso_hom_evaluation`, with its
  inverse compatible with coevaluation by
  `CategoryTheory.Functor.coevaluation_mapLeftDualIso_inv_whiskerRight`, computed for composites
  by `CategoryTheory.Functor.mapLeftDualIso_comp`, and expressed as a left mate of the identity
  by `CategoryTheory.Functor.mapLeftDualIso_hom_eq_leftMate`;
* `CategoryTheory.NatTrans.app_comp_mapRightDualIso_hom_comp_rightAdjointMate` and
  `CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom`: the comparison is natural with respect to
  monoidal natural transformations and isomorphisms;
* `CategoryTheory.NatTrans.app_comp_rightMate_app`, `CategoryTheory.NatTrans.rightMate_app_comp_app`
  and their left-mate counterparts: the component of such a transformation at one member of an
  exact pairing is inverse to the mate of its component at the other member, with respect to the
  image pairings. So `CategoryTheory.NatTrans.app_right_eq_of_app_left_eq` and
  `CategoryTheory.NatTrans.app_left_eq_of_app_right_eq`: two such transformations which agree at
  one member of an exact pairing agree at the other;
* `TauCeti.doubleRightDualFunctor_mapRightDualIso`: the comparison is the identity for the double
  right dual functor, so that `CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom` specializes to
  the Freyd–Yetter identity `CategoryTheory.Iso.hom_app_rightDual` for a monoidal natural
  isomorphism from the identity to the fourth right dual functor, and to
  `CategoryTheory.Iso.hom_app_rightDual_of_doubleRightDual` for one to the double right dual
  functor;
* `TauCeti.doubleRightDualFunctor_mapExactPairing`: the double right dual functor carries the chosen
  pairing `(X, Xᘁ)` to the chosen pairing of `Xᘁᘁ`, and
  `TauCeti.doubleRightDualFunctor_comp_mapExactPairing`, its form after a further strong monoidal
  functor;
* `CategoryTheory.Functor.mapDoubleRightDualIso`: the bidual comparison
  `F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ`, characterized by
  `CategoryTheory.Functor.mapDoubleRightDualIso_hom_whiskerRight_evaluation`, natural by
  `CategoryTheory.Functor.mapDoubleRightDualIso_hom_naturality` and
  `CategoryTheory.Iso.hom_app_comp_mapDoubleRightDualIso_hom`, and computed for identities and
  composites by `CategoryTheory.Functor.mapDoubleRightDualIso_id` and
  `CategoryTheory.Functor.mapDoubleRightDualIso_comp`;
* `CategoryTheory.Functor.mapDoubleRightDualNatIso`: the bidual comparisons as a natural
  isomorphism `doubleRightDualFunctor C ⋙ F ≅ F ⋙ doubleRightDualFunctor D`;
* `CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing`: the internal Hom comparison of
  a strong monoidal functor is invertible at an object with a left dual;
* `CategoryTheory.Functor.map_dualTensorIhom_app_comp_ihomComparison` and
  `CategoryTheory.Functor.isIso_map_dualTensorIhom_app`: the dual-tensor comparison under a
  strong monoidal functor;
* `TauCeti.SendsSelfDuality`: a strong monoidal functor sends one self-duality to another
  along an isomorphism, preserved by composition (`TauCeti.SendsSelfDuality.comp`) and by passing
  to the inverse of a monoidal equivalence (`TauCeti.SendsSelfDuality.inverse`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
section Mate

variable (F : C ⥤ D) [F.LaxMonoidal] (u : F.obj (𝟙_ C) ⟶ 𝟙_ D)
    {X X' Y Y' : C}

/-- A lax monoidal functor preserves right mates when both evaluations are transported
by the tensor comparison and the same map from the image of the unit. -/
theorem map_rightMate_of_evaluation (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (qX : ExactPairing (F.obj X) (F.obj X')) (qY : ExactPairing (F.obj Y) (F.obj Y'))
    (hX : ε_ (F.obj X) (F.obj X') = μ F X' X ≫ F.map (ε_ X X') ≫ u)
    (hY : ε_ (F.obj Y) (F.obj Y') = μ F Y' Y ≫ F.map (ε_ Y Y') ≫ u) (f : X ⟶ Y) :
    F.map (ExactPairing.rightMate pX pY f) = ExactPairing.rightMate qX qY (F.map f) := by
  apply ExactPairing.rightHom_ext (X := F.obj X)
  rw [ExactPairing.rightMate_comp_evaluation, hX, hY, μ_natural_left_assoc,
    μ_natural_right_assoc, ← F.map_comp_assoc, ExactPairing.rightMate_comp_evaluation,
    F.map_comp, Category.assoc]

/-- A lax monoidal functor preserves left mates under the same compatibility of evaluations. -/
theorem map_leftMate_of_evaluation (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
    (qX : ExactPairing (F.obj X') (F.obj X)) (qY : ExactPairing (F.obj Y') (F.obj Y))
    (hX : ε_ (F.obj X') (F.obj X) = μ F X X' ≫ F.map (ε_ X' X) ≫ u)
    (hY : ε_ (F.obj Y') (F.obj Y) = μ F Y Y' ≫ F.map (ε_ Y' Y) ≫ u) (f : X ⟶ Y) :
    F.map (ExactPairing.leftMate pX pY f) = ExactPairing.leftMate qX qY (F.map f) := by
  have h := F.map_rightMate_of_evaluation u pY pX qY qX hY hX (ExactPairing.leftMate pX pY f)
  rw [ExactPairing.rightMate_leftMate] at h
  rw [h, ExactPairing.leftMate_rightMate]

end Mate

variable (F : C ⥤ D) [F.Monoidal]

/-- The image of an exact pairing under a strong monoidal functor `F`. The evaluation of
`(F.obj X, F.obj Y)` is the image of the evaluation of `(X, Y)`, preceded by the tensor
comparison and followed by the inverse unit comparison; dually for the coevaluation. -/
@[instance_reducible]
def mapExactPairing (X Y : C) [ExactPairing X Y] : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    -- Expand the image of the zigzag identity of `(X, Y)` through the comparisons of `F`.
    have h := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
    simp only [Functor.map_comp, map_whiskerLeft, map_associator_inv, map_whiskerRight,
      map_rightUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc, cancel_epi] at h
    rw [← cancel_mono (ε F ▷ F.obj Y ≫ μ F (𝟙_ C) Y)]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, whiskerRight_η_ε_assoc, h, whiskerLeft_ε_η_assoc]
  evaluation_coevaluation' := by
    -- Expand the image of the zigzag identity of `(X, Y)` through the comparisons of `F`.
    have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
    simp only [Functor.map_comp, map_whiskerLeft, map_associator, map_whiskerRight,
      map_leftUnitor, map_rightUnitor_inv, Category.assoc, μ_δ_assoc, cancel_epi] at h
    rw [← cancel_mono (F.obj X ◁ ε F ≫ μ F X (𝟙_ C))]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, whiskerLeft_η_ε_assoc, h, whiskerRight_ε_η_assoc]

variable {F}

/-- The evaluation of the image of an exact pairing under a strong monoidal functor. -/
@[simp]
theorem mapExactPairing_evaluation (X Y : C) [ExactPairing X Y] :
    @ExactPairing.evaluation D _ _ (F.obj X) (F.obj Y) (F.mapExactPairing X Y) =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F :=
  (rfl)

/-- The coevaluation of the image of an exact pairing under a strong monoidal functor. -/
@[simp]
theorem mapExactPairing_coevaluation (X Y : C) [ExactPairing X Y] :
    @ExactPairing.coevaluation D _ _ (F.obj X) (F.obj Y) (F.mapExactPairing X Y) =
      ε F ≫ F.map (η_ X Y) ≫ δ F X Y :=
  (rfl)

/-- The image pairing of an exact pairing under a composite of strong monoidal functors is the
image under the second functor of its image pairing under the first. -/
theorem mapExactPairing_comp {E : Type*} [Category* E] [MonoidalCategory E] (F : C ⥤ D)
    [F.Monoidal] (G : D ⥤ E) [G.Monoidal] (X Y : C) [ExactPairing X Y] :
    (F ⋙ G).mapExactPairing X Y =
      @Functor.mapExactPairing _ _ _ _ _ _ G _ _ _ (F.mapExactPairing X Y) := by
  apply ExactPairing.ext_of_evaluation_eq
  rw [mapExactPairing_evaluation]
  -- The evaluation of the iterated image pairing is stated for the instance `F.mapExactPairing`,
  -- which `rw` does not find behind the objects `(F ⋙ G).obj X`.
  erw [mapExactPairing_evaluation (F := G), mapExactPairing_evaluation (F := F)]
  simp

/-- A strong monoidal functor sends a right mate to the right mate for the image pairings. -/
theorem map_rightMate (F : C ⥤ D) [F.Monoidal] {X X' Y Y' : C}
    (pX : ExactPairing X X') (pY : ExactPairing Y Y') (f : X ⟶ Y) :
    F.map (ExactPairing.rightMate pX pY f) =
      ExactPairing.rightMate (F.mapExactPairing X X') (F.mapExactPairing Y Y') (F.map f) :=
  F.map_rightMate_of_evaluation (η F) pX pY _ _ (mapExactPairing_evaluation X X')
    (mapExactPairing_evaluation Y Y') f

/-- A strong monoidal functor sends the right adjoint mate `fᘁ` to the right mate of the image of
`f` for the image pairings. -/
theorem map_rightAdjointMate (F : C ⥤ D) [F.Monoidal] {X Y : C} [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) :
    F.map (fᘁ) =
      ExactPairing.rightMate (F.mapExactPairing X Xᘁ) (F.mapExactPairing Y Yᘁ) (F.map f) := by
  rw [TauCeti.rightAdjointMate_eq_rightMate, F.map_rightMate]

/-- A strong monoidal functor sends a left mate to the left mate for the image pairings. -/
theorem map_leftMate (F : C ⥤ D) [F.Monoidal] {X X' Y Y' : C}
    (pX : ExactPairing X' X) (pY : ExactPairing Y' Y) (f : X ⟶ Y) :
    F.map (ExactPairing.leftMate pX pY f) =
      ExactPairing.leftMate (F.mapExactPairing X' X) (F.mapExactPairing Y' Y) (F.map f) :=
  F.map_leftMate_of_evaluation (η F) pX pY _ _ (mapExactPairing_evaluation X' X)
    (mapExactPairing_evaluation Y' Y) f

/-- A strong monoidal functor sends the left adjoint mate `ᘁf` to the left mate of the image of `f`
for the image pairings. -/
theorem map_leftAdjointMate (F : C ⥤ D) [F.Monoidal] {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) :
    F.map (ᘁf) =
      ExactPairing.leftMate (F.mapExactPairing (ᘁX) X) (F.mapExactPairing (ᘁY) Y) (F.map f) := by
  rw [TauCeti.leftAdjointMate_eq_leftMate, F.map_leftMate]

/-- The image of the unit pairing `(𝟙_ C, 𝟙_ C)` under `F` has as coevaluation the inverse right
unitor followed by the tensor square of the unit comparison of `F`. -/
theorem mapExactPairing_unit_coevaluation :
    @ExactPairing.coevaluation D _ _ (F.obj (𝟙_ C)) (F.obj (𝟙_ C))
        (F.mapExactPairing (𝟙_ C) (𝟙_ C)) = (ρ_ (𝟙_ D)).inv ≫ (ε F ⊗ₘ ε F) := by
  rw [mapExactPairing_coevaluation, TauCeti.ExactPairing.unit_coevaluation, map_rightUnitor_inv]
  simp [tensorHom_def]

/-- The image of the unit pairing `(𝟙_ C, 𝟙_ C)` under `F` has as evaluation the tensor square of
the inverse unit comparison of `F` followed by the right unitor. -/
theorem mapExactPairing_unit_evaluation :
    @ExactPairing.evaluation D _ _ (F.obj (𝟙_ C)) (F.obj (𝟙_ C))
        (F.mapExactPairing (𝟙_ C) (𝟙_ C)) = (η F ⊗ₘ η F) ≫ (ρ_ (𝟙_ D)).hom := by
  rw [mapExactPairing_evaluation, TauCeti.ExactPairing.unit_evaluation, map_rightUnitor]
  simp [tensorHom_def']

/-- **A strong monoidal functor carries the evaluation of a tensor product pairing to that of the
image pairings**: if exact pairings `q₁` of `(F.obj X₁, F.obj Y₁)` and `q₂` of
`(F.obj X₂, F.obj Y₂)` evaluate through the images of the evaluations of `(X₁, Y₁)` and
`(X₂, Y₂)`, then so does their tensor product pairing, up to the tensor comparisons of `F`. -/
theorem tensorHom_δ_comp_tensor_evaluation {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (q₁ : ExactPairing (F.obj X₁) (F.obj Y₁))
    (q₂ : ExactPairing (F.obj X₂) (F.obj Y₂))
    (h₁ : @ExactPairing.evaluation _ _ _ _ _ q₁ = μ F Y₁ X₁ ≫ F.map (ε_ X₁ Y₁) ≫ η F)
    (h₂ : @ExactPairing.evaluation _ _ _ _ _ q₂ = μ F Y₂ X₂ ≫ F.map (ε_ X₂ Y₂) ≫ η F) :
    (δ F Y₂ Y₁ ⊗ₘ δ F X₁ X₂) ≫ ε_ (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁) =
      μ F (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) ≫ F.map (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) ≫ η F := by
  rw [ExactPairing.tensor_evaluation_eq_comp, ExactPairing.tensor_evaluation_eq_comp, h₁, h₂]
  simp only [Functor.map_comp, map_associator, map_whiskerLeft, map_whiskerRight,
    map_associator_inv, map_leftUnitor, Category.assoc, μ_δ_assoc]
  -- Both sides are now composites of whiskered tensor comparisons of `F`, which cancel.
  simp only [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    associator_naturality_right_assoc, μ_δ_assoc, MonoidalCategory.comp_whiskerRight]

/-- A strong monoidal functor carries the counit of the adjunction `tensorLeft Y ⊣ tensorLeft X`
attached to an exact pairing `ExactPairing X Y` to the counit for the image pairing
`F.mapExactPairing X Y`, preceded by the tensor comparisons of `F`. -/
theorem map_tensorLeftAdjunction_counit_app (X Y : C) [ExactPairing X Y] (T : C) :
    letI := F.mapExactPairing X Y
    F.map ((tensorLeftAdjunction X Y).counit.app T) =
      δ F Y (X ⊗ T) ≫ F.obj Y ◁ δ F X T ≫
        (tensorLeftAdjunction (F.obj X) (F.obj Y)).counit.app (F.obj T) := by
  simp only [TauCeti.tensorLeftAdjunction_counit_app]
  -- Reassociate the two tensor comparisons to cancel the image of the associator.
  rw [δ_comp_whiskerLeft_δ_assoc, Iso.hom_inv_id_assoc]
  -- Expand the image evaluation and cancel the tensor comparison on the pairing.
  rw [← comp_whiskerRight_assoc, mapExactPairing_evaluation, δ_μ_assoc]
  -- Move the image of evaluation through the remaining comparison and apply unit coherence.
  rw [comp_whiskerRight_assoc, δ_natural_left_assoc, left_unitality_hom]
  simp only [Functor.map_comp]

variable (F) in
/-- For an isomorphism `u : R ≅ 𝟙_ C`, the images of `u.inv : 𝟙_ C ⟶ R` and of the left adjoint
mate `ᘁu.hom : 𝟙_ C ⟶ ᘁR`, preceded by the unit comparison of `F`, pair to the identity of `𝟙_ D`
under the image of the evaluation of `(ᘁR, R)`. This is the image under `F` of
`CategoryTheory.Iso.hom_tensorHom_leftAdjointMate_inv_comp_evaluation` for `u.symm`. -/
@[reassoc]
theorem map_inv_tensorHom_map_leftAdjointMate_hom_comp_evaluation {R : C} [HasLeftDual R]
    (u : R ≅ 𝟙_ C) :
    (λ_ (𝟙_ D)).inv ≫ ((ε F ≫ F.map u.inv) ⊗ₘ (ε F ≫ F.map (ᘁu.hom))) ≫
      μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F = 𝟙 (𝟙_ D) := by
  calc
    _ = ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (u.inv ⊗ₘ (ᘁu.hom)) ≫ ε_ (ᘁR : C) R) ≫ η F := by
      simp only [tensorHom_def, Functor.map_comp, map_leftUnitor_inv, map_whiskerRight,
        map_whiskerLeft, Category.assoc, μ_δ_assoc, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_comp]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
    _ = _ := by
      rw [← u.symm_hom, ← u.symm_inv, u.symm.hom_tensorHom_leftAdjointMate_inv_comp_evaluation]
      -- The chosen left dual of the unit is the unit itself.
      dsimp only [HasLeftDual.leftDual]
      rw [TauCeti.ExactPairing.unit_evaluation]
      simp [unitors_inv_equal]

variable (F)

/-- A strong monoidal functor carries an object with a left dual to an object with a left dual,
the image of the dual. Not an instance: the dual it produces depends on `F`, and several functors
may have the same object as a value. -/
@[instance_reducible]
def mapHasLeftDual (Y : C) [HasLeftDual Y] : HasLeftDual (F.obj Y) where
  leftDual := F.obj (ᘁY)
  exact := F.mapExactPairing (ᘁY) Y

/-- A strong monoidal functor carries an object with a right dual to an object with a right
dual, the image of the dual. Not an instance, for the reason given on
`CategoryTheory.Functor.mapHasLeftDual`. -/
@[instance_reducible]
def mapHasRightDual (X : C) [HasRightDual X] : HasRightDual (F.obj X) where
  rightDual := F.obj (Xᘁ)
  exact := F.mapExactPairing X (Xᘁ)

variable {F}

/-- The left dual of `F.obj Y` produced by `CategoryTheory.Functor.mapHasLeftDual` is the image
of the left dual of `Y`. -/
@[simp]
theorem mapHasLeftDual_leftDual (Y : C) [HasLeftDual Y] :
    @HasLeftDual.leftDual D _ _ (F.obj Y) (F.mapHasLeftDual Y) = F.obj (ᘁY) :=
  (rfl)

/-- The right dual of `F.obj X` produced by `CategoryTheory.Functor.mapHasRightDual` is the image
of the right dual of `X`. -/
@[simp]
theorem mapHasRightDual_rightDual (X : C) [HasRightDual X] :
    @HasRightDual.rightDual D _ _ (F.obj X) (F.mapHasRightDual X) = F.obj (Xᘁ) :=
  (rfl)

variable (F) in
/-- Let `F` be a strong monoidal functor on a category with right duals. Then every object in the
essential image of `F` has a right dual. -/
theorem nonempty_hasRightDual_of_essImage [RightRigidCategory C] {Y : D} (hY : F.essImage Y) :
    Nonempty (HasRightDual Y) := by
  obtain ⟨X, ⟨e⟩⟩ := hY
  let := F.mapExactPairing X Xᘁ
  exact ⟨{ rightDual := F.obj Xᘁ, exact := exactPairingCongrLeft e.symm }⟩

/-! ### The comparison between the image of a dual and the dual of an image -/

variable (F)

/-- The canonical isomorphism `F.obj Xᘁ ≅ (F.obj X)ᘁ` between the image of the right dual of `X`
under a strong monoidal functor and the right dual of `F.obj X`: both are right duals of
`F.obj X`, the first through the image pairing `F.mapExactPairing X Xᘁ`. -/
noncomputable def mapRightDualIso (X : C) [HasRightDual X] [_hFX : HasRightDual (F.obj X)] :
    F.obj Xᘁ ≅ (F.obj X)ᘁ :=
  rightDualIso (F.mapExactPairing X Xᘁ) HasRightDual.exact

variable {F}

/-- Through `F.mapRightDualIso X`, the evaluation of `(F.obj X, (F.obj X)ᘁ)` is the image of the
evaluation of `(X, Xᘁ)`. This characterizes `F.mapRightDualIso X`, by
`CategoryTheory.ExactPairing.rightHom_ext`. -/
@[reassoc]
theorem mapRightDualIso_hom_whiskerRight_evaluation (X : C) [HasRightDual X]
    [_hFX : HasRightDual (F.obj X)] :
    (F.mapRightDualIso X).hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F :=
  ExactPairing.rightDualIso_hom_whiskerRight_evaluation _ _

/-- Through the inverse of `F.mapRightDualIso X`, the coevaluation of `(F.obj X, (F.obj X)ᘁ)` is
the image of the coevaluation of `(X, Xᘁ)`. -/
@[reassoc]
theorem coevaluation_whiskerLeft_mapRightDualIso_inv (X : C) [HasRightDual X]
    [HasRightDual (F.obj X)] :
    η_ (F.obj X) (F.obj X)ᘁ ≫ F.obj X ◁ (F.mapRightDualIso X).inv =
      ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ := by
  rw [mapRightDualIso, ExactPairing.rightDualIso_inv, ExactPairing.coevaluation_comp_rightMate]
  simp

/-- The comparison `F.mapRightDualIso X` is the mate of the identity of `F.obj X`, from the image
pairing `F.mapExactPairing X Xᘁ` to the chosen pairing of `F.obj X`. -/
theorem mapRightDualIso_hom_eq_rightMate (X : C) [HasRightDual X] [HasRightDual (F.obj X)] :
    (F.mapRightDualIso X).hom =
      ExactPairing.rightMate HasRightDual.exact (F.mapExactPairing X Xᘁ) (𝟙 (F.obj X)) := by
  rw [mapRightDualIso, ExactPairing.rightDualIso_hom]

/-- The inverse of the comparison `F.mapRightDualIso X` is the mate of the identity of `F.obj X`,
from the chosen pairing of `F.obj X` to the image pairing `F.mapExactPairing X Xᘁ`. -/
theorem mapRightDualIso_inv_eq_rightMate (X : C) [HasRightDual X] [HasRightDual (F.obj X)] :
    (F.mapRightDualIso X).inv =
      ExactPairing.rightMate (F.mapExactPairing X Xᘁ) HasRightDual.exact (𝟙 (F.obj X)) := by
  rw [mapRightDualIso, ExactPairing.rightDualIso_inv]

/-- Naturality of `F.mapRightDualIso`: it intertwines the image of the mate of `f` with the mate
of the image of `f`. -/
@[reassoc]
theorem mapRightDualIso_hom_naturality {X Y : C} [HasRightDual X] [HasRightDual Y]
    [HasRightDual (F.obj X)] [HasRightDual (F.obj Y)] (f : X ⟶ Y) :
    F.map (fᘁ) ≫ (F.mapRightDualIso X).hom = (F.mapRightDualIso Y).hom ≫ (F.map f)ᘁ := by
  rw [F.map_rightAdjointMate, TauCeti.rightAdjointMate_eq_rightMate, mapRightDualIso,
    mapRightDualIso]
  exact (ExactPairing.rightDualIso_hom_comp_rightMate _ _ _ _ (F.map f)).symm

/-- Naturality of the inverse of `F.mapRightDualIso`. -/
@[reassoc]
theorem mapRightDualIso_inv_naturality {X Y : C} [HasRightDual X] [HasRightDual Y]
    [HasRightDual (F.obj X)] [HasRightDual (F.obj Y)] (f : X ⟶ Y) :
    (F.map f)ᘁ ≫ (F.mapRightDualIso X).inv = (F.mapRightDualIso Y).inv ≫ F.map (fᘁ) := by
  rw [Iso.comp_inv_eq, Category.assoc, mapRightDualIso_hom_naturality, Iso.inv_hom_id_assoc]

variable (F) in
/-- **Duality turns preservation of monomorphisms into preservation of epimorphisms.** A strong
monoidal functor from a rigid category to a right rigid category that preserves monomorphisms also
preserves epimorphisms. -/
theorem preservesEpimorphisms_of_preservesMonomorphisms [LeftRigidCategory C]
    [RightRigidCategory C] [RightRigidCategory D] [F.PreservesMonomorphisms] :
    F.PreservesEpimorphisms where
  preserves {X Y} f _ := by
    have : Mono (fᘁ) := TauCeti.mono_rightAdjointMate f
    have : Mono ((F.map f)ᘁ) := by
      have h := (mapRightDualIso_hom_naturality (F := F) f).symm
      rw [← Iso.eq_inv_comp] at h
      rw [h]
      infer_instance
    exact TauCeti.epi_of_mono_rightAdjointMate (F.map f)

variable (F) in
/-- A strong monoidal functor from a rigid category to a right rigid category that preserves
epimorphisms also preserves monomorphisms, dually to
`CategoryTheory.Functor.preservesEpimorphisms_of_preservesMonomorphisms`. -/
theorem preservesMonomorphisms_of_preservesEpimorphisms [LeftRigidCategory C]
    [RightRigidCategory C] [RightRigidCategory D] [F.PreservesEpimorphisms] :
    F.PreservesMonomorphisms where
  preserves {X Y} f _ := by
    have : Epi (fᘁ) := TauCeti.epi_rightAdjointMate f
    have : Epi ((F.map f)ᘁ) := by
      have h := (mapRightDualIso_hom_naturality (F := F) f).symm
      rw [← Iso.eq_inv_comp] at h
      rw [h]
      infer_instance
    exact TauCeti.mono_of_epi_rightAdjointMate (F.map f)

variable (F) in
/-- A strong monoidal functor carries the comparison `rightDualIso p₁ p₂ : Y₁ ≅ Y₂` between two
right duals of `X` to the comparison between any two right duals `F.obj Y₁` and `F.obj Y₂` of
`F.obj X` whose evaluations are those of the image pairings. -/
theorem rightDualIso_eq_mapIso {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂)
    (q₁ : ExactPairing (F.obj X) (F.obj Y₁)) (q₂ : ExactPairing (F.obj X) (F.obj Y₂))
    (h₁ : @ExactPairing.evaluation _ _ _ _ _ q₁ =
      μ F Y₁ X ≫ F.map (@ExactPairing.evaluation _ _ _ _ _ p₁) ≫ η F)
    (h₂ : @ExactPairing.evaluation _ _ _ _ _ q₂ =
      μ F Y₂ X ≫ F.map (@ExactPairing.evaluation _ _ _ _ _ p₂) ≫ η F) :
    rightDualIso q₁ q₂ = F.mapIso (rightDualIso p₁ p₂) := by
  apply Iso.ext
  rw [Functor.mapIso_hom, ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom,
    F.map_rightMate_of_evaluation (η F) p₂ p₁ q₂ q₁ h₂ h₁, F.map_id]

variable (F) in
/-- A strong monoidal functor carries the comparison
`rightDualIso p ExactPairing.tensor : Y ≅ Y₂ ⊗ Y₁` between a right dual of `X₁ ⊗ X₂` and the
tensor product of right duals of `X₂` and `X₁` to the comparison
`F.obj Y ≅ F.obj Y₂ ⊗ F.obj Y₁` between the corresponding right duals of `F.obj X₁ ⊗ F.obj X₂`,
up to the tensor comparison of `F`. The pairings `q`, `q₁` and `q₂` of the images are any whose
evaluations are those of the image pairings, through the tensor comparisons of `F`. -/
theorem rightDualIso_tensor_eq_mapIso {X₁ X₂ Y₁ Y₂ Y : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (p : ExactPairing (X₁ ⊗ X₂) Y)
    (q : ExactPairing (F.obj X₁ ⊗ F.obj X₂) (F.obj Y))
    (q₁ : ExactPairing (F.obj X₁) (F.obj Y₁)) (q₂ : ExactPairing (F.obj X₂) (F.obj Y₂))
    (h : @ExactPairing.evaluation _ _ _ _ _ q = F.obj Y ◁ μ F X₁ X₂ ≫ μ F Y (X₁ ⊗ X₂) ≫
      F.map (@ExactPairing.evaluation _ _ _ _ _ p) ≫ η F)
    (h₁ : @ExactPairing.evaluation _ _ _ _ _ q₁ = μ F Y₁ X₁ ≫ F.map (ε_ X₁ Y₁) ≫ η F)
    (h₂ : @ExactPairing.evaluation _ _ _ _ _ q₂ = μ F Y₂ X₂ ≫ F.map (ε_ X₂ Y₂) ≫ η F) :
    rightDualIso q (ExactPairing.tensor (X₁ := F.obj X₁) (X₂ := F.obj X₂) (Y₁ := F.obj Y₁)
        (Y₂ := F.obj Y₂)) =
      F.mapIso (rightDualIso p (ExactPairing.tensor (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁)
        (Y₂ := Y₂))) ≪≫ (μIso F Y₂ Y₁).symm := by
  -- Through the tensor comparisons of `F`, the evaluation of the tensor product of `q₁` and `q₂`
  -- is the image of that of `(X₁ ⊗ X₂, Y₂ ⊗ Y₁)`.
  have ht : δ F Y₂ Y₁ ▷ (F.obj X₁ ⊗ F.obj X₂) ≫ ε_ (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁) =
      F.obj (Y₂ ⊗ Y₁) ◁ μ F X₁ X₂ ≫ μ F (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) ≫ F.map (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) ≫
        η F := by
    rw [← F.tensorHom_δ_comp_tensor_evaluation q₁ q₂ h₁ h₂, tensorHom_def', Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, μ_δ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  refine Iso.ext (ExactPairing.rightHom_ext (X := F.obj X₁ ⊗ F.obj X₂) ?_)
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, h, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, μIso_inv, MonoidalCategory.comp_whiskerRight, Category.assoc, ht,
    ← whisker_exchange_assoc, μ_natural_left_assoc, ← F.map_comp_assoc,
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation]

/-- For the identity functor, the comparison between the image of a dual and the dual of an image
is the identity. Only `X` needs a right dual; it is passed explicitly as the right dual of
`(𝟭 C).obj X`, which instance search does not unfold to `X`. -/
@[simp]
theorem mapRightDualIso_id (X : C) [hX : HasRightDual X] :
    (𝟭 C).mapRightDualIso X (_hFX := hX) = Iso.refl _ := by
  ext
  refine ExactPairing.rightHom_ext (X := X) (Y := Xᘁ) ?_
  refine (mapRightDualIso_hom_whiskerRight_evaluation (F := 𝟭 C) X (_hFX := hX)).trans ?_
  simp

/-- For a composite `F ⋙ G`, the comparison between the image of a dual and the dual of an image
is the image under `G` of the comparison for `F`, followed by the comparison for `G`. Only the
objects involved need right duals; that of `G.obj (F.obj X)` is passed explicitly as the right
dual of `(F ⋙ G).obj X`, which instance search does not unfold. -/
@[simp]
theorem mapRightDualIso_comp {E : Type*} [Category* E] [MonoidalCategory E]
    (G : D ⥤ E) [G.Monoidal] (X : C) [HasRightDual X] [HasRightDual (F.obj X)]
    [hGFX : HasRightDual (G.obj (F.obj X))] :
    (F ⋙ G).mapRightDualIso X (_hFX := hGFX) =
      G.mapIso (F.mapRightDualIso X) ≪≫ G.mapRightDualIso (F.obj X) := by
  ext
  refine ExactPairing.rightHom_ext (X := G.obj (F.obj X)) (Y := (G.obj (F.obj X))ᘁ) ?_
  refine (mapRightDualIso_hom_whiskerRight_evaluation (F := F ⋙ G) X (_hFX := hGFX)).trans ?_
  -- Unfold the objects of the composite, so that the evaluation identities of `F` and `G` apply.
  dsimp only [Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom]
  rw [comp_whiskerRight_assoc, mapRightDualIso_hom_whiskerRight_evaluation, μ_natural_left_assoc,
    ← G.map_comp_assoc, mapRightDualIso_hom_whiskerRight_evaluation]
  simp

variable (F)

/-- The canonical isomorphism `F.obj (ᘁY) ≅ ᘁ(F.obj Y)` between the image of the left dual of `Y`
under a strong monoidal functor and the left dual of `F.obj Y`: both are left duals of
`F.obj Y`, the first through the image pairing `F.mapExactPairing (ᘁY) Y`. -/
noncomputable def mapLeftDualIso (Y : C) [HasLeftDual Y] [_hFY : HasLeftDual (F.obj Y)] :
    F.obj (ᘁY) ≅ ᘁ(F.obj Y) :=
  leftDualIso (F.mapExactPairing (ᘁY) Y) HasLeftDual.exact

variable {F}

/-- Through `F.mapLeftDualIso Y`, the evaluation of `(ᘁ(F.obj Y), F.obj Y)` is the image of the
evaluation of `(ᘁY, Y)`. This characterizes `F.mapLeftDualIso Y`, by
`CategoryTheory.ExactPairing.leftDualHom_ext`. -/
@[reassoc]
theorem whiskerLeft_mapLeftDualIso_hom_evaluation (Y : C) [HasLeftDual Y]
    [_hFY : HasLeftDual (F.obj Y)] :
    F.obj Y ◁ (F.mapLeftDualIso Y).hom ≫ ε_ (ᘁ(F.obj Y)) (F.obj Y) =
      μ F Y (ᘁY) ≫ F.map (ε_ (ᘁY) Y) ≫ η F := by
  rw [mapLeftDualIso, ExactPairing.leftDualIso_hom, ExactPairing.leftMate_comp_evaluation,
    id_whiskerRight, Category.id_comp, mapExactPairing_evaluation]

/-- Through the inverse of `F.mapLeftDualIso Y`, the coevaluation of `(ᘁ(F.obj Y), F.obj Y)` is
the image of the coevaluation of `(ᘁY, Y)`. -/
@[reassoc]
theorem coevaluation_mapLeftDualIso_inv_whiskerRight (Y : C) [HasLeftDual Y]
    [_hFY : HasLeftDual (F.obj Y)] :
    η_ (ᘁ(F.obj Y)) (F.obj Y) ≫ (F.mapLeftDualIso Y).inv ▷ F.obj Y =
      ε F ≫ F.map (η_ (ᘁY) Y) ≫ δ F (ᘁY) Y := by
  rw [mapLeftDualIso, ExactPairing.leftDualIso_inv, ExactPairing.coevaluation_comp_leftMate]
  simp

/-- The comparison `F.mapLeftDualIso Y` is the left mate of the identity of `F.obj Y`, from the
image pairing `F.mapExactPairing (ᘁY) Y` to the chosen pairing of `F.obj Y`. -/
theorem mapLeftDualIso_hom_eq_leftMate (Y : C) [HasLeftDual Y] [HasLeftDual (F.obj Y)] :
    (F.mapLeftDualIso Y).hom =
      ExactPairing.leftMate HasLeftDual.exact (F.mapExactPairing (ᘁY) Y) (𝟙 (F.obj Y)) := by
  rw [mapLeftDualIso, ExactPairing.leftDualIso_hom]

/-- The inverse of the comparison `F.mapLeftDualIso Y` is the left mate of the identity of
`F.obj Y`, from the chosen pairing of `F.obj Y` to the image pairing `F.mapExactPairing (ᘁY) Y`. -/
theorem mapLeftDualIso_inv_eq_leftMate (Y : C) [HasLeftDual Y] [HasLeftDual (F.obj Y)] :
    (F.mapLeftDualIso Y).inv =
      ExactPairing.leftMate (F.mapExactPairing (ᘁY) Y) HasLeftDual.exact (𝟙 (F.obj Y)) := by
  rw [mapLeftDualIso, ExactPairing.leftDualIso_inv]

/-- For a composite `F ⋙ G`, the comparison between the image of a left dual and the left dual of
an image is the image under `G` of the comparison for `F`, followed by the comparison for `G`.
Only the objects involved need left duals; that of `G.obj (F.obj Y)` is passed explicitly as the
left dual of `(F ⋙ G).obj Y`, which instance search does not unfold. -/
@[simp]
theorem mapLeftDualIso_comp {E : Type*} [Category* E] [MonoidalCategory E]
    (G : D ⥤ E) [G.Monoidal] (Y : C) [HasLeftDual Y] [HasLeftDual (F.obj Y)]
    [hGFY : HasLeftDual (G.obj (F.obj Y))] :
    (F ⋙ G).mapLeftDualIso Y (_hFY := hGFY) =
      G.mapIso (F.mapLeftDualIso Y) ≪≫ G.mapLeftDualIso (F.obj Y) := by
  ext
  refine ExactPairing.leftDualHom_ext (Y := G.obj (F.obj Y)) (X := ᘁ(G.obj (F.obj Y))) ?_
  refine (whiskerLeft_mapLeftDualIso_hom_evaluation (F := F ⋙ G) Y (_hFY := hGFY)).trans ?_
  -- Unfold the objects of the composite, so that the evaluation identities of `F` and `G` apply.
  dsimp only [Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_mapLeftDualIso_hom_evaluation,
    μ_natural_right_assoc, ← G.map_comp_assoc, whiskerLeft_mapLeftDualIso_hom_evaluation]
  simp

/-! ### Internal Hom comparisons -/

variable (F)

/-- A strong monoidal functor inverts the internal Hom comparison at an object `Y` with a left
dual `X`: both `F.obj (Y ⟶[C] B)` and `F.obj Y ⟶[D] F.obj B` are identified with
`F.obj X ⊗ F.obj B`, through the pairing and its image. -/
theorem ihomComparison_isIso_of_exactPairing (X Y : C) [ExactPairing X Y] [Closed Y]
    [Closed (F.obj Y)] :
    IsIso (F.ihomComparison Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro B
  let := F.mapExactPairing X Y
  refine ihomComparison_isIso_of_tensor_comparison F Y B
    ((TauCeti.ihomIsoTensorLeft (F.obj X) (F.obj Y)).app (F.obj B))
    (F.mapIso ((TauCeti.ihomIsoTensorLeft X Y).app B) ≪≫ (μIso F X B).symm) ?_
  -- Both evaluations are the evaluation of a pairing, in `C` and in `D`; expand the image of the
  -- former through the comparisons of `F`.
  rw [← TauCeti.whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation (D := X) (Y := Y) B]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, μIso_inv, Iso.app_inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev, mapExactPairing_evaluation,
    MonoidalCategory.comp_whiskerRight, Functor.map_comp, map_whiskerLeft, map_associator_inv,
    map_whiskerRight, μ_δ_assoc, curriedTensor_obj_obj, LaxMonoidal.left_unitality,
    whiskerRight_η_ε_assoc]

/-- A strong monoidal functor carries the dual-tensor comparison of `Y` to that of `F.obj Y`: after
the internal Hom comparison, the image of `(Y ⟶[C] 𝟙_ C) ⊗ Z ⟶ (Y ⟶[C] Z)` is the dual-tensor
comparison of `F.obj Y` at `F.obj Z`, preceded by the tensor comparison of `F` and the comparison
`F.obj (Y ⟶[C] 𝟙_ C) ⟶ (F.obj Y ⟶[D] 𝟙_ D)` of the duals. -/
@[reassoc]
theorem map_dualTensorIhom_app_comp_ihomComparison (Y Z : C) [Closed Y] [Closed (F.obj Y)] :
    F.map ((TauCeti.dualTensorIhom Y).app Z) ≫ (F.ihomComparison Y).app Z =
      δ F (Y ⟶[C] 𝟙_ C) Z ≫
        ((F.ihomComparison Y).app (𝟙_ C) ≫ (ihom (F.obj Y)).map (η F)) ▷ F.obj Z ≫
        (TauCeti.dualTensorIhom (F.obj Y)).app (F.obj Z) := by
  apply uncurry_injective
  simp only [uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev, ihomComparison_ev, μ_natural_right_assoc,
    ← F.map_comp]
  -- Move the dual comparison past the associator and evaluate it.
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev]
  -- The rest is coherence; fold the associator of `D` into the image of that of `C`.
  simp [← LaxMonoidal.associativity_inv_assoc]

/-- If the internal Hom comparisons of a strong monoidal functor `F` at `Y` are invertible at `Z`
and at the unit, and the dual-tensor comparison of `F.obj Y` is invertible at `F.obj Z`, then the
image of the dual-tensor comparison of `Y` at `Z` is invertible. -/
theorem isIso_map_dualTensorIhom_app (Y Z : C) [Closed Y] [Closed (F.obj Y)]
    [IsIso ((F.ihomComparison Y).app Z)]
    [IsIso ((F.ihomComparison Y).app (𝟙_ C))]
    [IsIso ((TauCeti.dualTensorIhom (F.obj Y)).app (F.obj Z))] :
    IsIso (F.map ((TauCeti.dualTensorIhom Y).app Z)) := by
  have : IsIso (F.map ((TauCeti.dualTensorIhom Y).app Z) ≫
      (F.ihomComparison Y).app Z) := by
    rw [map_dualTensorIhom_app_comp_ihomComparison]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((F.ihomComparison Y).app Z)

end CategoryTheory.Functor

/-! ### Sending a self-duality along an isomorphism -/

namespace TauCeti

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A strong monoidal functor `F : D ⥤ C` *sends the self-duality of `g` to the self-duality of
`V` along `e : F.obj g ≅ V`* when the coevaluation and the evaluation of `V` are the images under
`F` of those of `g`, composed with the unit and tensor comparisons of `F` and with `e`. -/
structure SendsSelfDuality {g : D} [ExactPairing g g] (F : D ⥤ C) [F.Monoidal] (V : C)
    [ExactPairing V V] (e : F.obj g ≅ V) : Prop where
  /-- The coevaluation of `g` is sent to the coevaluation of `V`. -/
  coevaluation : ε F ≫ F.map (η_ g g) = η_ V V ≫ (e.inv ⊗ₘ e.inv) ≫ μ F g g
  /-- The evaluation of `g` is sent to the evaluation of `V`. -/
  evaluation : (e.inv ⊗ₘ e.inv) ≫ μ F g g ≫ F.map (ε_ g g) ≫ η F = ε_ V V

/-- A functor sending a self-duality along an isomorphism preserves its closed circle,
using the unit comparisons to view its image as a scalar. -/
@[reassoc]
theorem SendsSelfDuality.coevaluation_comp_evaluation {g : D} [ExactPairing g g]
    {F : D ⥤ C} [F.Monoidal] {V : C} [ExactPairing V V] {e : F.obj g ≅ V}
    (h : SendsSelfDuality F V e) :
    ε F ≫ F.map (η_ g g ≫ ε_ g g) ≫ η F = η_ V V ≫ ε_ V V := by
  rw [Functor.map_comp_assoc, reassoc_of% h.coevaluation, h.evaluation]

/-- Sending a self-duality along an isomorphism is preserved by composition of strong
monoidal functors. The composite identification is the mapped first identification followed
by the second. -/
theorem SendsSelfDuality.comp {E : Type*} [Category* E] [MonoidalCategory E]
    {g : C} [ExactPairing g g] {W : D} [ExactPairing W W] {V : E} [ExactPairing V V]
    {F : C ⥤ D} [F.Monoidal] {G : D ⥤ E} [G.Monoidal]
    {eF : F.obj g ≅ W} {eG : G.obj W ≅ V}
    (hF : SendsSelfDuality F W eF) (hG : SendsSelfDuality G V eG) :
    SendsSelfDuality (F ⋙ G) V (G.mapIso eF ≪≫ eG) where
  coevaluation := by
    simp only [comp_ε, comp_μ, Functor.comp_map, Iso.trans_inv, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc]
    rw [← G.map_comp, hF.coevaluation]
    simp only [Functor.map_comp, map_tensor, Category.assoc]
    rw [← Category.assoc, hG.coevaluation]
    simp
  evaluation := by
    simp only [comp_η, comp_μ, Functor.comp_map, Iso.trans_inv, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc]
    rw [μ_natural_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc]
    simp only [Category.assoc]
    rw [hF.evaluation]
    exact hG.evaluation

/-- If the functor of a monoidal equivalence `E` sends the self-duality of `g` to that of `W`, then
the inverse of `E` sends the self-duality of `W` to that of `g`. The identification is the image of
`e.symm` under `E.inverse`, followed by the inverse unit of `E` at `g`. -/
theorem SendsSelfDuality.inverse {g : C} [ExactPairing g g] {W : D} [ExactPairing W W]
    {E : C ≌ D} [E.functor.Monoidal] [E.inverse.Monoidal] [E.IsMonoidal]
    {e : E.functor.obj g ≅ W} (h : SendsSelfDuality E.functor W e) :
    SendsSelfDuality E.inverse g (E.inverse.mapIso e.symm ≪≫ (E.unitIso.app g).symm) where
  coevaluation := by
    have hδ : ε E.functor ≫ E.functor.map (η_ g g) ≫ δ E.functor g g ≫ (e.hom ⊗ₘ e.hom) =
        η_ W W := by
      rw [reassoc_of% h.coevaluation]
      simp
    have hε : ε E.inverse ≫ E.inverse.map (ε E.functor) = E.unitIso.hom.app (𝟙_ C) :=
      E.toAdjunction.ε_comp_map_ε
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural]
    rw [← E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc,
      ← E.unit_naturality_assoc, ← hδ]
    simp [reassoc_of% hε]
  evaluation := by
    have hδ : δ E.functor g g ≫ (e.hom ⊗ₘ e.hom) ≫ ε_ W W =
        E.functor.map (ε_ g g) ≫ η E.functor := by
      rw [← h.evaluation]
      simp
    have hmap := congrArg E.inverse.map hδ
    simp only [Functor.map_comp] at hmap
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.app_hom, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc]
    rw [← E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc, reassoc_of% hmap,
      E.unit_naturality_assoc, E.unitIso_hom_app_comp_inverse_map_η_functor_assoc]
    simp

end TauCeti

/-! ### Naturality of the dual comparison in the functor -/

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- A monoidal natural transformation `τ : F ⟶ G` between strong monoidal functors cancels against
the mate of its own component at the left member of an exact pairing: for an exact pairing
`(X, Y)`, `τ_Y ≫ m = 𝟙` where `m : G.obj Y ⟶ F.obj Y` is the right mate of `τ_X` with respect to
the image pairings `F.mapExactPairing X Y` and `G.mapExactPairing X Y`. -/
@[reassoc]
theorem NatTrans.app_comp_rightMate_app (τ : F ⟶ G) [τ.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    τ.app Y ≫ ExactPairing.rightMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app X) =
      𝟙 _ := by
  let _ := F.mapExactPairing X Y
  -- Both sides evaluate to the image under `F` of the evaluation of `(X, Y)`.
  refine ExactPairing.rightHom_ext (X := F.obj X) ?_
  rw [comp_whiskerRight, Category.assoc, ExactPairing.rightMate_comp_evaluation,
    ← tensorHom_def_assoc, Functor.mapExactPairing_evaluation,
    Functor.mapExactPairing_evaluation, NatTrans.tensorHom_app_comp_μ_map_comp_η,
    id_whiskerRight, Category.id_comp]

/-- A monoidal natural transformation `τ : F ⟶ G` between strong monoidal functors cancels against
the mate of its own component at the left member of an exact pairing: for an exact pairing
`(X, Y)`, `m ≫ τ_Y = 𝟙` where `m : G.obj Y ⟶ F.obj Y` is the right mate of `τ_X` with respect to
the image pairings `F.mapExactPairing X Y` and `G.mapExactPairing X Y`. -/
@[reassoc]
theorem NatTrans.rightMate_app_comp_app (τ : F ⟶ G) [τ.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing.rightMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app X) ≫ τ.app Y =
      𝟙 _ := by
  let _ := G.mapExactPairing X Y
  -- Both sides give the image under `G` of the coevaluation of `(X, Y)`.
  refine ExactPairing.rightDualHom_ext (X := G.obj X) ?_
  rw [whiskerLeft_comp, ExactPairing.coevaluation_comp_rightMate_assoc, ← tensorHom_def,
    Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_coevaluation, Category.assoc,
    Category.assoc, NatTrans.ε_map_comp_δ_comp_tensorHom_app, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- A monoidal natural transformation `τ : F ⟶ G` between strong monoidal functors cancels against
the mate of its own component at the right member of an exact pairing: for an exact pairing
`(X, Y)`, `τ_X ≫ m = 𝟙` where `m : G.obj X ⟶ F.obj X` is the left mate of `τ_Y` with respect to
the image pairings `F.mapExactPairing X Y` and `G.mapExactPairing X Y`. -/
@[reassoc]
theorem NatTrans.app_comp_leftMate_app (τ : F ⟶ G) [τ.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    τ.app X ≫ ExactPairing.leftMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app Y) =
      𝟙 _ := by
  let _ := F.mapExactPairing X Y
  -- Both sides evaluate to the image under `F` of the evaluation of `(X, Y)`.
  refine ExactPairing.leftDualHom_ext (Y := F.obj Y) ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ExactPairing.leftMate_comp_evaluation,
    ← tensorHom_def'_assoc, Functor.mapExactPairing_evaluation,
    Functor.mapExactPairing_evaluation, NatTrans.tensorHom_app_comp_μ_map_comp_η,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A monoidal natural transformation `τ : F ⟶ G` between strong monoidal functors cancels against
the mate of its own component at the right member of an exact pairing: for an exact pairing
`(X, Y)`, `m ≫ τ_X = 𝟙` where `m : G.obj X ⟶ F.obj X` is the left mate of `τ_Y` with respect to
the image pairings `F.mapExactPairing X Y` and `G.mapExactPairing X Y`. -/
@[reassoc]
theorem NatTrans.leftMate_app_comp_app (τ : F ⟶ G) [τ.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing.leftMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app Y) ≫ τ.app X =
      𝟙 _ := by
  let _ := G.mapExactPairing X Y
  -- Both sides give the image under `G` of the coevaluation of `(X, Y)`.
  refine ExactPairing.leftHom_ext (Y := G.obj Y) ?_
  rw [comp_whiskerRight, ExactPairing.coevaluation_comp_leftMate_assoc, ← tensorHom_def',
    Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_coevaluation, Category.assoc,
    Category.assoc, NatTrans.ε_map_comp_δ_comp_tensorHom_app, id_whiskerRight, Category.comp_id]

/-- A monoidal natural transformation `τ : F ⟶ G` between strong monoidal functors is compatible
with the comparisons between images of duals and duals of images:
`τ_{Xᘁ} ≫ δ^G_X ≫ (τ_X)ᘁ = δ^F_X` as morphisms `F.obj Xᘁ ⟶ (F.obj X)ᘁ`. -/
@[reassoc]
theorem NatTrans.app_comp_mapRightDualIso_hom_comp_rightAdjointMate (τ : F ⟶ G) [τ.IsMonoidal]
    (X : C) [HasRightDual X] [HasRightDual (F.obj X)] [HasRightDual (G.obj X)] :
    τ.app Xᘁ ≫ (G.mapRightDualIso X).hom ≫ (τ.app X)ᘁ = (F.mapRightDualIso X).hom := by
  -- Both comparisons and `(τ_X)ᘁ` are mates, and `δ^G_X ≫ (τ_X)ᘁ` is the mate of `τ_X` with
  -- respect to the image pairing of `G`, followed by `δ^F_X`.
  have h : (G.mapRightDualIso X).hom ≫ (τ.app X)ᘁ =
      ExactPairing.rightMate (F.mapExactPairing X Xᘁ) (G.mapExactPairing X Xᘁ) (τ.app X) ≫
        (F.mapRightDualIso X).hom := by
    rw [Functor.mapRightDualIso, Functor.mapRightDualIso, ExactPairing.rightDualIso_hom,
      ExactPairing.rightDualIso_hom, TauCeti.rightAdjointMate_eq_rightMate,
      ← ExactPairing.comp_rightMate, ← ExactPairing.comp_rightMate, Category.id_comp,
      Category.comp_id]
  rw [h, NatTrans.app_comp_rightMate_app_assoc]

/-- The coevaluation counterpart of
`CategoryTheory.NatTrans.app_comp_mapRightDualIso_hom_comp_rightAdjointMate`: a monoidal natural
transformation `τ : F ⟶ G` between strong monoidal functors satisfies
`(τ_X)ᘁ ≫ (δ^F_X)⁻¹ ≫ τ_{Xᘁ} = (δ^G_X)⁻¹` as morphisms `(G.obj X)ᘁ ⟶ G.obj Xᘁ`. Together, the two
identities make the mate `(τ_X)ᘁ`, transported through the dual-comparison isomorphisms as
`δ^G_X ≫ (τ_X)ᘁ ≫ (δ^F_X)⁻¹`, a two-sided inverse of `τ_{Xᘁ}`. -/
@[reassoc]
theorem NatTrans.rightAdjointMate_comp_mapRightDualIso_inv_comp_app (τ : F ⟶ G) [τ.IsMonoidal]
    (X : C) [HasRightDual X] [HasRightDual (F.obj X)] [HasRightDual (G.obj X)] :
    (τ.app X)ᘁ ≫ (F.mapRightDualIso X).inv ≫ τ.app Xᘁ = (G.mapRightDualIso X).inv := by
  -- `(τ_X)ᘁ ≫ (δ^F_X)⁻¹` is `(δ^G_X)⁻¹` followed by the mate of `τ_X` with respect to the image
  -- pairings.
  have h : (τ.app X)ᘁ ≫ (F.mapRightDualIso X).inv = (G.mapRightDualIso X).inv ≫
      ExactPairing.rightMate (F.mapExactPairing X Xᘁ) (G.mapExactPairing X Xᘁ) (τ.app X) := by
    rw [Functor.mapRightDualIso, Functor.mapRightDualIso, ExactPairing.rightDualIso_inv,
      ExactPairing.rightDualIso_inv, TauCeti.rightAdjointMate_eq_rightMate,
      ← ExactPairing.comp_rightMate, ← ExactPairing.comp_rightMate, Category.id_comp,
      Category.comp_id]
  rw [reassoc_of% h, NatTrans.rightMate_app_comp_app, Category.comp_id]

/-- A monoidal natural isomorphism `α : F ≅ G` intertwines the comparisons between images of
duals and duals of images: `α_{Xᘁ} ≫ δ^G_X = δ^F_X ≫ (α_X⁻¹)ᘁ`. -/
@[reassoc]
theorem Iso.hom_app_comp_mapRightDualIso_hom (α : F ≅ G) [α.hom.IsMonoidal] (X : C)
    [HasRightDual X] [HasRightDual (F.obj X)] [HasRightDual (G.obj X)] :
    α.hom.app Xᘁ ≫ (G.mapRightDualIso X).hom = (F.mapRightDualIso X).hom ≫ (α.inv.app X)ᘁ := by
  rw [← NatTrans.app_comp_mapRightDualIso_hom_comp_rightAdjointMate α.hom X, Category.assoc,
    Category.assoc, ← comp_rightAdjointMate, Iso.inv_hom_id_app, rightAdjointMate_id,
    Category.comp_id]

/-- Two monoidal natural transformations between strong monoidal functors which agree at the left
member `X` of an exact pairing `(X, Y)` also agree at its right member `Y`. -/
theorem NatTrans.app_right_eq_of_app_left_eq (τ τ' : F ⟶ G) [τ.IsMonoidal] [τ'.IsMonoidal]
    (X Y : C) [ExactPairing X Y] (h : τ.app X = τ'.app X) : τ.app Y = τ'.app Y := by
  -- `τ_Y` and `τ'_Y` are both inverse to the common mate of `τ_X = τ'_X`.
  rw [← Category.comp_id (τ.app Y), ← NatTrans.rightMate_app_comp_app τ' X Y, ← h,
    NatTrans.app_comp_rightMate_app_assoc]

/-- Two monoidal natural transformations between strong monoidal functors which agree at the
right member `Y` of an exact pairing `(X, Y)` also agree at its left member `X`. -/
theorem NatTrans.app_left_eq_of_app_right_eq (τ τ' : F ⟶ G) [τ.IsMonoidal] [τ'.IsMonoidal]
    (X Y : C) [ExactPairing X Y] (h : τ.app Y = τ'.app Y) : τ.app X = τ'.app X := by
  -- `τ_X` and `τ'_X` are both inverse to the common left mate of `τ_Y = τ'_Y`.
  rw [← Category.comp_id (τ.app X), ← NatTrans.leftMate_app_comp_app τ' X Y, ← h,
    NatTrans.app_comp_leftMate_app_assoc]

end CategoryTheory

namespace CategoryTheory.Functor

open TauCeti

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-! ### The bidual comparison -/

section DoubleRightDual

variable [RightRigidCategory C] [RightRigidCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The bidual comparison `κ_X : F.obj Xᘁᘁ ≅ (F.obj X)ᘁᘁ` of a strong monoidal functor between
right rigid categories: the comparison `δ_{Xᘁ} : F.obj Xᘁᘁ ≅ (F.obj Xᘁ)ᘁ`, followed by the
inverse of the right dual `(δ_X)ᘁ : (F.obj X)ᘁᘁ ≅ (F.obj Xᘁ)ᘁ` of `δ_X : F.obj Xᘁ ≅ (F.obj X)ᘁ`. -/
noncomputable def mapDoubleRightDualIso (X : C) :
    F.obj ((Xᘁ : C)ᘁ) ≅ (((F.obj X)ᘁ : D)ᘁ : D) :=
  F.mapRightDualIso Xᘁ ≪≫ (F.mapRightDualIso X).symm.rightAdjointMate

variable {F}

/-- The bidual comparison is `κ_X = δ_{Xᘁ} ≫ (δ_X⁻¹)ᘁ`. -/
theorem mapDoubleRightDualIso_hom (X : C) :
    (F.mapDoubleRightDualIso X).hom =
      (F.mapRightDualIso Xᘁ).hom ≫ ((F.mapRightDualIso X).inv)ᘁ := by
  simp [mapDoubleRightDualIso]

/-- The inverse of the bidual comparison is `κ_X⁻¹ = (δ_X)ᘁ ≫ δ_{Xᘁ}⁻¹`. -/
theorem mapDoubleRightDualIso_inv (X : C) :
    (F.mapDoubleRightDualIso X).inv =
      ((F.mapRightDualIso X).hom)ᘁ ≫ (F.mapRightDualIso Xᘁ).inv := by
  simp [mapDoubleRightDualIso]

/-- Through the bidual comparison `κ_X`, the evaluation of `((F.obj X)ᘁ, (F.obj X)ᘁᘁ)` is the image
of the evaluation of `(Xᘁ, Xᘁᘁ)`, after identifying `(F.obj X)ᘁ` with `F.obj Xᘁ` along `δ_X`. -/
@[reassoc]
theorem mapDoubleRightDualIso_hom_whiskerRight_evaluation (X : C) :
    (F.mapDoubleRightDualIso X).hom ▷ (F.obj X)ᘁ ≫ ε_ (F.obj X)ᘁ (F.obj X)ᘁᘁ =
      F.obj Xᘁᘁ ◁ (F.mapRightDualIso X).inv ≫ μ F Xᘁᘁ Xᘁ ≫ F.map (ε_ Xᘁ Xᘁᘁ) ≫ η F := by
  rw [mapDoubleRightDualIso_hom, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    mapRightDualIso_hom_whiskerRight_evaluation]

/-- Naturality of the bidual comparison: it intertwines the image of the double mate of `f` with
the double mate of the image of `f`. -/
@[reassoc]
theorem mapDoubleRightDualIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (fᘁᘁ) ≫ (F.mapDoubleRightDualIso Y).hom =
      (F.mapDoubleRightDualIso X).hom ≫ (F.map f)ᘁᘁ := by
  rw [mapDoubleRightDualIso_hom, mapDoubleRightDualIso_hom, mapRightDualIso_hom_naturality_assoc,
    Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
    mapRightDualIso_inv_naturality]

/-- For the identity functor, the bidual comparison is the identity. -/
@[simp]
theorem mapDoubleRightDualIso_id (X : C) : (𝟭 C).mapDoubleRightDualIso X = Iso.refl _ := by
  ext
  simp [mapDoubleRightDualIso_hom]

/-- For a composite `F ⋙ G`, the bidual comparison is the image under `G` of the bidual comparison
for `F`, followed by the bidual comparison for `G`: `κ^{F ⋙ G}_X = G.map κ^F_X ≫ κ^G_{F X}`. -/
@[simp]
theorem mapDoubleRightDualIso_comp {E : Type*} [Category* E] [MonoidalCategory E]
    [RightRigidCategory E] (G : D ⥤ E) [G.Monoidal] (X : C) :
    (F ⋙ G).mapDoubleRightDualIso X =
      G.mapIso (F.mapDoubleRightDualIso X) ≪≫ G.mapDoubleRightDualIso (F.obj X) := by
  ext
  simp only [mapDoubleRightDualIso_hom, mapRightDualIso_comp, Iso.trans_hom, Iso.trans_inv,
    mapIso_hom, mapIso_inv, comp_rightAdjointMate, Functor.map_comp, Category.assoc]
  -- The comparison `δ` of `G` slides past the image of the inverse of that of `F`.
  rw [mapRightDualIso_hom_naturality_assoc]

/-- A monoidal natural isomorphism `α : F ≅ G` intertwines the bidual comparisons:
`α_{Xᘁᘁ} ≫ κ^G_X = κ^F_X ≫ (α_X)ᘁᘁ`. -/
@[reassoc]
theorem _root_.CategoryTheory.Iso.hom_app_comp_mapDoubleRightDualIso_hom {G : C ⥤ D}
    [G.Monoidal] (α : F ≅ G) [α.hom.IsMonoidal] (X : C) :
    α.hom.app Xᘁᘁ ≫ (G.mapDoubleRightDualIso X).hom =
      (F.mapDoubleRightDualIso X).hom ≫ (α.hom.app X)ᘁᘁ := by
  -- The inverse of a monoidal natural isomorphism is monoidal; this instance is stated for
  -- `α.inv`, which instance search does not identify with `α.symm.hom`.
  have : α.symm.hom.IsMonoidal := inferInstanceAs α.inv.IsMonoidal
  have h : (α.hom.app X)ᘁ ≫ (F.mapRightDualIso X).inv =
      (G.mapRightDualIso X).inv ≫ α.inv.app Xᘁ := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Iso.hom_app_comp_mapRightDualIso_hom α.symm X).symm
  rw [mapDoubleRightDualIso_hom, mapDoubleRightDualIso_hom, Category.assoc,
    ← comp_rightAdjointMate, h, comp_rightAdjointMate,
    ← Iso.hom_app_comp_mapRightDualIso_hom_assoc]

variable (F)

/-- The bidual comparisons of a strong monoidal functor `F` between right rigid categories, as a
natural isomorphism `doubleRightDualFunctor C ⋙ F ≅ F ⋙ doubleRightDualFunctor D`. -/
noncomputable def mapDoubleRightDualNatIso :
    doubleRightDualFunctor C ⋙ F ≅ F ⋙ doubleRightDualFunctor D :=
  NatIso.ofComponents F.mapDoubleRightDualIso fun f => mapDoubleRightDualIso_hom_naturality f

variable {F}

/-- The components of `F.mapDoubleRightDualNatIso` are the bidual comparisons. -/
@[simp]
theorem mapDoubleRightDualNatIso_hom_app (X : C) :
    F.mapDoubleRightDualNatIso.hom.app X = (F.mapDoubleRightDualIso X).hom :=
  (rfl)

/-- The components of the inverse of `F.mapDoubleRightDualNatIso` are the inverse bidual
comparisons. -/
@[simp]
theorem mapDoubleRightDualNatIso_inv_app (X : C) :
    F.mapDoubleRightDualNatIso.inv.app X = (F.mapDoubleRightDualIso X).inv :=
  (rfl)

end DoubleRightDual

end CategoryTheory.Functor

/-! ### The dual comparison of the double right dual functor -/

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- For the double right dual functor, the comparison between the image of a dual and the dual of
an image is the identity of `Xᘁᘁᘁ`: the double right dual functor carries the evaluation of
`(X, Xᘁ)` to that of `(Xᘁᘁ, Xᘁᘁᘁ)`, by `TauCeti.doubleRightDualFunctor_μ_comp_map_evaluation`. -/
@[simp]
theorem doubleRightDualFunctor_mapRightDualIso (X : C) :
    (doubleRightDualFunctor C).mapRightDualIso X = Iso.refl _ := by
  ext
  refine ExactPairing.rightHom_ext (X := (doubleRightDualFunctor C).obj X) ?_
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation, ← Category.assoc,
    doubleRightDualFunctor_μ_comp_map_evaluation]
  -- The object `Xᘁᘁᘁ` now appears both as `(Xᘁᘁ)ᘁ` and as `(Xᘁ)ᘁᘁ`, which agree only up to
  -- unfolding `doubleRightDualFunctor`.
  erw [Category.assoc, Functor.Monoidal.ε_η, Category.comp_id, id_whiskerRight, Category.id_comp]

/-- The image under the double right dual functor of the chosen pairing `(X, Xᘁ)` is the chosen
pairing `(Xᘁᘁ, Xᘁᘁᘁ)`. -/
theorem doubleRightDualFunctor_mapExactPairing (X : C) :
    (doubleRightDualFunctor C).mapExactPairing X Xᘁ =
      HasRightDual.exact (X := (doubleRightDualFunctor C).obj X) := by
  apply ExactPairing.ext_of_evaluation_eq
  rw [Functor.mapExactPairing_evaluation, ← Category.assoc,
    doubleRightDualFunctor_μ_comp_map_evaluation]
  -- The object `Xᘁᘁᘁ` appears both as `(Xᘁᘁ)ᘁ` and as `(Xᘁ)ᘁᘁ`, which agree only after unfolding
  -- `doubleRightDualFunctor`, so `rw` and `simp` do not find the composites.
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Functor.Monoidal.ε_η _)).trans (Category.comp_id _))

/-- The image pairing of `(X, Xᘁ)` under the double right dual functor followed by a strong
monoidal functor `H` is the image under `H` of the chosen pairing `(Xᘁᘁ, Xᘁᘁᘁ)`. -/
theorem doubleRightDualFunctor_comp_mapExactPairing {D : Type*} [Category* D] [MonoidalCategory D]
    (H : C ⥤ D) [H.Monoidal] (X : C) :
    (doubleRightDualFunctor C ⋙ H).mapExactPairing X Xᘁ =
      @Functor.mapExactPairing _ _ _ _ _ _ H _ _ _
        (HasRightDual.exact (X := (doubleRightDualFunctor C).obj X)) :=
  -- The right member is `(Xᘁ)ᘁᘁ` on the left and `(Xᘁᘁ)ᘁ` on the right; these agree only after
  -- unfolding `doubleRightDualFunctor`, so `rw` does not close the goal.
  (Functor.mapExactPairing_comp _ H X Xᘁ).trans
    (congrArg (@Functor.mapExactPairing _ _ _ _ _ _ H _ _ _)
      (doubleRightDualFunctor_mapExactPairing X))

end TauCeti

namespace CategoryTheory.Iso

open TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The Freyd–Yetter identity**: a monoidal natural isomorphism `e` from the identity to the
double right dual functor satisfies `e_{Xᘁ} = (e_X⁻¹)ᘁ`. This is `TauCeti.pivotalIsoApp_rightDual`
for a category which has only chosen right duals, and the case of
`CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom` in which both dual comparisons are
identities, by `CategoryTheory.Functor.mapRightDualIso_id` and
`TauCeti.doubleRightDualFunctor_mapRightDualIso`. -/
theorem hom_app_rightDual_of_doubleRightDual (e : 𝟭 C ≅ doubleRightDualFunctor C)
    [NatTrans.IsMonoidal e.hom] (X : C) : e.hom.app Xᘁ = (e.inv.app X)ᘁ := by
  have h := e.hom_app_comp_mapRightDualIso_hom X
  rw [Functor.mapRightDualIso_id, doubleRightDualFunctor_mapRightDualIso] at h
  -- The identities are those of objects that agree only up to unfolding.
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

/-- **The Freyd–Yetter identity for the fourth dual**: a monoidal natural isomorphism `e` from the
identity to the fourth right dual functor satisfies `e_{Xᘁ} = (e_X⁻¹)ᘁ`. This is the analogue of
`TauCeti.pivotalIsoApp_rightDual` for the fourth dual, and the case of
`CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom` in which both dual comparisons are
identities, by `CategoryTheory.Functor.mapRightDualIso_id`,
`CategoryTheory.Functor.mapRightDualIso_comp` and `TauCeti.doubleRightDualFunctor_mapRightDualIso`.
-/
theorem hom_app_rightDual (e : 𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C)
    [NatTrans.IsMonoidal e.hom] (X : C) : e.hom.app Xᘁ = (e.inv.app X)ᘁ := by
  have hF : ((𝟭 C).mapRightDualIso X).hom = 𝟙 Xᘁ := by
    rw [Functor.mapRightDualIso_id]
    rfl
  have hG : ((doubleRightDualFunctor C ⋙ doubleRightDualFunctor C).mapRightDualIso X).hom =
      𝟙 _ := by
    rw [Functor.mapRightDualIso_comp, doubleRightDualFunctor_mapRightDualIso,
      doubleRightDualFunctor_mapRightDualIso]
    exact (Category.comp_id _).trans ((doubleRightDualFunctor C).map_id _)
  have h := e.hom_app_comp_mapRightDualIso_hom X
  rw [hF, hG] at h
  -- The identities are those of objects that agree only up to unfolding.
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

end CategoryTheory.Iso
