/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Rigid
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Projection formula for a right adjoint to the centre forgetful functor

In a rigid monoidal category, any adjunction `Center.forget C ⊣ R` gives the
natural isomorphism `Z ⊗ R(X) ≅ R(Z.1 ⊗ X)`. Its forward map is the adjunction
unit whiskered with `R(X)`, followed by the canonical lax monoidal product.
At the tensor unit this identifies `Z ⊗ R(𝟙_ C)` with `R(Z.1)`.

The construction uses the native rigid centre, tensor adjunctions and uniqueness
of right adjoints. It needs no field, semisimplicity or simple-unit hypothesis.
The tensor-unit specialization identifies tensoring with `R(𝟙)` with the
underlying functor of the adjunction monad.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory
universe v u
namespace CategoryTheory.Center
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {R : C ⥤ Center C} (adj : Center.forget C ⊣ R)

/-- Tensor adjunctions identify the right adjoints in the left projection formula. -/
def rightAdjointProjectionIso (Z : Center C) :
    R ⋙ tensorLeft Z ≅
      tensorLeft ((Center.forget C).obj Z) ⋙ R :=
  Adjunction.rightAdjointUniq
    (((tensorLeftAdjunction Z Zᘁ).comp adj).ofNatIsoLeft
      (Functor.Monoidal.commTensorLeft (Center.forget C) Zᘁ).symm)
    (adj.comp
      (tensorLeftAdjunction Z.1 (Z.1)ᘁ))

/-- The forward projection isomorphism is the mate of the original counit. -/
theorem rightAdjointProjectionIso_hom_mate (Z : Center C) (X : C) :
    (rightAdjointProjectionIso adj Z).hom.app X =
      adj.homEquiv _ _
        (Functor.OplaxMonoidal.δ (Center.forget C) Z (R.obj X) ≫
          Z.1 ◁ adj.counit.app X) := by
  let a₁ := ((tensorLeftAdjunction Z Zᘁ).comp
    adj).ofNatIsoLeft
      (Functor.Monoidal.commTensorLeft (Center.forget C) Zᘁ).symm
  let a₂ := adj.comp
    (tensorLeftAdjunction Z.1 (Z.1)ᘁ)
  apply (a₂.homEquiv _ _).symm.injective
  change (a₂.homEquiv _ _).symm ((Adjunction.rightAdjointUniq a₁ a₂).hom.app X) = _
  erw [Adjunction.homEquiv_symm_rightAdjointUniq_hom_app]
  simp only [a₂, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
  erw [Equiv.symm_apply_apply]
  dsimp only [a₁, Adjunction.ofNatIsoLeft, NatTrans.comp_app,
    Functor.whiskerLeft_app, Iso.symm_inv]
  erw [Adjunction.comp_counit_app]
  simp only [Center.forget_δ, Functor.Monoidal.commTensorLeft_hom_app, Center.forget_μ]
  erw [Category.id_comp, Category.id_comp]
  have hc : (Center.forget C).map
      ((tensorLeftAdjunction Z Zᘁ).counit.app (R.obj X)) =
      (tensorLeftAdjunction Z.1 (Z.1)ᘁ).counit.app
        ((Center.forget C).obj (R.obj X)) := by
    simp only [tensorLeftAdjunction, Adjunction.mkOfHomEquiv, Adjunction.mk', tensorLeftHomEquiv,
      Center.forget_map, Center.comp_f, Center.whiskerRight_f,
      Center.associator_inv_f, Center.leftUnitor_hom_f, Center.evaluation_f,
      whiskerLeft_id, Category.id_comp]
    rfl
  rw [hc, ← Adjunction.homEquiv_symm_id]
  erw [← Adjunction.homEquiv_naturality_right_symm]
  erw [Category.id_comp]
  rfl

/-- The projection is the actual lax comparison precomposed with the adjunction unit. -/
theorem rightAdjointProjectionIso_hom (Z : Center C) (X : C) :
    let := adj.rightAdjointLaxMonoidal
    (rightAdjointProjectionIso adj Z).hom.app X =
      adj.unit.app Z ▷ R.obj X ≫
        Functor.LaxMonoidal.μ R Z.1 X := by
  let := adj.rightAdjointLaxMonoidal
  dsimp only
  erw [rightAdjointProjectionIso_hom_mate, Adjunction.rightAdjointLaxMonoidal_μ]
  erw [← Adjunction.homEquiv_naturality_left]
  congr 1
  simp only [Center.forget_δ, Center.forget_map, Center.whiskerRight_f]
  erw [Category.id_comp, Category.id_comp]
  erw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← comp_whiskerRight]
  have ht : (adj.unit.app Z).f ≫
      adj.counit.app Z.1 = 𝟙 Z.1 :=
    adj.left_triangle_components Z
  erw [ht, id_whiskerRight, Category.id_comp]

/-- The tensor unit specializes the projection formula to the underlying adjunction monad. -/
def rightAdjointUnitTensorIso (Z : Center C) :
    Z ⊗ R.obj (𝟙_ C) ≅
      R.obj Z.1 :=
  (rightAdjointProjectionIso adj Z).app (𝟙_ C) ≪≫
    R.mapIso (ρ_ Z.1)

/-- The monad comparison uses the original lax product and the right unitor. -/
theorem rightAdjointUnitTensorIso_hom (Z : Center C) :
    let := adj.rightAdjointLaxMonoidal
    (rightAdjointUnitTensorIso adj Z).hom =
      adj.unit.app Z ▷
          R.obj (𝟙_ C) ≫
        Functor.LaxMonoidal.μ R Z.1 (𝟙_ C) ≫
          R.map (ρ_ Z.1).hom := by
  let := adj.rightAdjointLaxMonoidal
  -- Expand only the component of the composed isomorphism and the functor's map on isomorphisms.
  dsimp only [rightAdjointUnitTensorIso, Iso.trans, Iso.app, Functor.mapIso]
  rw [rightAdjointProjectionIso_hom]
  exact Category.assoc _ _ _

/-- The projection comparison is natural in the central object. -/
theorem rightAdjointProjectionIso_naturality_left {Z Z' : Center C}
    (f : Z ⟶ Z') (X : C) :
    f ▷ R.obj X ≫ (rightAdjointProjectionIso adj Z').hom.app X =
      (rightAdjointProjectionIso adj Z).hom.app X ≫ R.map (f.f ▷ X) := by
  let := adj.rightAdjointLaxMonoidal
  rw [rightAdjointProjectionIso_hom, rightAdjointProjectionIso_hom]
  erw [← Category.assoc, ← comp_whiskerRight,
    adj.unit.naturality, comp_whiskerRight, Category.assoc]
  simp only [Functor.comp_map, Center.forget_map]
  exact (congrArg (fun t ↦ adj.unit.app Z ▷ R.obj X ≫ t)
    (Functor.LaxMonoidal.μ_natural_left R f.f X)).trans (Category.assoc _ _ _).symm

/-- The tensor-unit projection identifies the underlying adjunction monad naturally. -/
-- Expose only this structural wrapper so its component formulas form a public API.
-- The projection and tensor-unit component isomorphisms remain opaque.
@[expose]
def rightAdjointUnitTensorNatIso :
    tensorRight (R.obj (𝟙_ C)) ≅ Center.forget C ⋙ R :=
  NatIso.ofComponents (rightAdjointUnitTensorIso adj) fun {Z Z'} f ↦ by
    change f ▷ R.obj (𝟙_ C) ≫ (rightAdjointUnitTensorIso adj Z').hom =
      (rightAdjointUnitTensorIso adj Z).hom ≫ R.map f.f
    change f ▷ R.obj (𝟙_ C) ≫
        ((rightAdjointProjectionIso adj Z').hom.app (𝟙_ C) ≫ R.map (ρ_ Z'.1).hom) =
      ((rightAdjointProjectionIso adj Z).hom.app (𝟙_ C) ≫ R.map (ρ_ Z.1).hom) ≫ R.map f.f
    calc
      _ = (f ▷ R.obj (𝟙_ C) ≫
          (rightAdjointProjectionIso adj Z').hom.app (𝟙_ C)) ≫
            R.map (ρ_ Z'.1).hom := (Category.assoc _ _ _).symm
      _ = ((rightAdjointProjectionIso adj Z).hom.app (𝟙_ C) ≫
          R.map (f.f ▷ 𝟙_ C)) ≫ R.map (ρ_ Z'.1).hom :=
        congrArg (fun t ↦ t ≫ R.map (ρ_ Z'.1).hom)
          (rightAdjointProjectionIso_naturality_left adj f (𝟙_ C))
      _ = _ := by
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun t ↦ (rightAdjointProjectionIso adj Z).hom.app (𝟙_ C) ≫ t)
            ((R.map_comp (f.f ▷ 𝟙_ C) (ρ_ Z'.1).hom).symm.trans
              ((congrArg R.map (rightUnitor_naturality f.f)).trans
                (R.map_comp (ρ_ Z.1).hom f.f)))).trans
                  (Category.assoc _ _ _).symm)

/-- The forward component of the tensor-unit comparison. -/
@[simp]
theorem rightAdjointUnitTensorNatIso_hom_app (Z : Center C) :
    (rightAdjointUnitTensorNatIso adj).hom.app Z = (rightAdjointUnitTensorIso adj Z).hom :=
  rfl

/-- The inverse component of the tensor-unit comparison. -/
@[simp]
theorem rightAdjointUnitTensorNatIso_inv_app (Z : Center C) :
    (rightAdjointUnitTensorNatIso adj).inv.app Z = (rightAdjointUnitTensorIso adj Z).inv :=
  rfl

end CategoryTheory.Center
