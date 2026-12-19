/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# The commutative algebra of a right adjoint to the centre forgetful functor

For any right adjoint `R` of `Center.forget C`, the lax monoidal structure
supplied by the adjunction makes `R.obj (𝟙_ C)` a commutative monoid object.
The construction requires only a monoidal category and the given adjunction.
`rightAdjointToRightMod` lifts every morphism to right modules, encoded as left modules
in the monoidal opposite of the centre.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*,
  Mathematical Surveys and Monographs 205, American Mathematical Society, 2015.
  The central algebra associated to the right adjoint of a central functor motivates this result.
-/

public section

noncomputable section
open CategoryTheory MonoidalCategory
universe v u

namespace CategoryTheory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Contracting both inputs to the tensor unit removes the half-braiding. -/
theorem HalfBraiding.β_hom_comp_tensorHom_comp_leftUnitor_hom {X : C} (b : HalfBraiding X)
    (e : X ⟶ 𝟙_ C) :
    (b.β X).hom ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom =
      (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom := by
  calc
    (b.β X).hom ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom =
        X ◁ e ≫ (ρ_ X).hom ≫ e := by
      rw [tensorHom_def, Category.assoc, ← b.naturality_assoc,
        b.β_tensorUnit_hom, Category.assoc, ← leftUnitor_inv_naturality_assoc,
        Iso.inv_hom_id, Category.comp_id]
    _ = (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom := by
      rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality]

namespace Center

/-- The right adjoint's value at the tensor unit is a commutative monoid object. -/
theorem rightAdjoint_unit_isCommMonObj {R : C ⥤ Center C} (adj : forget C ⊣ R) :
    let := adj.rightAdjointLaxMonoidal
    let := Functor.monObjObj (F := R) (𝟙_ C)
    IsCommMonObj (R.obj (𝟙_ C)) := by
  let := adj.rightAdjointLaxMonoidal
  let := Functor.monObjObj (F := R) (𝟙_ C)
  have hmul : MonObj.mul (X := R.obj (𝟙_ C)) =
      adj.homEquiv _ _
        (Functor.OplaxMonoidal.δ (forget C) _ _ ≫
          (adj.counit.app (𝟙_ C) ⊗ₘ adj.counit.app (𝟙_ C)) ≫
            (λ_ (𝟙_ C)).hom) := by
    change adj.homEquiv _ _ _ ≫ R.map (λ_ (𝟙_ C)).hom = _
    simpa only [Functor.id_obj, Category.assoc] using
      (adj.homEquiv_naturality_right
        (Functor.OplaxMonoidal.δ (forget C) _ _ ≫
          (adj.counit.app (𝟙_ C) ⊗ₘ adj.counit.app (𝟙_ C)))
        (λ_ (𝟙_ C)).hom).symm
  constructor
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm]
  simp only [hmul, Equiv.symm_apply_apply, forget_δ, forget_map, braiding_hom_f']
  erw [Category.id_comp]
  exact HalfBraiding.β_hom_comp_tensorHom_comp_leftUnitor_hom
    (R.obj (𝟙_ C)).2 (adj.counit.app (𝟙_ C))

/-- The right adjoint lifts to right modules over its value at the tensor unit.
Right modules are encoded as left `Mod` objects in `(Center C)ᴹᵒᵖ`. The action on `R.obj X`
is `Functor.LaxMonoidal.μ R X (𝟙_ C) ≫ R.map (ρ_ X).hom`, transported by `mop`. -/
@[simps! obj_X]
abbrev rightAdjointToRightMod {R : C ⥤ Center C} (adj : forget C ⊣ R) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    C ⥤ Mod (Center C)ᴹᵒᵖ (MonoidalOpposite.mop (R.obj (𝟙_ C))) := by
  letI := adj.rightAdjointLaxMonoidal
  letI := Functor.monObjObj (F := R) (𝟙_ C)
  refine
    { obj := fun X ↦
        { X := MonoidalOpposite.mop (R.obj X)
          mod :=
            { smul := (Functor.LaxMonoidal.μ R X (𝟙_ C) ≫ R.map (ρ_ X).hom).mop
              one_smul := ?_
              mul_smul := ?_ } }
      map := fun f ↦ Mod.Hom.mk' (R.map f).mop ?_
      map_id := fun X ↦ ?_
      map_comp := fun f g ↦ ?_ }
  · apply Quiver.Hom.unmop_inj
    change R.obj X ◁ (Functor.LaxMonoidal.ε R ≫ R.map (𝟙 (𝟙_ C))) ≫
      (Functor.LaxMonoidal.μ R X (𝟙_ C) ≫ R.map (ρ_ X).hom) = (ρ_ (R.obj X)).hom
    simpa only [Functor.map_id, Category.comp_id, Category.assoc] using
      (Functor.LaxMonoidal.right_unitality R X).symm
  · apply Quiver.Hom.unmop_inj
    change R.obj X ◁ (Functor.LaxMonoidal.μ R (𝟙_ C) (𝟙_ C) ≫ R.map (λ_ (𝟙_ C)).hom) ≫
      (Functor.LaxMonoidal.μ R X (𝟙_ C) ≫ R.map (ρ_ X).hom) =
      (α_ (R.obj X) (R.obj (𝟙_ C)) (R.obj (𝟙_ C))).inv ≫
        (Functor.LaxMonoidal.μ R X (𝟙_ C) ≫ R.map (ρ_ X).hom) ▷ R.obj (𝟙_ C) ≫
          (Functor.LaxMonoidal.μ R X (𝟙_ C) ≫ R.map (ρ_ X).hom)
    apply (cancel_epi (α_ (R.obj X) (R.obj (𝟙_ C)) (R.obj (𝟙_ C))).hom).mp
    simp only [Iso.hom_inv_id_assoc,
      comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc,
      ← Functor.LaxMonoidal.associativity_assoc, ← Functor.map_comp,
      MonoidalCategory.triangle_assoc]
  · apply Quiver.Hom.unmop_inj
    change (Functor.LaxMonoidal.μ R _ (𝟙_ C) ≫ R.map (ρ_ _).hom) ≫ R.map f =
      R.map f ▷ R.obj (𝟙_ C) ≫ (Functor.LaxMonoidal.μ R _ (𝟙_ C) ≫ R.map (ρ_ _).hom)
    simp only [Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.map_comp, rightUnitor_naturality]
  · apply Mod.Hom.ext
    apply Quiver.Hom.unmop_inj
    exact R.map_id X
  · apply Mod.Hom.ext
    apply Quiver.Hom.unmop_inj
    exact R.map_comp f g

end Center
end CategoryTheory
