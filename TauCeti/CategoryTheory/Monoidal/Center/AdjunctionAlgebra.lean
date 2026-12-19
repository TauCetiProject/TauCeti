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
public import TauCeti.CategoryTheory.Monoidal.Functor.RightMod
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The commutative algebra of a right adjoint to the centre forgetful functor

For any right adjoint `R` of `Center.forget C`, the lax monoidal structure
supplied by the adjunction makes `R.obj (𝟙_ C)` a commutative monoid object.
The construction requires only a monoidal category and the given adjunction.
`Functor.toRightModOfUnit` lifts every morphism to right modules, encoded as left modules
in the monoidal opposite of the centre. With the adjunction’s lax structure in scope,
the exposed bundled carrier and its `rightAdjointCommMon_mon` instance identify
the scalar of this same generic lift with the bundled algebra. The lift has target
`Mod (Center C)ᴹᵒᵖ
(MonoidalOpposite.mop (rightAdjointCommMon adj).X)`; no separate centre-specific lift is needed.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*,
  Mathematical Surveys and Monographs 205, American Mathematical Society, 2015.
  §8.8, Proposition 8.8.8: the right adjoint of a central functor sends the unit to a
  canonical commutative algebra. Its proof refers to Example 7.9.10 for the algebra structure.
  The centre itself is defined in §7.13.
  [Official author manuscript](https://math.mit.edu/~etingof/egnobookfinal.pdf).
-/

public section

noncomputable section
open CategoryTheory MonoidalCategory
universe v u

namespace CategoryTheory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Center

/-- Multiplication on the right adjoint's value at the unit is the transpose of
its two counits followed by the left unitor. -/
theorem rightAdjoint_tensorUnit_mul_eq {R : C ⥤ Center C} (adj : forget C ⊣ R) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    MonObj.mul (X := R.obj (𝟙_ C)) =
      adj.homEquiv _ _
        (Functor.OplaxMonoidal.δ (forget C) _ _ ≫
          (adj.counit.app (𝟙_ C) ⊗ₘ adj.counit.app (𝟙_ C)) ≫
            (λ_ (𝟙_ C)).hom) := by
  let := adj.rightAdjointLaxMonoidal
  let := Functor.monObjObj (F := R) (𝟙_ C)
  -- monObjObj multiplies by μ followed by the mapped unit multiplication;
  -- the adjunction's lax μ is the transpose of δ followed by the two counits.
  change adj.homEquiv _ _ _ ≫ R.map (λ_ (𝟙_ C)).hom = _
  simpa only [Functor.id_obj, Category.assoc] using
    (adj.homEquiv_naturality_right
      (Functor.OplaxMonoidal.δ (forget C) _ _ ≫
        (adj.counit.app (𝟙_ C) ⊗ₘ adj.counit.app (𝟙_ C)))
      (λ_ (𝟙_ C)).hom).symm

/-- The right adjoint's value at the tensor unit is a commutative monoid object. -/
theorem rightAdjoint_tensorUnit_isCommMonObj {R : C ⥤ Center C} (adj : forget C ⊣ R) :
    let := adj.rightAdjointLaxMonoidal
    let := Functor.monObjObj (F := R) (𝟙_ C)
    IsCommMonObj (R.obj (𝟙_ C)) := by
  let := adj.rightAdjointLaxMonoidal
  let := Functor.monObjObj (F := R) (𝟙_ C)
  constructor
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm]
  simp only [rightAdjoint_tensorUnit_mul_eq adj, Equiv.symm_apply_apply, forget_δ, forget_map,
    braiding_hom_f']
  -- The centre forgetful tensor comparison is the identity on the underlying tensor.
  erw [Category.id_comp]
  exact HalfBraiding.β_hom_comp_tensorHom_comp_leftUnitor_hom
    (R.obj (𝟙_ C)).2 (adj.counit.app (𝟙_ C))

/-- The canonical commutative algebra carried by the right adjoint's value at the unit. -/
@[expose]
def rightAdjointCommMon {R : C ⥤ Center C} (adj : forget C ⊣ R) : CommMon (Center C) := by
  letI := adj.rightAdjointLaxMonoidal
  letI := Functor.monObjObj (F := R) (𝟙_ C)
  exact { X := R.obj (𝟙_ C), comm := rightAdjoint_tensorUnit_isCommMonObj adj }

/-- The underlying object of the canonical commutative algebra is the right adjoint's unit value. -/
@[simp]
theorem rightAdjointCommMon_X {R : C ⥤ Center C} (adj : forget C ⊣ R) :
    (rightAdjointCommMon adj).X = R.obj (𝟙_ C) := by
  rfl

/-- The bundled algebra uses the image monoid structure of the adjunction's lax functor.
Together with its exposed carrier, this identifies the scalar for the generic right-module lift. -/
theorem rightAdjointCommMon_mon {R : C ⥤ Center C} (adj : forget C ⊣ R) :
    letI := adj.rightAdjointLaxMonoidal
    (rightAdjointCommMon adj).mon = Functor.monObjObj (F := R) (𝟙_ C) := by
  rfl

/-- The unit of the bundled canonical algebra is the right adjoint's lax unit. -/
@[simp]
theorem rightAdjointCommMon_one {R : C ⥤ Center C} (adj : forget C ⊣ R) :
    letI := adj.rightAdjointLaxMonoidal
    MonObj.one (X := (rightAdjointCommMon adj).X) ≫
      eqToHom (rightAdjointCommMon_X adj) = Functor.LaxMonoidal.ε R := by
  let := adj.rightAdjointLaxMonoidal
  -- The bundled monoid is monObjObj at the unit; the carrier identification is reflexive.
  change (Functor.LaxMonoidal.ε R ≫ R.map (𝟙 (𝟙_ C))) ≫ 𝟙 _ = _
  simp only [Functor.map_id, Category.comp_id]

/-- The multiplication of the bundled algebra is the lax tensor comparison followed
by the image of the unit's left unitor. -/
@[simp]
theorem rightAdjointCommMon_mul {R : C ⥤ Center C} (adj : forget C ⊣ R) :
    letI := adj.rightAdjointLaxMonoidal
    eqToHom (congrArg (fun T ↦ T ⊗ T) (rightAdjointCommMon_X adj).symm) ≫
      MonObj.mul (X := (rightAdjointCommMon adj).X) ≫
        eqToHom (rightAdjointCommMon_X adj) =
          Functor.LaxMonoidal.μ R (𝟙_ C) (𝟙_ C) ≫ R.map (λ_ (𝟙_ C)).hom := by
  let := adj.rightAdjointLaxMonoidal
  -- Both carrier transports are identities in the defining monObjObj structure.
  change 𝟙 _ ≫ (Functor.LaxMonoidal.μ R (𝟙_ C) (𝟙_ C) ≫
      R.map (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

end Center
end CategoryTheory
