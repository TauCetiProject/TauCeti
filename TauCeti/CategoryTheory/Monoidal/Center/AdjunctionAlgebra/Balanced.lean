/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.AdjunctionAlgebra
public import TauCeti.CategoryTheory.Monoidal.Functor.RightMod
public import TauCeti.CategoryTheory.Monoidal.Mod.Sides
public import TauCeti.CategoryTheory.Monoidal.Mod.Tensor

/-!
# The balanced comparison for the canonical central algebra

Let `R` be right adjoint to the forgetful functor from the Drinfeld centre and let
`A = R.obj (𝟙_ C)` be its canonical commutative algebra.  The lax monoidal comparison of `R`
is balanced for the canonical module actions.  This file constructs the descended comparison
and its coherent lax monoidal structure on modules over `A`.

The left action is formed from the existing right-module lift using the reverse braiding on the
centre.  With this choice its associated bimodule has right action exactly the original right
action, without a symmetry or locality assumption.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS, 2015,
  Lemma 8.12.2 and equation (8.43).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonoidalOpposite Limits
open scoped CategoryTheory.MonObj

universe v u

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {R : C ⥤ Center C} (adj : forget C ⊣ R)

/-- The inverse of the original braiding of the centre, fixed before any local use of the reverse
braiding. -/
def centerBraidingInv (X Y : Center C) : Y ⊗ X ⟶ X ⊗ Y :=
  letI : BraidedCategory (Center C) := braidedCategoryCenter
  (β_ X Y).inv

/-- Under the reverse braiding, its inverse crossing cancels the inverse original crossing. -/
@[reassoc]
theorem reverseBraiding_inv_comp_centerBraidingInv (X Y : Center C) :
    letI := reverseBraiding (Center C)
    (β_ Y X).inv ≫ centerBraidingInv X Y = 𝟙 (X ⊗ Y) := by
  change (letI : BraidedCategory (Center C) := braidedCategoryCenter
    (β_ X Y).hom ≫ (β_ X Y).inv) = 𝟙 (X ⊗ Y)
  exact Iso.hom_inv_id (β_ X Y)

/-- The canonical central algebra remains commutative after reversing the braiding of the centre.
For equal inputs the reversed braiding is the inverse of the original braiding. -/
theorem rightAdjointCommMon_isCommMonObj_reverseBraiding :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    IsCommMonObj (R.obj (𝟙_ C)) := by
  let := adj.rightAdjointLaxMonoidal
  let A := R.obj (𝟙_ C)
  let := Functor.monObjObj (F := R) (𝟙_ C)
  let : IsCommMonObj A := rightAdjoint_tensorUnit_isCommMonObj adj
  have h : (β_ A A).inv ≫ MonObj.mul (X := A) = MonObj.mul (X := A) :=
    IsCommMonObj.mul_comm' A
  let := reverseBraiding (Center C)
  exact ⟨h⟩

/-- The actual left unit action supplied by the lax monoidal structure of the right adjoint. -/
def leftUnitAction (X : C) :
    R.obj (𝟙_ C) ⊗ R.obj X ⟶ R.obj X :=
  letI := adj.rightAdjointLaxMonoidal
  Functor.LaxMonoidal.μ R (𝟙_ C) X ≫ R.map (λ_ X).hom

/-- The canonical right-module lift, regarded as a left module using the reverse braiding.
Its left action is therefore the inverse original braiding followed by the existing right action.
This is a `def` rather than an `abbrev`, so that `simp` keeps it folded and uses the lemmas below
instead of unfolding the transport through `Mod.rightModEquivalence`. -/
@[expose]
def rightAdjointToMod :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    C ⥤ Mod (Center C) (R.obj (𝟙_ C)) := by
  letI := adj.rightAdjointLaxMonoidal
  letI := Functor.monObjObj (F := R) (𝟙_ C)
  letI := reverseBraiding (Center C)
  letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  let G : C ⥤ Mod (Center C)ᴹᵒᵖ (mop (R.obj (𝟙_ C))) :=
    { obj := fun X ↦
        { X := mop (R.obj X)
          mod :=
            { smul := (R.rightUnitAction X).mop
              one_smul := by
                apply Quiver.Hom.unmop_inj
                change R.obj X ◁ (Functor.LaxMonoidal.ε R ≫ R.map (𝟙 (𝟙_ C))) ≫
                  R.rightUnitAction X = (ρ_ (R.obj X)).hom
                simpa only [Functor.map_id, Category.comp_id] using R.rightUnitAction_unit X
              mul_smul := by
                apply Quiver.Hom.unmop_inj
                change R.obj X ◁ (Functor.LaxMonoidal.μ R (𝟙_ C) (𝟙_ C) ≫
                    R.map (λ_ (𝟙_ C)).hom) ≫ R.rightUnitAction X =
                  (α_ (R.obj X) (R.obj (𝟙_ C)) (R.obj (𝟙_ C))).inv ≫
                    R.rightUnitAction X ▷ R.obj (𝟙_ C) ≫ R.rightUnitAction X
                simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using
                  R.rightUnitAction_assoc X } }
      map := fun f ↦ Mod.Hom.mk' (R.map f).mop (by
        apply Quiver.Hom.unmop_inj
        exact R.rightUnitAction_naturality f)
      map_id := fun X ↦ by
        apply Mod.Hom.ext
        apply Quiver.Hom.unmop_inj
        exact R.map_id X
      map_comp := fun f g ↦ by
        apply Mod.Hom.ext
        apply Quiver.Hom.unmop_inj
        exact R.map_comp f g }
  exact G ⋙ (Mod.rightModEquivalence (R.obj (𝟙_ C))).inverse

@[simp]
theorem rightAdjointToMod_obj_X (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    ((rightAdjointToMod adj).obj X).X = R.obj X := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  exact Eq.symm (by rfl)

/-- The transported left action uses the inverse of the original centre braiding, not the
opposite crossing that would require locality. -/
@[simp]
theorem rightAdjointToMod_obj_smul (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    eqToHom (congrArg (fun T ↦ R.obj (𝟙_ C) ⊗ T)
        (rightAdjointToMod_obj_X adj X).symm) ≫
      ((rightAdjointToMod adj).obj X).mod.smul ≫
        eqToHom (rightAdjointToMod_obj_X adj X) =
          centerBraidingInv (R.obj X) (R.obj (𝟙_ C)) ≫ R.rightUnitAction X := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  change 𝟙 _ ≫ (centerBraidingInv (R.obj X) (R.obj (𝟙_ C)) ≫
    R.rightUnitAction X) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The transported module functor acts on morphisms by the original right-adjoint map. -/
@[simp]
theorem rightAdjointToMod_map_hom {X Y : C} (f : X ⟶ Y) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    ((rightAdjointToMod adj).map f).hom = R.map f := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  rfl

/-- The right action associated to the transported left module is exactly the original right
unit action. -/
theorem rightAdjointToMod_obj_rightAction (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    let A := R.obj (𝟙_ C)
    let M := (rightAdjointToMod adj).obj X
    (β_ A M.X).inv ≫ γ[A,M.X] = R.rightUnitAction X := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  dsimp only [rightAdjointToMod, Mod.rightModEquivalence, Mod.ofRightMod,
    Functor.comp_obj]
  change (β_ (R.obj (𝟙_ C)) (R.obj X)).inv ≫
      centerBraidingInv (R.obj X) (R.obj (𝟙_ C)) ≫ R.rightUnitAction X =
        R.rightUnitAction X
  rw [reverseBraiding_inv_comp_centerBraidingInv_assoc]

/-- After transporting both carriers through their public identifications, the right action
recovered from `rightAdjointToMod` agrees with the action of the existing
`Functor.toRightModOfUnit` lift. -/
theorem rightAdjointToMod_agrees_toRightModOfUnit (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    let A := R.obj (𝟙_ C)
    let M := (rightAdjointToMod adj).obj X
    eqToHom (congrArg (fun T ↦ MonoidalOpposite.mop A ⊗ T)
        (R.toRightModOfUnit_obj_X X).symm) ≫
      (R.toRightModOfUnit.obj X).mod.smul ≫
        eqToHom (R.toRightModOfUnit_obj_X X) =
      eqToHom (congrArg (fun T ↦ MonoidalOpposite.mop A ⊗ T)
          (congrArg MonoidalOpposite.mop (rightAdjointToMod_obj_X adj X)).symm) ≫
        ((β_ A M.X).inv ≫ γ[A,M.X]).mop ≫
          eqToHom (congrArg MonoidalOpposite.mop (rightAdjointToMod_obj_X adj X)) := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  simp only [R.toRightModOfUnit_obj_mod_smul]
  change (R.rightUnitAction X).mop = 𝟙 _ ≫
    ((β_ (R.obj (𝟙_ C)) (R.obj X)).inv ≫
      ((rightAdjointToMod adj).obj X).mod.smul).mop ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  exact congrArg Quiver.Hom.mop (rightAdjointToMod_obj_rightAction adj X).symm

private theorem halfBraiding_naturality_toUnit {Z U V : C} (b : HalfBraiding Z)
    (e : Z ⟶ V) (f : U ⟶ 𝟙_ C) :
    (b.β U).hom ≫ (f ⊗ₘ e) ≫ (λ_ V).hom =
      (e ⊗ₘ f) ≫ (ρ_ V).hom := by
  rw [MonoidalCategory.tensorHom_def f e, MonoidalCategory.tensorHom_def e f]
  rw [Category.assoc, ← b.naturality_assoc, b.β_tensorUnit_hom]
  simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]
  rw [← rightUnitor_naturality]
  rw [whisker_exchange_assoc]

/-- Transposing across the adjunction identifies the two unit actions through the original
half-braiding.  This is the crossing calculation underlying the balanced comparison. -/
theorem braiding_hom_comp_leftUnitAction (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    (β_ (R.obj X) (R.obj (𝟙_ C))).hom ≫ leftUnitAction adj X =
      R.rightUnitAction X := by
  let _ := adj.rightAdjointLaxMonoidal
  rw [Functor.rightUnitAction_def]
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm]
  simp only [leftUnitAction]
  rw [Adjunction.homEquiv_naturality_right_symm]
  rw [Adjunction.homEquiv_naturality_right_symm]
  simp only [Adjunction.rightAdjointLaxMonoidal_μ,
    Equiv.symm_apply_apply, forget_δ, forget_map, braiding_hom_f']
  erw [Category.id_comp, Category.id_comp]
  exact halfBraiding_naturality_toUnit (R.obj X).2
    (adj.counit.app X) (adj.counit.app (𝟙_ C))

/-- The left unit action is the inverse original centre braiding followed by the right unit
action.  No symmetry or locality hypothesis is used. -/
theorem leftUnitAction_eq_centerBraidingInv_comp (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    leftUnitAction adj X =
      centerBraidingInv (R.obj X) (R.obj (𝟙_ C)) ≫ R.rightUnitAction X := by
  let _ := adj.rightAdjointLaxMonoidal
  apply (cancel_epi (β_ (R.obj X) (R.obj (𝟙_ C))).hom).mp
  rw [braiding_hom_comp_leftUnitAction]
  rw [centerBraidingInv, Iso.hom_inv_id_assoc]

/-- Lax associativity with the tensor unit identifies the right action on the first factor with
the left action on the second factor. -/
theorem rightUnitAction_whisker_mu_eq_leftUnitAction (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    R.rightUnitAction X ▷ R.obj Y ≫ Functor.LaxMonoidal.μ R X Y =
      (α_ (R.obj X) (R.obj (𝟙_ C)) (R.obj Y)).hom ≫
        R.obj X ◁ leftUnitAction adj Y ≫ Functor.LaxMonoidal.μ R X Y := by
  let _ := adj.rightAdjointLaxMonoidal
  simp only [Functor.rightUnitAction_def, leftUnitAction, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h := congrArg (fun f ↦ f ≫ R.map (X ◁ (λ_ Y).hom))
    (Functor.LaxMonoidal.associativity R X (𝟙_ C) Y)
  simp only [Category.assoc, ← Functor.map_comp] at h
  calc
    _ = Functor.LaxMonoidal.μ R X (𝟙_ C) ▷ R.obj Y ≫
        Functor.LaxMonoidal.μ R (X ⊗ 𝟙_ C) Y ≫ R.map ((ρ_ X).hom ▷ Y) := by
      rw [Functor.LaxMonoidal.μ_natural_left]
    _ = Functor.LaxMonoidal.μ R X (𝟙_ C) ▷ R.obj Y ≫
        Functor.LaxMonoidal.μ R (X ⊗ 𝟙_ C) Y ≫
          R.map ((α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom) := by
      rw [MonoidalCategory.triangle]
    _ = (α_ (R.obj X) (R.obj (𝟙_ C)) (R.obj Y)).hom ≫
        R.obj X ◁ Functor.LaxMonoidal.μ R (𝟙_ C) Y ≫
          Functor.LaxMonoidal.μ R X (𝟙_ C ⊗ Y) ≫ R.map (X ◁ (λ_ Y).hom) := h
    _ = _ := by
      rw [Functor.LaxMonoidal.μ_natural_right]

/-- The lax tensor comparison is linear for the left unit actions. -/
theorem leftUnitAction_whisker_mu (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    (α_ (R.obj (𝟙_ C)) (R.obj X) (R.obj Y)).inv ≫
        leftUnitAction adj X ▷ R.obj Y ≫ Functor.LaxMonoidal.μ R X Y =
      R.obj (𝟙_ C) ◁ Functor.LaxMonoidal.μ R X Y ≫
        leftUnitAction adj (X ⊗ Y) := by
  let _ := adj.rightAdjointLaxMonoidal
  have h := congrArg (fun f ↦
      (α_ (R.obj (𝟙_ C)) (R.obj X) (R.obj Y)).inv ≫ f ≫
        R.map (λ_ (X ⊗ Y)).hom)
    (Functor.LaxMonoidal.associativity R (𝟙_ C) X Y)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp] at h
  simp only [leftUnitAction, comp_whiskerRight, Category.assoc]
  calc
    _ = (α_ (R.obj (𝟙_ C)) (R.obj X) (R.obj Y)).inv ≫
        Functor.LaxMonoidal.μ R (𝟙_ C) X ▷ R.obj Y ≫
          Functor.LaxMonoidal.μ R (𝟙_ C ⊗ X) Y ≫
            R.map ((λ_ X).hom ▷ Y) := by
      rw [Functor.LaxMonoidal.μ_natural_left]
    _ = (α_ (R.obj (𝟙_ C)) (R.obj X) (R.obj Y)).inv ≫
        Functor.LaxMonoidal.μ R (𝟙_ C) X ▷ R.obj Y ≫
          Functor.LaxMonoidal.μ R (𝟙_ C ⊗ X) Y ≫
            R.map ((α_ (𝟙_ C) X Y).hom ≫ (λ_ (X ⊗ Y)).hom) := by
      rw [MonoidalCategory.leftUnitor_whiskerRight]
    _ = _ := h

section Balanced

variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Center C,
    PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

omit [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Center C,
    PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)] in
/-- The right-adjoint lax tensor comparison identifies the right action on its first input with
the transported left action on its second input. -/
theorem laxComparison_balanced (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    let A := R.obj (𝟙_ C)
    let M := (rightAdjointToMod adj).obj X
    let N := (rightAdjointToMod adj).obj Y
    ((β_ A M.X).inv ≫ γ[A,M.X]) ▷ N.X ≫
        Functor.LaxMonoidal.μ R X Y =
      (α_ M.X A N.X).hom ≫ M.X ◁ γ[A,N.X] ≫
        Functor.LaxMonoidal.μ R X Y := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  dsimp only [rightAdjointToMod, Mod.rightModEquivalence, Mod.ofRightMod,
    Functor.comp_obj]
  change (((β_ (R.obj (𝟙_ C)) (R.obj X)).inv ≫
      (centerBraidingInv (R.obj X) (R.obj (𝟙_ C)) ≫ R.rightUnitAction X)) ▷ R.obj Y) ≫
        Functor.LaxMonoidal.μ R X Y =
    (α_ (R.obj X) (R.obj (𝟙_ C)) (R.obj Y)).hom ≫
      R.obj X ◁ (centerBraidingInv (R.obj Y) (R.obj (𝟙_ C)) ≫
        R.rightUnitAction Y) ≫ Functor.LaxMonoidal.μ R X Y
  rw [reverseBraiding_inv_comp_centerBraidingInv_assoc]
  rw [← leftUnitAction_eq_centerBraidingInv_comp adj Y]
  exact rightUnitAction_whisker_mu_eq_leftUnitAction adj X Y

/-- The lax tensor comparison descended to the balanced tensor product, before bundling its
module-linearity. -/
noncomputable def balancedComparisonHom (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    (((rightAdjointToMod adj).obj X ⊗ (rightAdjointToMod adj).obj Y).X ⟶
      ((rightAdjointToMod adj).obj (X ⊗ Y)).X) := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  exact Mod.tensorDesc (Functor.LaxMonoidal.μ R X Y) (laxComparison_balanced adj X Y)

/-- On representatives, the descended comparison is the original lax tensor comparison. -/
@[reassoc (attr := simp)]
theorem tensorπ_balancedComparisonHom (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    Mod.tensorπ ((rightAdjointToMod adj).obj X) ((rightAdjointToMod adj).obj Y) ≫
      balancedComparisonHom adj X Y = Functor.LaxMonoidal.μ R X Y := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  exact Mod.tensorπ_tensorDesc _ _

omit [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Center C,
    PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)] in
/-- Module-linearity of the lax comparison before passing to the quotient. -/
theorem laxComparison_linear_on_representatives (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    let A := R.obj (𝟙_ C)
    let M := (rightAdjointToMod adj).obj X
    let N := (rightAdjointToMod adj).obj Y
    let P := (rightAdjointToMod adj).obj (X ⊗ Y)
    (α_ A M.X N.X).inv ≫ γ[A,M.X] ▷ N.X ≫ Functor.LaxMonoidal.μ R X Y =
      A ◁ Functor.LaxMonoidal.μ R X Y ≫ γ[A,P.X] := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  dsimp only [rightAdjointToMod, Mod.rightModEquivalence, Mod.ofRightMod,
    Functor.comp_obj]
  change (α_ (R.obj (𝟙_ C)) (R.obj X) (R.obj Y)).inv ≫
      (centerBraidingInv (R.obj X) (R.obj (𝟙_ C)) ≫ R.rightUnitAction X) ▷ R.obj Y ≫
        Functor.LaxMonoidal.μ R X Y =
    R.obj (𝟙_ C) ◁ Functor.LaxMonoidal.μ R X Y ≫
      centerBraidingInv (R.obj (X ⊗ Y)) (R.obj (𝟙_ C)) ≫
        R.rightUnitAction (X ⊗ Y)
  rw [← leftUnitAction_eq_centerBraidingInv_comp adj X,
    ← leftUnitAction_eq_centerBraidingInv_comp adj (X ⊗ Y)]
  exact leftUnitAction_whisker_mu adj X Y

/-- The descended comparison intertwines the module actions. -/
theorem balancedComparisonHom_linear (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    let A := R.obj (𝟙_ C)
    let M := (rightAdjointToMod adj).obj X
    let N := (rightAdjointToMod adj).obj Y
    let P := (rightAdjointToMod adj).obj (X ⊗ Y)
    γ[A,(M ⊗ N).X] ≫ balancedComparisonHom adj X Y =
      A ◁ balancedComparisonHom adj X Y ≫ γ[A,P.X] := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  let A := R.obj (𝟙_ C)
  let M := (rightAdjointToMod adj).obj X
  let N := (rightAdjointToMod adj).obj Y
  apply (cancel_epi (A ◁ Mod.tensorπ M N)).mp
  rw [Mod.whiskerLeft_tensorπ_smul_assoc]
  rw [tensorπ_balancedComparisonHom]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [tensorπ_balancedComparisonHom]
  exact laxComparison_linear_on_representatives adj X Y

/-- The balanced comparison as a morphism of modules. -/
noncomputable def balancedComparison (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    (rightAdjointToMod adj).obj X ⊗ (rightAdjointToMod adj).obj Y ⟶
      (rightAdjointToMod adj).obj (X ⊗ Y) := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  exact Mod.Hom.mk' (balancedComparisonHom adj X Y) (balancedComparisonHom_linear adj X Y)

@[simp]
theorem balancedComparison_hom (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    (balancedComparison adj X Y).hom = balancedComparisonHom adj X Y := by
  rfl

/-- The bundled comparison still has the prescribed value on representatives. This is not a
`simp` lemma, since `simp` rewrites its left-hand side with `balancedComparison_hom` and
`tensorπ_balancedComparisonHom`. -/
@[reassoc]
theorem tensorπ_balancedComparison_hom (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    Mod.tensorπ ((rightAdjointToMod adj).obj X) ((rightAdjointToMod adj).obj Y) ≫
      (balancedComparison adj X Y).hom = Functor.LaxMonoidal.μ R X Y := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  exact tensorπ_balancedComparisonHom adj X Y

/-- Naturality of the balanced comparison follows from naturality of the adjunction's lax
tensorator after cancelling the quotient map. -/
theorem balancedComparison_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    ((rightAdjointToMod adj).map f ⊗ₘ (rightAdjointToMod adj).map g) ≫
        balancedComparison adj X' Y' =
      balancedComparison adj X Y ≫ (rightAdjointToMod adj).map (f ⊗ₘ g) := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  apply Mod.Hom.ext
  apply (cancel_epi (Mod.tensorπ ((rightAdjointToMod adj).obj X)
    ((rightAdjointToMod adj).obj Y))).mp
  simp only [Mod.comp_hom']
  rw [Mod.tensorπ_tensorHom_hom_assoc]
  rw [tensorπ_balancedComparison_hom]
  rw [← Category.assoc]
  rw [tensorπ_balancedComparison_hom]
  simp only [rightAdjointToMod_map_hom]
  exact Functor.LaxMonoidal.μ_natural R f g

/-- The lax unit is the canonical identity from the regular module to the module at the tensor
unit. -/
noncomputable def balancedUnit :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    𝟙_ (Mod (Center C) (R.obj (𝟙_ C))) ⟶ (rightAdjointToMod adj).obj (𝟙_ C) := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  refine Mod.Hom.mk' (𝟙 (R.obj (𝟙_ C))) ?_
  change leftUnitAction adj (𝟙_ C) ≫ 𝟙 _ =
    R.obj (𝟙_ C) ◁ 𝟙 _ ≫
      centerBraidingInv (R.obj (𝟙_ C)) (R.obj (𝟙_ C)) ≫
        R.rightUnitAction (𝟙_ C)
  simpa only [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] using
    leftUnitAction_eq_centerBraidingInv_comp adj (𝟙_ C)

@[simp]
theorem balancedUnit_hom :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    (balancedUnit adj).hom = 𝟙 (R.obj (𝟙_ C)) := by
  rfl

/-- Associativity of the balanced comparisons. -/
theorem balancedComparison_associativity (X Y Z : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    balancedComparison adj X Y ▷ (rightAdjointToMod adj).obj Z ≫
        balancedComparison adj (X ⊗ Y) Z ≫ (rightAdjointToMod adj).map (α_ X Y Z).hom =
      (α_ ((rightAdjointToMod adj).obj X) ((rightAdjointToMod adj).obj Y)
        ((rightAdjointToMod adj).obj Z)).hom ≫
        (rightAdjointToMod adj).obj X ◁ balancedComparison adj Y Z ≫
          balancedComparison adj X (Y ⊗ Z) := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  let M := (rightAdjointToMod adj).obj X
  let N := (rightAdjointToMod adj).obj Y
  let P := (rightAdjointToMod adj).obj Z
  apply Mod.Hom.ext
  apply (cancel_epi (Mod.tensorπ (M ⊗ N) P)).mp
  apply (cancel_epi (Mod.tensorπ M N ▷ P.X)).mp
  simp only [Mod.comp_hom']
  rw [Mod.tensorπ_whiskerRight_hom_assoc]
  slice_lhs 3 4 => rw [tensorπ_balancedComparison_hom]
  slice_lhs 1 2 => rw [← comp_whiskerRight, tensorπ_balancedComparison_hom]
  rw [rightAdjointToMod_map_hom]
  rw [Mod.tensorπ_associator_hom_hom_assoc]
  rw [Mod.tensorπ_whiskerLeft_hom_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, tensorπ_balancedComparison_hom]
  rw [tensorπ_balancedComparison_hom]
  exact Functor.LaxMonoidal.associativity R X Y Z

/-- Left unitality of the balanced comparison. -/
theorem balancedComparison_left_unitality (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    (λ_ ((rightAdjointToMod adj).obj X)).hom =
      balancedUnit adj ▷ (rightAdjointToMod adj).obj X ≫
        balancedComparison adj (𝟙_ C) X ≫ (rightAdjointToMod adj).map (λ_ X).hom := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  let M := (rightAdjointToMod adj).obj X
  apply Mod.Hom.ext
  apply (cancel_epi (Mod.tensorπ (𝟙_ (Mod (Center C) (R.obj (𝟙_ C)))) M)).mp
  simp only [Mod.comp_hom']
  rw [Mod.tensorπ_leftUnitor_hom_hom]
  rw [Mod.tensorπ_whiskerRight_hom_assoc]
  slice_rhs 2 3 => rw [tensorπ_balancedComparison_hom]
  dsimp [M, rightAdjointToMod, Mod.rightModEquivalence, Mod.ofRightMod,
    Mod.regular, Functor.comp_obj, Functor.comp_map, balancedUnit]
  change centerBraidingInv (R.obj X) (R.obj (𝟙_ C)) ≫ R.rightUnitAction X =
    𝟙 (R.obj (𝟙_ C)) ▷ R.obj X ≫
      Functor.LaxMonoidal.μ R (𝟙_ C) X ≫ R.map (λ_ X).hom
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact (leftUnitAction_eq_centerBraidingInv_comp adj X).symm

/-- Right unitality of the balanced comparison. -/
theorem balancedComparison_right_unitality (X : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    (ρ_ ((rightAdjointToMod adj).obj X)).hom =
      (rightAdjointToMod adj).obj X ◁ balancedUnit adj ≫
        balancedComparison adj X (𝟙_ C) ≫ (rightAdjointToMod adj).map (ρ_ X).hom := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  let M := (rightAdjointToMod adj).obj X
  apply Mod.Hom.ext
  apply (cancel_epi (Mod.tensorπ M (𝟙_ (Mod (Center C) (R.obj (𝟙_ C)))))).mp
  simp only [Mod.comp_hom']
  rw [Mod.tensorπ_rightUnitor_hom_hom]
  rw [Mod.tensorπ_whiskerLeft_hom_assoc]
  slice_rhs 2 3 => rw [tensorπ_balancedComparison_hom]
  rw [rightAdjointToMod_obj_rightAction]
  rw [balancedUnit_hom, rightAdjointToMod_map_hom]
  change R.rightUnitAction X =
    R.obj X ◁ 𝟙 (R.obj (𝟙_ C)) ≫
      Functor.LaxMonoidal.μ R X (𝟙_ C) ≫ R.map (ρ_ X).hom
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact Functor.rightUnitAction_def R X

/-- The canonical lift of the right adjoint to modules over its central algebra is lax monoidal
for the balanced tensor product. -/
@[instance_reducible]
noncomputable def rightAdjointBalancedLaxMonoidal :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    (rightAdjointToMod adj).LaxMonoidal := by
  let _ := adj.rightAdjointLaxMonoidal
  let _ := Functor.monObjObj (F := R) (𝟙_ C)
  let _ := reverseBraiding (Center C)
  let _ := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
  refine ⟨balancedUnit adj, balancedComparison adj, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f X'
    simpa only [← tensorHom_id, ← (rightAdjointToMod adj).map_id] using
      balancedComparison_natural adj f (𝟙 X')
  · intro X Y X' f
    simpa only [← id_tensorHom, ← (rightAdjointToMod adj).map_id] using
      balancedComparison_natural adj (𝟙 X') f
  · exact balancedComparison_associativity adj
  · exact balancedComparison_left_unitality adj
  · exact balancedComparison_right_unitality adj

@[simp]
theorem rightAdjointBalancedLaxMonoidal_ε :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    letI := rightAdjointBalancedLaxMonoidal adj
    Functor.LaxMonoidal.ε (rightAdjointToMod adj) = balancedUnit adj := by
  rfl

@[simp]
theorem rightAdjointBalancedLaxMonoidal_μ (X Y : C) :
    letI := adj.rightAdjointLaxMonoidal
    letI := Functor.monObjObj (F := R) (𝟙_ C)
    letI := reverseBraiding (Center C)
    letI := rightAdjointCommMon_isCommMonObj_reverseBraiding adj
    letI := rightAdjointBalancedLaxMonoidal adj
    Functor.LaxMonoidal.μ (rightAdjointToMod adj) X Y = balancedComparison adj X Y := by
  rfl

end Balanced

end CategoryTheory.Center
