/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

/- AI assistance: aided by Muse Spark and Codex. -/

import TauCeti.CategoryTheory.Monoidal.Center.Induction.FiniteEnd
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases

/-!
# Examples of the finite central induction end

The rigid construction has its expected generator and unit evaluations and is preserved by both
tensor actions. In the module example over the group algebra of the cyclic group of order two
in characteristic two, a compatible nilpotent is visible on the regular module and becomes zero
on the simple augmentation quotient. The quotient does not split.
-/


open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ProjectiveGenerator CategoryTheory.Center TauCeti

universe u v s

namespace CategoryTheory.Center

noncomputable section
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type s) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C] [MonoidalLinear k C]
  {P : C} [Projective P] {ι : Type*} [Fintype ι]
  (F : ∀ Y, Presentation P Y) (b : Module.Basis ι k (P ⟶ P)) (X U : C)

example : (finiteInductionWedge k F b X).pt ⟶ P ⊗ (X ⊗ Pᘁ) :=
  finiteInductionπ k F b X P

example : (finiteInductionWedge k F b X).pt ⟶ X :=
  finiteInductionπ k F b X (𝟙_ C) ≫
    (λ_ (X ⊗ (RightRigidCategory.rightDual (𝟙_ C)).rightDual)).hom ≫
    X ◁ (rightDualUnitIso C).hom ≫ (ρ_ X).hom

example :
    finiteInductionπ k F b X P = kernel.ι (generatorDifference (inductionEndBifunctor X) k b) :=
  finiteEndWedge_ι_generator _ k b F (inductionEndBifunctor_takesPresentationsToKernels X F)

example : IsLimit (finiteInductionWedge k F b X) := finiteInductionIsLimit k F b X

example :
    PreservesLimit (multicospanIndexEnd (inductionEndBifunctor X)).multicospan (tensorLeft U) :=
  preservesInductionEndTensorLeft k F b X U

example :
    PreservesLimit (multicospanIndexEnd (inductionEndBifunctor X)).multicospan (tensorRight U) :=
  preservesInductionEndTensorRight k F b X U

example : HasEnd (inductionEndBifunctor X) := hasInductionEnd k F b X

end
end CategoryTheory.Center

namespace CategoryTheory.ProjectiveGenerator.Examples

open CategoryTheory Opposite

noncomputable section

abbrev R := AddMonoidAlgebra (ZMod 2) (ZMod 2)

example : Finite R :=
  Finite.of_injective (fun r : R ↦ (r.coeff : ZMod 2 → ZMod 2))
    (fun _ _ h ↦ AddMonoidAlgebra.coeff_injective (DFunLike.coe_injective h))

def augmentation : R →+* ZMod 2 :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id _) 1 (fun _ _ ↦ Commute.one_right _)

local instance : Module R (ZMod 2) := Module.compHom _ augmentation

def radicalElement : R :=
  AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1

theorem radicalElement_ne_zero : radicalElement ≠ 0 := by
  intro h
  have eq := congrArg (fun a : R ↦ a.coeff 1) h
  simp [radicalElement] at eq

theorem radicalElement_sq : radicalElement * radicalElement = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  simp [radicalElement, add_mul, mul_add, AddMonoidAlgebra.single_mul_single, h,
    add_left_comm, add_comm, ← AddMonoidAlgebra.single_add]

/-- The cyclic group algebra in characteristic two contains a nonzero square-zero element. -/
public theorem exists_nonzero_square_zero_cyclic_two_group_algebra :
    ∃ ε : AddMonoidAlgebra (ZMod 2) (ZMod 2), ε ≠ 0 ∧ ε * ε = 0 :=
  ⟨radicalElement, radicalElement_ne_zero, radicalElement_sq⟩

theorem augmentation_radicalElement : augmentation radicalElement = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  simp [augmentation, radicalElement, AddMonoidAlgebra.liftNCRingHom_single, h]

abbrev regular : ModuleCat R := ModuleCat.of R R
example : Projective regular := inferInstance

abbrev simple : ModuleCat R := ModuleCat.of R (ZMod 2)

def radicalRegular : regular ⟶ regular :=
  ModuleCat.ofHom
    { toFun := fun x ↦ radicalElement * x
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ mul_left_comm _ _ _ }

def radicalSimple : simple ⟶ simple :=
  ModuleCat.ofHom
    { toFun := fun x : ZMod 2 ↦ augmentation radicalElement * x
      map_add' := fun _ _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ mul_left_comm _ _ _ }

def quotient : regular ⟶ simple :=
  ModuleCat.ofHom
    { toFun := augmentation
      map_add' := augmentation.map_add
      map_smul' := augmentation.map_mul }

theorem generator_equation (f : regular ⟶ regular) :
    radicalRegular ≫ f = f ≫ radicalRegular := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact f.hom.map_smul radicalElement x

theorem radicalRegular_ne_zero : radicalRegular ≠ 0 := by
  intro h
  have eq := congrArg (fun f : regular ⟶ regular ↦ f.hom 1) h
  exact radicalElement_ne_zero (by simpa [radicalRegular] using eq)

theorem radicalRegular_sq : radicalRegular ≫ radicalRegular = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change radicalElement * (radicalElement * x) = 0
  rw [← mul_assoc, radicalElement_sq, zero_mul]

theorem radicalSimple_eq_zero : radicalSimple = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change augmentation radicalElement * x = 0
  rw [augmentation_radicalElement, zero_mul]

theorem quotient_commutes : radicalRegular ≫ quotient = quotient ≫ radicalSimple := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact augmentation.map_mul _ _

theorem quotient_surjective : Function.Surjective quotient.hom := by
  intro x
  refine ⟨AddMonoidAlgebra.single 0 x, ?_⟩
  change augmentation (AddMonoidAlgebra.single 0 x) = x
  rw [augmentation, AddMonoidAlgebra.liftNCRingHom_single]
  simp

theorem simple_isSimpleModule : IsSimpleModule R (ZMod 2) := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨inferInstance, fun x hx y ↦ ?_⟩
  have hx' : x = 1 := by
    fin_cases x
    · exact (hx rfl).elim
    · rfl
  subst x
  refine ⟨AddMonoidAlgebra.single 0 y, ?_⟩
  change augmentation (AddMonoidAlgebra.single 0 y) * 1 = y
  rw [augmentation, AddMonoidAlgebra.liftNCRingHom_single]
  simp

theorem radical_mul (r : R) : radicalElement * r =
    AddMonoidAlgebra.single 0 (augmentation r) + AddMonoidAlgebra.single 1 (augmentation r) := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add r r' hr hr' =>
    simp [mul_add, hr, hr', AddMonoidAlgebra.single_add, add_comm, add_left_comm]
  | single a x =>
    have haug : augmentation (AddMonoidAlgebra.single a x) = x := by
      rw [augmentation, AddMonoidAlgebra.liftNCRingHom_single]
      simp
    rw [haug]
    fin_cases a
    · change radicalElement * AddMonoidAlgebra.single (0 : ZMod 2) x = _
      simp [radicalElement, add_mul, AddMonoidAlgebra.single_mul_single]
    · change radicalElement * AddMonoidAlgebra.single (1 : ZMod 2) x = _
      have h : (1 : ZMod 2) + 1 = 0 := by decide
      simp [radicalElement, add_mul, AddMonoidAlgebra.single_mul_single, h, add_comm]

theorem quotient_does_not_split : ¬ ∃ s : simple ⟶ regular, s ≫ quotient = 𝟙 simple := by
  rintro ⟨s, hs⟩
  have eq := s.hom.map_smul radicalElement (1 : ZMod 2)
  change s.hom (augmentation radicalElement * 1) = radicalElement * s.hom 1 at eq
  rw [augmentation_radicalElement, zero_mul, map_zero] at eq
  have hf : augmentation (s.hom 1) = 1 :=
    congrArg (fun q : simple ⟶ simple ↦ q.hom (1 : ZMod 2)) hs
  rw [radical_mul, hf] at eq
  exact radicalElement_ne_zero eq.symm

abbrev homBifunctor := (preadditiveYoneda (C := ModuleCat R)).flip

def radicalEntry : AddCommGrpCat.of ℤ ⟶ ((homBifunctor.obj (op regular)).obj regular) :=
  AddCommGrpCat.ofHom
    { toFun := fun n ↦ n • radicalRegular
      map_zero' := zero_zsmul _
      map_add' := fun m n ↦ add_zsmul _ m n }

theorem radicalEntry_compatible : ProjectiveGenerator.Compatible homBifunctor radicalEntry := by
  intro f
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  change (n • radicalRegular) ≫ f = f ≫ (n • radicalRegular)
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, generator_equation]

end
end CategoryTheory.ProjectiveGenerator.Examples
