/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import TauCeti.CategoryTheory.Monoidal.Braided.Shift
public import TauCeti.CategoryTheory.Monoidal.GradedCentralRing.Commutativity
import TauCeti.CategoryTheory.Monoidal.Shift

/-!
# The graded endomorphism ring of the unit

Let `C` be a braided monoidal category with shifts by `A` which are compatible with the braided
monoidal structure. The shifts `(𝟙_ C)⟦a⟧` of the unit form a monoidal family of objects indexed by
`A`, with structure maps `(𝟙_ C)⟦m⟧ ⊗ (𝟙_ C)⟦n⟧ ≅ (𝟙_ C)⟦m + n⟧`. The graded central ring of this
family (`TauCeti.GradedCentralRing`) has the shifted morphisms `𝟙_ C ⟶ (𝟙_ C)⟦n⟧` in degree `n`.
It is the graded endomorphism ring `End*(𝟙_ C)`: its product, which is defined by the tensor
product, is the composition of shifted morphisms (`TauCeti.homMul_unitShifts`).

For a symmetric monoidal category with shifts by `ℤ` and the signed interchange law, for example a
tensor triangulated category, the self-braiding of `(𝟙_ C)⟦1⟧` is `-1`. So this ring is graded
commutative: `f * g = (-1) ^ (m * n) • g * f` for `f` of degree `m` and `g` of degree `n`.

## Main declarations

* `TauCeti.unitShifts C A`: the family of the shifts of the unit;
* `TauCeti.unitShiftsMonoidal`: this family is monoidal;
* `TauCeti.homMul_unitShifts`: the product is the composition of shifted morphisms;
* `TauCeti.braidingSign_unitShifts`: the signs of the braiding on the shifts of the unit are
  `(-1) ^ (m * n)`;
* `TauCeti.of_mul_of_unitShifts` and `TauCeti.isEpsilonCommutative_unitShifts`: the graded
  endomorphism ring of the unit is graded commutative.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Section 3.
* M. Hovey, J. H. Palmieri, N. P. Strickland, *Axiomatic stable homotopy theory*, Mem. Amer. Math.
  Soc. 610 (1997), Appendix A.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace TauCeti

section Family

variable (C A : Type*) [Category* C] [MonoidalCategory C] [AddCommMonoid A] [HasShift C A]

/-- The family of the shifts `(𝟙_ C)⟦a⟧` of the unit, as a functor from the discrete category on
`A`. -/
@[expose]
def unitShifts : Discrete A ⥤ C := Discrete.functor fun a ↦ (𝟙_ C)⟦a⟧

variable {A} in
@[simp]
lemma unitShifts_obj (a : Discrete A) : (unitShifts C A).obj a = (𝟙_ C)⟦a.as⟧ := (rfl)

variable [∀ Y : C, (tensorRight Y).CommShift A]

variable {A} in
/-- The isomorphism `(𝟙_ C)⟦m⟧ ⊗ (𝟙_ C)⟦n⟧ ≅ (𝟙_ C)⟦k⟧` for `m + n = k`, which moves the shift by
`m` of the first factor out of the tensor product. -/
def unitShiftsμIso {m n k : A} (h : m + n = k) : (𝟙_ C)⟦m⟧ ⊗ (𝟙_ C)⟦n⟧ ≅ (𝟙_ C)⟦k⟧ :=
  ((tensorRight ((𝟙_ C)⟦n⟧)).commShiftIso m).app (𝟙_ C) ≪≫
    (shiftFunctor C m).mapIso (λ_ ((𝟙_ C)⟦n⟧)) ≪≫
      ((shiftFunctorAdd' C n m k ((add_comm n m).trans h)).app (𝟙_ C)).symm

variable {A} in
lemma unitShiftsμIso_hom {m n k : A} (h : m + n = k) :
    (unitShiftsμIso C h).hom = ((tensorRight ((𝟙_ C)⟦n⟧)).commShiftIso m).hom.app (𝟙_ C) ≫
      (λ_ ((𝟙_ C)⟦n⟧)).hom⟦m⟧' ≫
        (shiftFunctorAdd' C n m k ((add_comm n m).trans h)).inv.app (𝟙_ C) := (rfl)

variable {C A}

private lemma unitShiftsμIso_hom_comp_map {m n k l : A} (h : m + n = k)
    (f : (⟨k⟩ : Discrete A) ⟶ ⟨l⟩) :
    (unitShiftsμIso C h).hom ≫ (unitShifts C A).map f =
      (unitShiftsμIso C (h.trans (Discrete.eq_of_hom f))).hom := by
  obtain rfl : k = l := Discrete.eq_of_hom f
  rw [Discrete.functor_map_id]
  exact Category.comp_id _

private lemma unitShiftsμIso_zero_left (n : A) :
    (shiftFunctorZero C A).inv.app (𝟙_ C) ▷ (𝟙_ C)⟦n⟧ ≫ (unitShiftsμIso C (zero_add n)).hom =
      (λ_ _).hom := by
  have h := (shiftFunctorZero C A).hom.naturality (λ_ ((𝟙_ C)⟦n⟧)).hom
  dsimp at h
  rw [unitShiftsμIso_hom, Functor.commShiftIso_zero, Functor.CommShift.isoZero_hom_app,
    shiftFunctorAdd'_add_zero_inv_app]
  simp only [Functor.flip_obj_map, curriedTensor_map_app, Category.assoc,
    ← comp_whiskerRight_assoc]
  rw [Iso.inv_hom_id_app, h]
  simp

variable [BraidedCategory C] [∀ X : C, (tensorLeft X).CommShift A]
  [IsCompatibleWithShift C A]
  [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

private lemma unitShiftsμIso_zero_right (m : A) :
    (𝟙_ C)⟦m⟧ ◁ (shiftFunctorZero C A).inv.app (𝟙_ C) ≫ (unitShiftsμIso C (add_zero m)).hom =
      (ρ_ _).hom := by
  have h := commShiftIso_tensorRight_rightUnitor (𝟙_ C) m
  have h' (f : 𝟙_ C ⟶ (𝟙_ C)⟦(0 : A)⟧) :
      (𝟙_ C ◁ f)⟦m⟧' ≫ (λ_ _).hom⟦m⟧' = (λ_ (𝟙_ C)).hom⟦m⟧' ≫ f⟦m⟧' := by
    simp only [← Functor.map_comp, leftUnitor_naturality]
  rw [unitShiftsμIso_hom, shiftFunctorAdd'_zero_add_inv_app, shift_whiskerLeft]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  dsimp
  rw [reassoc_of% h', ← h, unitors_equal, ← Functor.map_comp, Iso.inv_hom_id_app]
  simp

private lemma unitShiftsμIso_assoc {m n p mn np k : A} (hmn : m + n = mn) (hnp : n + p = np)
    (h : mn + p = k) (h' : m + np = k) :
    (unitShiftsμIso C hmn).hom ▷ (𝟙_ C)⟦p⟧ ≫ (unitShiftsμIso C h).hom =
      (α_ _ _ _).hom ≫ (𝟙_ C)⟦m⟧ ◁ (unitShiftsμIso C hnp).hom ≫ (unitShiftsμIso C h').hom := by
  have h₁ := commShiftIso_tensorRight_associator (𝟙_ C) ((𝟙_ C)⟦n⟧) ((𝟙_ C)⟦p⟧) m
  have h₂ := shiftFunctorAdd'_assoc_inv_app p n m np mn k ((add_comm p n).trans hnp)
    ((add_comm n m).trans hmn) (by rw [add_comm p n, hnp, add_comm, h']) (𝟙_ C)
  have h₃ := (tensorRight ((𝟙_ C)⟦p⟧)).commShiftIso_add' ((add_comm n m).trans hmn)
  have h₄ := (shiftFunctorAdd' C n m mn ((add_comm n m).trans hmn)).inv.naturality
    (λ_ ((𝟙_ C)⟦p⟧)).hom
  have h₅ := (tensorRight ((𝟙_ C)⟦p⟧)).commShiftIso_hom_naturality (λ_ ((𝟙_ C)⟦n⟧)).hom m
  have h₆ {X Y : C} (f : X ⟶ Y) :
      (𝟙_ C ◁ f)⟦m⟧' ≫ (λ_ Y).hom⟦m⟧' = (λ_ X).hom⟦m⟧' ≫ f⟦m⟧' := by
    simp only [← Functor.map_comp, leftUnitor_naturality]
  -- Move the shift by `m` out of the triple tensor product on both sides.
  simp only [unitShiftsμIso_hom, h₃, Functor.CommShift.isoAdd'_hom_app, shift_whiskerLeft,
    Category.assoc, Iso.inv_hom_id_app_assoc]
  dsimp at h₁ h₄ h₅ h₆ ⊢
  simp only [comp_whiskerRight, Functor.map_comp, whiskerLeft_comp, Category.assoc]
  have h₇ := congrArg (· ▷ (𝟙_ C)⟦p⟧) ((shiftFunctorAdd' C n m mn
    ((add_comm n m).trans hmn)).inv_hom_id_app (𝟙_ C))
  dsimp at h₇
  rw [comp_whiskerRight, id_whiskerRight] at h₇
  rw [reassoc_of% h₇]
  simp only [reassoc_of% h₆, h₂, ← reassoc_of% h₄, reassoc_of% h₅, ← reassoc_of% h₁,
    leftUnitor_whiskerRight, Functor.map_comp, Category.assoc]

variable (C A) in
/-- The family of the shifts of the unit is monoidal, by the isomorphisms
`TauCeti.unitShiftsμIso`. -/
instance unitShiftsMonoidal : (unitShifts C A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (shiftFunctorZero C A).symm.app (𝟙_ C)
      μIso a b := unitShiftsμIso C (m := a.as) (n := b.as) rfl
      μIso_hom_natural_left := by
        rintro ⟨a⟩ ⟨b⟩ f ⟨c⟩
        obtain rfl := Discrete.eq_of_hom f
        simp [Discrete.functor_map_id]
      μIso_hom_natural_right := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f
        obtain rfl := Discrete.eq_of_hom f
        simp [Discrete.functor_map_id]
      associativity := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact (congrArg _ (unitShiftsμIso_hom_comp_map _ _)).trans
          (unitShiftsμIso_assoc rfl rfl _ rfl)
      left_unitality := by
        rintro ⟨a⟩
        exact ((congrArg _ (unitShiftsμIso_hom_comp_map _ _)).trans
          (unitShiftsμIso_zero_left a)).symm
      right_unitality := by
        rintro ⟨a⟩
        exact ((congrArg _ (unitShiftsμIso_hom_comp_map _ _)).trans
          (unitShiftsμIso_zero_right a)).symm }

/-- The unit map of the family of the shifts of the unit. -/
@[simp]
lemma unitShifts_discreteε :
    (unitShifts C A).discreteε = (shiftFunctorZero C A).inv.app (𝟙_ C) := by
  rw [Functor.discreteε_def]
  exact Functor.CoreMonoidal.toLaxMonoidal_ε _

/-- The structure maps of the family of the shifts of the unit. -/
lemma unitShifts_discreteμ {m n k : A} (h : m + n = k) :
    (unitShifts C A).discreteμ h = (unitShiftsμIso C h).hom := by
  rw [Functor.discreteμ_def]
  exact unitShiftsμIso_hom_comp_map rfl _

/-- The product of homogeneous elements of the graded central ring of the shifts of the unit is the
composition of shifted morphisms. -/
theorem homMul_unitShifts {m n k : A} (h : m + n = k) (f : ShiftedHom (𝟙_ C) (𝟙_ C) m)
    (g : ShiftedHom (𝟙_ C) (𝟙_ C) n) :
    GradedCentralRing.homMul (unitShifts C A) h f g = f.comp g ((add_comm n m).trans h) := by
  have h₁ := commShiftIso_tensorRight_rightUnitor (𝟙_ C) m
  have h₂ : (𝟙_ C ◁ g)⟦m⟧' ≫ (λ_ _).hom⟦m⟧' = (λ_ (𝟙_ C)).hom⟦m⟧' ≫ g⟦m⟧' := by
    simp only [← Functor.map_comp, leftUnitor_naturality]
  have key : (ρ_ ((𝟙_ C)⟦m⟧)).inv ≫ (𝟙_ C)⟦m⟧ ◁ g ≫ (unitShiftsμIso C h).hom =
      g⟦m⟧' ≫ (shiftFunctorAdd' C n m k ((add_comm n m).trans h)).inv.app (𝟙_ C) := by
    rw [unitShiftsμIso_hom, shift_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    dsimp
    rw [reassoc_of% h₂, unitors_equal, reassoc_of% h₁, Iso.inv_hom_id_assoc]
  rw [ShiftedHom.comp, ← key, ← unitShifts_discreteμ]
  -- The objects of the family `unitShifts C A` are the shifts of the unit by definition.
  exact GradedCentralRing.homMul_eq_comp_whiskerLeft (unitShifts C A) h f g

end Family

section Sign

variable (C : Type*) [Category* C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [(curriedTensor C).CommShift₂Int]
  [IsCompatibleWithShift C ℤ]

/-- For the family of the shifts of the unit, the sign of the degrees `m` and `n` is
`(-1) ^ (m * n)`. -/
theorem braidingSign_unitShifts (m n : ℤ) :
    GradedCentralRing.braidingSign (unitShifts C ℤ) m n = (-1) ^ (m * n) := by
  rw [GradedCentralRing.braidingSign_int]
  congr 1
  ext
  rw [GradedCentralRing.coe_braidingSign_self]
  exact SymmetricCategory.selfBraidingScalar_shift_one_tensorUnit

variable {C} in
/-- **The graded endomorphism ring of the unit is graded commutative**: two shifted endomorphisms of
degrees `m` and `n` commute up to the sign `(-1) ^ (m * n)`. -/
theorem of_mul_of_unitShifts {m n : ℤ} (f : ShiftedHom (𝟙_ C) (𝟙_ C) m)
    (g : ShiftedHom (𝟙_ C) (𝟙_ C) n) :
    GradedCentralRing.of (unitShifts C ℤ) m f * GradedCentralRing.of (unitShifts C ℤ) n g =
      (m * n).negOnePow • (GradedCentralRing.of (unitShifts C ℤ) n g *
        GradedCentralRing.of (unitShifts C ℤ) m f) := by
  have h₁ : (-1 : (End (𝟙_ C))ˣ) ^ (m * n) =
      Units.map (Int.castRingHom (End (𝟙_ C))).toMonoidHom (m * n).negOnePow := by
    rw [Int.negOnePow_def, map_zpow]
    congr 1
    ext1
    simp
  refine (GradedCentralRing.of_mul_of_eq_sign_mul (unitShifts C ℤ) f g).trans ?_
  rw [braidingSign_unitShifts, h₁]
  obtain h | h := Int.units_eq_one_or (m * n).negOnePow <;> simp [h]

/-- The graded endomorphism ring of the unit is `ε`-commutative, for the sign function
`ε m n = (-1) ^ (m * n)`. -/
theorem isEpsilonCommutative_unitShifts :
    IsEpsilonCommutative (GradedCentralRing.grading (unitShifts C ℤ)) fun m n ↦
      (-1 : (GradedCentralRing.grading (unitShifts C ℤ) 0)ˣ) ^ (m * n) :=
  isEpsilonCommutative_neg_one_zpow _ fun hr hs ↦ by
    obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hr
    obtain ⟨g, rfl⟩ := DirectSum.mem_summand.1 hs
    exact of_mul_of_unitShifts f g

end Sign

end TauCeti
