/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import TauCeti.CategoryTheory.Monoidal.Braided.Shift
public import TauCeti.CategoryTheory.Monoidal.GradedCentralRing.Commutativity
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The graded endomorphism ring of the unit

Let `C` be a monoidal category with shifts by `A` and isomorphisms `X⟦a⟧ ⊗ Y ≅ (X ⊗ Y)⟦a⟧` which
are natural in both variables and compatible with the associator
(`CategoryTheory.MonoidalCategory.IsCompatibleWithShift`). The shifts `(𝟙_ C)⟦a⟧` of the unit form a
monoidal family of objects indexed by `A`, with structure maps
`(𝟙_ C)⟦m⟧ ⊗ (𝟙_ C)⟦n⟧ ≅ (𝟙_ C)⟦m + n⟧`. The graded central ring of this family
(`TauCeti.GradedCentralRing`) has the shifted morphisms `𝟙_ C ⟶ (𝟙_ C)⟦n⟧` in degree `n`.
It is the graded endomorphism ring `End*(𝟙_ C)`: its product, which is defined by the tensor
product, is the composition of shifted morphisms (`TauCeti.GradedCentralRing.homMul_unitShifts`).

For a symmetric monoidal category with shifts by `ℤ` which are compatible with the associator and
the symmetry (`CategoryTheory.BraidedCategory.IsCompatibleWithShift`) and satisfy the signed
interchange law, for example a tensor triangulated category, the self-braiding of `(𝟙_ C)⟦1⟧` is
`-1`. So this ring is graded commutative: `f * g = (-1) ^ (m * n) • g * f` for `f` of degree `m` and
`g` of degree `n`.

## Main declarations

* `TauCeti.unitShifts C A`: the family of the shifts of the unit;
* `TauCeti.unitShiftsMonoidal`: this family is monoidal;
* `TauCeti.GradedCentralRing.homMul_unitShifts`: the product is the composition of shifted
  morphisms;
* `TauCeti.GradedCentralRing.braidingSign_unitShifts`: the signs of the braiding on the shifts of
  the unit are `(-1) ^ (m * n)`;
* `TauCeti.GradedCentralRing.of_mul_of_unitShifts_eq_negOnePow_smul` and
  `TauCeti.GradedCentralRing.isEpsilonCommutative_grading_unitShifts`: the graded endomorphism ring
  of the unit is graded commutative.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Section 3.
* M. Hovey, J. H. Palmieri, N. P. Strickland, *Axiomatic stable homotopy theory*, Mem. Amer. Math.
  Soc. 610 (1997), Appendix A.
-/

public section

open CategoryTheory MonoidalCategory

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
  shiftTensorUnitTensorIso m ((𝟙_ C)⟦n⟧) ≪≫
    ((shiftFunctorAdd' C n m k ((add_comm n m).trans h)).app (𝟙_ C)).symm

variable {A} in
@[simp]
lemma unitShiftsμIso_hom {m n k : A} (h : m + n = k) :
    (unitShiftsμIso C h).hom = (shiftTensorUnitTensorIso m ((𝟙_ C)⟦n⟧)).hom ≫
      (shiftFunctorAdd' C n m k ((add_comm n m).trans h)).inv.app (𝟙_ C) := (rfl)

variable {A} in
@[simp]
lemma unitShiftsμIso_inv {m n k : A} (h : m + n = k) :
    (unitShiftsμIso C h).inv =
      (shiftFunctorAdd' C n m k ((add_comm n m).trans h)).hom.app (𝟙_ C) ≫
        (shiftTensorUnitTensorIso m ((𝟙_ C)⟦n⟧)).inv := (rfl)

variable {C A}

private lemma unitShiftsμIso_hom_comp_map {m n k l : A} (h : m + n = k)
    (f : (⟨k⟩ : Discrete A) ⟶ ⟨l⟩) :
    (unitShiftsμIso C h).hom ≫ (unitShifts C A).map f =
      (unitShiftsμIso C (h.trans (Discrete.eq_of_hom f))).hom := by
  obtain rfl : k = l := Discrete.eq_of_hom f
  rw [Discrete.functor_map_id]
  -- `(unitShifts C A).obj ⟨k⟩` is `(𝟙_ C)⟦k⟧` by definition, already in the statement.
  exact Category.comp_id _

private lemma unitShiftsμIso_zero_left (n : A) :
    (shiftFunctorZero C A).inv.app (𝟙_ C) ▷ (𝟙_ C)⟦n⟧ ≫ (unitShiftsμIso C (zero_add n)).hom =
      (λ_ _).hom := by
  have h := (shiftFunctorZero C A).hom.naturality (λ_ ((𝟙_ C)⟦n⟧)).hom
  dsimp at h
  rw [unitShiftsμIso_hom, shiftTensorUnitTensorIso_hom, Functor.commShiftIso_zero,
    Functor.CommShift.isoZero_hom_app, shiftFunctorAdd'_add_zero_inv_app]
  simp only [Functor.flip_obj_map, curriedTensor_map_app, Category.assoc,
    ← comp_whiskerRight_assoc]
  rw [Iso.inv_hom_id_app, h]
  simp

variable [MonoidalCategory.IsCompatibleWithShift C A]
  [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

/-- Tensoring `(𝟙_ C)⟦m⟧` on the right with a shifted morphism `g` from the unit is the shift of
`g`, read through the right unitor and the structure map of the family. -/
private lemma rightUnitor_inv_comp_whiskerLeft_comp_unitShiftsμIso_hom {m n k : A} (h : m + n = k)
    (g : 𝟙_ C ⟶ (𝟙_ C)⟦n⟧) :
    (ρ_ ((𝟙_ C)⟦m⟧)).inv ≫ (𝟙_ C)⟦m⟧ ◁ g ≫ (unitShiftsμIso C h).hom =
      g⟦m⟧' ≫ (shiftFunctorAdd' C n m k ((add_comm n m).trans h)).inv.app (𝟙_ C) := by
  rw [unitShiftsμIso_hom, shiftTensorUnitTensorIso_hom_naturality_assoc, Iso.inv_comp_eq,
    shiftTensorUnitTensorIso_hom, unitors_equal, commShiftIso_tensorRight_rightUnitor]

private lemma unitShiftsμIso_zero_right (m : A) :
    (𝟙_ C)⟦m⟧ ◁ (shiftFunctorZero C A).inv.app (𝟙_ C) ≫ (unitShiftsμIso C (add_zero m)).hom =
      (ρ_ _).hom := by
  rw [← cancel_epi (ρ_ _).inv, rightUnitor_inv_comp_whiskerLeft_comp_unitShiftsμIso_hom,
    shiftFunctorAdd'_zero_add_inv_app, ← Functor.map_comp, Iso.inv_hom_id_app, Iso.inv_hom_id]
  simp

private lemma unitShiftsμIso_assoc {m n p mn np k : A} (hmn : m + n = mn) (hnp : n + p = np)
    (h : mn + p = k) (h' : m + np = k) :
    (unitShiftsμIso C hmn).hom ▷ (𝟙_ C)⟦p⟧ ≫ (unitShiftsμIso C h).hom =
      (α_ _ _ _).hom ≫ (𝟙_ C)⟦m⟧ ◁ (unitShiftsμIso C hnp).hom ≫ (unitShiftsμIso C h').hom := by
  have h₁ : (shiftTensorUnitTensorIso m ((𝟙_ C)⟦n⟧)).hom ▷ (𝟙_ C)⟦p⟧ ≫
      ((tensorRight ((𝟙_ C)⟦p⟧)).commShiftIso m).hom.app ((𝟙_ C)⟦n⟧) =
        (α_ _ _ _).hom ≫ (shiftTensorUnitTensorIso m ((𝟙_ C)⟦n⟧ ⊗ (𝟙_ C)⟦p⟧)).hom := by
    rw [shiftTensorUnitTensorIso_hom, shiftTensorUnitTensorIso_hom, comp_whiskerRight,
      Category.assoc,
      ← commShiftIso_tensorRight_hom_app_comp_shift_whiskerRight (λ_ ((𝟙_ C)⟦n⟧)).hom,
      leftUnitor_whiskerRight, Functor.map_comp,
      commShiftIso_tensorRight_associator_assoc]
  have h₂ : (shiftFunctorAdd' C n m mn ((add_comm n m).trans hmn)).inv.app (𝟙_ C) ▷ (𝟙_ C)⟦p⟧ ≫
      (shiftTensorUnitTensorIso mn ((𝟙_ C)⟦p⟧)).hom =
        ((tensorRight ((𝟙_ C)⟦p⟧)).commShiftIso m).hom.app ((𝟙_ C)⟦n⟧) ≫
          (shiftTensorUnitTensorIso n ((𝟙_ C)⟦p⟧)).hom⟦m⟧' ≫
            (shiftFunctorAdd' C n m mn ((add_comm n m).trans hmn)).inv.app ((𝟙_ C)⟦p⟧) := by
    have h : (λ_ ((𝟙_ C)⟦p⟧)).hom⟦n⟧'⟦m⟧' ≫
        (shiftFunctorAdd' C n m mn ((add_comm n m).trans hmn)).inv.app ((𝟙_ C)⟦p⟧) =
          (shiftFunctorAdd' C n m mn ((add_comm n m).trans hmn)).inv.app (𝟙_ C ⊗ (𝟙_ C)⟦p⟧) ≫
            (λ_ ((𝟙_ C)⟦p⟧)).hom⟦mn⟧' :=
      (shiftFunctorAdd' C n m mn ((add_comm n m).trans hmn)).inv.naturality _
    rw [shiftTensorUnitTensorIso_hom, shiftTensorUnitTensorIso_hom,
      (tensorRight ((𝟙_ C)⟦p⟧)).commShiftIso_add' ((add_comm n m).trans hmn),
      Functor.CommShift.isoAdd'_hom_app, Functor.map_comp]
    simp only [Functor.flip_obj_map, curriedTensor_map_app, Category.assoc]
    rw [← comp_whiskerRight_assoc, Iso.inv_hom_id_app, h]
    simp
  have h₃ := shiftFunctorAdd'_assoc_inv_app p n m np mn k ((add_comm p n).trans hnp)
    ((add_comm n m).trans hmn) (by rw [add_comm p n, hnp, add_comm, h']) (𝟙_ C)
  -- Move the shift by `m` out of the triple tensor product on both sides.
  rw [unitShiftsμIso_hom, unitShiftsμIso_hom, unitShiftsμIso_hom, unitShiftsμIso_hom,
    comp_whiskerRight, Category.assoc, reassoc_of% h₂, reassoc_of% h₁, ← h₃, whiskerLeft_comp,
    Category.assoc, shiftTensorUnitTensorIso_hom_naturality_assoc,
    shiftTensorUnitTensorIso_hom_naturality_assoc]

variable (C A) in
/-- The family of the shifts of the unit is monoidal, by the isomorphisms
`TauCeti.unitShiftsμIso`. -/
instance unitShiftsMonoidal : (unitShifts C A).Monoidal :=
  -- In the coherence laws, `(unitShifts C A).obj ⟨a⟩` is `(𝟙_ C)⟦a⟧` and the tensor product of
  -- `Discrete A` is addition, both by definition.
  Functor.CoreMonoidal.toMonoidal
    { εIso := (shiftFunctorZero C A).symm.app (𝟙_ C)
      μIso a b := unitShiftsμIso C (m := a.as) (n := b.as) rfl
      μIso_hom_natural_left := by
        rintro ⟨a⟩ ⟨b⟩ f ⟨c⟩
        obtain rfl := Discrete.eq_of_hom f
        simp [Discrete.functor_map_id, -unitShiftsμIso_hom]
      μIso_hom_natural_right := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f
        obtain rfl := Discrete.eq_of_hom f
        simp [Discrete.functor_map_id, -unitShiftsμIso_hom]
      associativity := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact (congrArg ((unitShiftsμIso C rfl).hom ▷ (𝟙_ C)⟦c⟧ ≫ ·)
          (unitShiftsμIso_hom_comp_map rfl (α_ (⟨a⟩ : Discrete A) ⟨b⟩ ⟨c⟩).hom)).trans
            (unitShiftsμIso_assoc rfl rfl _ rfl)
      left_unitality := by
        rintro ⟨a⟩
        exact ((congrArg ((shiftFunctorZero C A).inv.app (𝟙_ C) ▷ (𝟙_ C)⟦a⟧ ≫ ·)
          (unitShiftsμIso_hom_comp_map rfl (λ_ (⟨a⟩ : Discrete A)).hom)).trans
            (unitShiftsμIso_zero_left a)).symm
      right_unitality := by
        rintro ⟨a⟩
        exact ((congrArg ((𝟙_ C)⟦a⟧ ◁ (shiftFunctorZero C A).inv.app (𝟙_ C) ≫ ·)
          (unitShiftsμIso_hom_comp_map rfl (ρ_ (⟨a⟩ : Discrete A)).hom)).trans
            (unitShiftsμIso_zero_right a)).symm }

/-- The unit map of the family of the shifts of the unit. -/
@[simp]
lemma unitShifts_discreteε :
    (unitShifts C A).discreteε = (shiftFunctorZero C A).inv.app (𝟙_ C) := by
  rw [Functor.discreteε_def, unitShiftsMonoidal, Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_ε, Iso.app_hom, Iso.symm_hom]

/-- The structure maps of the family of the shifts of the unit. -/
@[simp]
lemma unitShifts_discreteμ {m n k : A} (h : m + n = k) :
    (unitShifts C A).discreteμ h = (unitShiftsμIso C h).hom := by
  rw [Functor.discreteμ_def, unitShiftsMonoidal, Functor.CoreMonoidal.toMonoidal_toLaxMonoidal,
    Functor.CoreMonoidal.toLaxMonoidal_μ]
  -- The tensor product `⟨m⟩ ⊗ ⟨n⟩` of `Discrete A` is `⟨m + n⟩` by definition.
  exact unitShiftsμIso_hom_comp_map rfl (Discrete.eqToHom h)

/-- The product of homogeneous elements of the graded central ring of the shifts of the unit is the
composition of shifted morphisms. -/
@[simp]
theorem GradedCentralRing.homMul_unitShifts {m n k : A} (h : m + n = k)
    (f : ShiftedHom (𝟙_ C) (𝟙_ C) m) (g : ShiftedHom (𝟙_ C) (𝟙_ C) n) :
    homMul (unitShifts C A) h f g = f.comp g ((add_comm n m).trans h) := by
  rw [ShiftedHom.comp, ← rightUnitor_inv_comp_whiskerLeft_comp_unitShiftsμIso_hom h g,
    ← unitShifts_discreteμ]
  -- The objects of the family `unitShifts C A` are the shifts of the unit by definition.
  exact homMul_eq_comp_whiskerLeft (unitShifts C A) h f g

end Family

section Sign

variable (C : Type*) [Category* C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [(curriedTensor C).CommShift₂Int]
  [BraidedCategory.IsCompatibleWithShift C ℤ]

/-- For the family of the shifts of the unit, the sign of the degrees `m` and `n` is
`(-1) ^ (m * n)`. -/
@[simp]
theorem GradedCentralRing.braidingSign_unitShifts (m n : ℤ) :
    braidingSign (unitShifts C ℤ) m n = (-1) ^ (m * n) := by
  rw [braidingSign_int]
  congr 1
  ext
  rw [coe_braidingSign_self]
  simp

variable {C} in
/-- **The graded endomorphism ring of the unit is graded commutative**: two shifted endomorphisms of
degrees `m` and `n` commute up to the sign `(-1) ^ (m * n)`. -/
theorem GradedCentralRing.of_mul_of_unitShifts_eq_negOnePow_smul {m n : ℤ}
    (f : ShiftedHom (𝟙_ C) (𝟙_ C) m) (g : ShiftedHom (𝟙_ C) (𝟙_ C) n) :
    of (unitShifts C ℤ) m f * of (unitShifts C ℤ) n g =
      (m * n).negOnePow • (of (unitShifts C ℤ) n g * of (unitShifts C ℤ) m f) := by
  refine (of_mul_of_eq_sign_mul (unitShifts C ℤ) f g).trans ?_
  rw [braidingSign_unitShifts, val_neg_one_zpow_eq_negOnePowCast, negOnePowCast_eq_intCast,
    map_intCast, Units.smul_def, zsmul_eq_mul]

/-- The graded endomorphism ring of the unit is `ε`-commutative, for the sign function
`ε m n = (-1) ^ (m * n)`. -/
theorem GradedCentralRing.isEpsilonCommutative_grading_unitShifts :
    IsEpsilonCommutative (grading (unitShifts C ℤ)) fun m n ↦
      (-1 : (grading (unitShifts C ℤ) 0)ˣ) ^ (m * n) :=
  isEpsilonCommutative_neg_one_zpow _ fun hr hs ↦ by
    obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hr
    obtain ⟨g, rfl⟩ := DirectSum.mem_summand.1 hs
    exact of_mul_of_unitShifts_eq_negOnePow_smul f g

end Sign

end TauCeti
