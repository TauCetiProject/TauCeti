/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift
public import TauCeti.CategoryTheory.Monoidal.GradedCentralRing.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Nilpotent
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.CategoryTheory.Monoidal.Shift

/-!
# Annihilators of objects in the graded central ring

Let `φ : Discrete M ⥤ C` be a lax monoidal functor to a preadditive monoidal category. A homogeneous
element `f : 𝟙_ C ⟶ φ m` of the graded central ring of `φ` acts on an object `X` as the morphism
`X ◁ f : X ⊗ 𝟙_ C ⟶ X ⊗ φ m`. The annihilator of `X` is the homogeneous ideal of the elements whose
components act as zero. More generally, for a morphism ideal `I` of `C`, the annihilator of `X`
modulo `I` consists of the elements whose components act as morphisms in `I`. It is the annihilator
of the image of `X` in the quotient of `C` by `I`, if this is a monoidal category.

Let `I` be the ideal `P.factorIdeal` of the morphisms that factor through a nonempty class `P` of
objects closed under binary products and retracts, for example through a thick tensor ideal of a
tensor triangulated category. If the unit map `𝟙_ C ⟶ φ 0` is an isomorphism, for example because
`φ` is monoidal, then the annihilator of `X` modulo `I` contains `1` exactly when `X` belongs to
`P`. So membership in `P` becomes a statement about ideals of the graded central ring.

The annihilator is a two-sided ideal. No braiding is needed for this.

## Main declarations

* `TauCeti.GradedCentralRing.annihilator φ I X`: the annihilator of `X` modulo `I`; it is the
  annihilator of `X` if `I = ⊥`;
* `TauCeti.GradedCentralRing.of_mem_annihilator_iff`: its homogeneous elements;
* `TauCeti.GradedCentralRing.annihilator_eq_top_iff`: if the unit map `𝟙_ C ⟶ φ 0` is an
  isomorphism, the annihilator is the whole ring exactly when the identity of `X` lies in `I`;
* `TauCeti.GradedCentralRing.one_mem_annihilator_factorIdeal_iff`: if the unit map `𝟙_ C ⟶ φ 0` is
  an isomorphism, membership in a nonempty class of objects closed under binary products and
  retracts is a condition on the annihilator;
* `TauCeti.GradedCentralRing.annihilator_le_annihilator_tensorObj_left` and
  `TauCeti.GradedCentralRing.annihilator_le_annihilator_tensorObj_right`: annihilators of tensor
  products;
* `TauCeti.GradedCentralRing.isNilpotentOn x`: the class of the objects that are annihilated by a
  power of `x`;
* `TauCeti.GradedCentralRing.isNilpotentOn_of_eq`: for a homogeneous element, these are the objects
  on which it is tensor-nilpotent as a morphism;
* `TauCeti.GradedCentralRing.annihilator_shift`: an object and its shifts have the same annihilator.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.GradedCentralRing

variable {M C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [AddMonoid M]
  [DecidableEq M] (φ : Discrete M ⥤ C) [φ.LaxMonoidal]

/-- The annihilator of an object `X` modulo a morphism ideal `I`: the homogeneous ideal of the
elements of the graded central ring all of whose components `f : 𝟙_ C ⟶ φ m` act on `X` as a
morphism `X ◁ f` in `I`. -/
def annihilator (I : MorphismIdeal C) (X : C) [(tensorLeft X).Additive] :
    HomogeneousIdeal (grading φ) :=
  DirectSum.homogeneousIdealOfComponents ℤ (fun _ ↦ (I.comap (tensorLeft X)).hom _ _)
    fun _ _ f g hg ↦ by
      rw [gMul_def, homMul_eq_comp_whiskerRight]
      exact (I.comap (tensorLeft X)).comp_mem_right _ hg

variable {φ} {I J : MorphismIdeal C} {X Y : C} [(tensorLeft X).Additive] [(tensorLeft Y).Additive]

/-- An element annihilates `X` modulo `I` exactly when its components do. -/
lemma mem_annihilator_iff {x : GradedCentralRing φ} :
    x ∈ annihilator φ I X ↔ ∀ m, X ◁ x m ∈ I.hom _ _ :=
  -- The functor `tensorLeft X` acts on morphisms by left whiskering, by definition.
  DirectSum.mem_homogeneousIdealOfComponents_iff.trans <|
    forall_congr' fun _ ↦ MorphismIdeal.mem_comap_hom _ _

/-- A homogeneous element `f` annihilates `X` modulo `I` exactly when `X ◁ f` lies in `I`. -/
@[simp]
lemma of_mem_annihilator_iff {m : M} {f : 𝟙_ C ⟶ φ.obj ⟨m⟩} :
    of φ m f ∈ annihilator φ I X ↔ X ◁ f ∈ I.hom _ _ :=
  -- The functor `tensorLeft X` acts on morphisms by left whiskering, by definition.
  DirectSum.of_mem_homogeneousIdealOfComponents_iff.trans (MorphismIdeal.mem_comap_hom _ _)

instance isTwoSided_annihilator : (annihilator φ I X).toIdeal.IsTwoSided :=
  DirectSum.isTwoSided_homogeneousIdealOfComponents fun _ _ f hf g ↦ by
    rw [gMul_def, homMul_eq_comp_whiskerLeft]
    exact (I.comap (tensorLeft X)).comp_mem_right _ hf

/-- Annihilators grow with the morphism ideal. -/
@[gcongr]
lemma annihilator_mono (h : I ≤ J) : annihilator φ I X ≤ annihilator φ J X := fun _ hx ↦
  mem_annihilator_iff.2 fun m ↦ MorphismIdeal.le_def.1 h _ (mem_annihilator_iff.1 hx m)

/-- If the unit map `𝟙_ C ⟶ φ 0` is an isomorphism, the unit of the graded central ring annihilates
`X` modulo `I` exactly when the identity of `X` lies in `I`. -/
@[simp]
lemma one_mem_annihilator_iff [IsIso φ.discreteε] :
    1 ∈ annihilator φ I X ↔ 𝟙 X ∈ I.hom X X := by
  rw [one_def, of_mem_annihilator_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using I.comp_mem_left (ρ_ X).inv (I.comp_mem_right (X ◁ inv φ.discreteε ≫ (ρ_ X).hom) h)
  · simpa using I.comp_mem_left (ρ_ X).hom (I.comp_mem_right ((ρ_ X).inv ≫ X ◁ φ.discreteε) h)

/-- If the unit map `𝟙_ C ⟶ φ 0` is an isomorphism, the annihilator of `X` modulo `I` is the whole
ring exactly when the identity of `X` lies in `I`. -/
@[simp]
lemma annihilator_eq_top_iff [IsIso φ.discreteε] :
    annihilator φ I X = ⊤ ↔ 𝟙 X ∈ I.hom X X := by
  rw [← HomogeneousIdeal.toIdeal_eq_top, Ideal.eq_top_iff_one, HomogeneousIdeal.mem_iff,
    one_mem_annihilator_iff]

/-- Let `P` be a nonempty class of objects closed under binary products and retracts, and let the
unit map `𝟙_ C ⟶ φ 0` be an isomorphism. The unit of the graded central ring annihilates `X` modulo
the morphisms that factor through `P` exactly when `X` belongs to `P`. -/
lemma one_mem_annihilator_factorIdeal_iff [IsIso φ.discreteε] [Limits.HasBinaryBiproducts C]
    {P : ObjectProperty C} [P.Nonempty] [P.IsClosedUnderBinaryProducts]
    [P.IsStableUnderRetracts] : 1 ∈ annihilator φ P.factorIdeal X ↔ P X := by
  rw [one_mem_annihilator_iff, ObjectProperty.mem_factorIdeal_iff,
    ObjectProperty.factorsThrough_id_iff]

/-- The annihilator of an object is contained in the annihilators of its retracts. -/
lemma annihilator_le_of_retract (r : Retract X Y) :
    annihilator φ I Y ≤ annihilator φ I X := fun x hx ↦ mem_annihilator_iff.2 fun m ↦ by
  have h : X ◁ x m = r.i ▷ _ ≫ Y ◁ x m ≫ r.r ▷ _ := by
    rw [whisker_exchange, ← comp_whiskerRight_assoc, r.retract, id_whiskerRight, Category.id_comp]
  exact h ▸ I.comp_mem_left _ (I.comp_mem_right _ (mem_annihilator_iff.1 hx m))

/-- Isomorphic objects have the same annihilator. -/
lemma annihilator_congr (e : X ≅ Y) : annihilator φ I X = annihilator φ I Y :=
  le_antisymm (annihilator_le_of_retract e.symm.retract) (annihilator_le_of_retract e.retract)

/-- If tensoring with `X` on the left preserves the morphism ideal `I`, then the annihilator of `Y`
modulo `I` is contained in the annihilator of `X ⊗ Y`. -/
lemma annihilator_le_annihilator_tensorObj_left [(tensorLeft (X ⊗ Y)).Additive]
    (hI : I ≤ I.comap (tensorLeft X)) : annihilator φ I Y ≤ annihilator φ I (X ⊗ Y) := fun x hx ↦
  mem_annihilator_iff.2 fun m ↦ by
    rw [tensor_whiskerLeft]
    have h := MorphismIdeal.le_def.1 hI _ (mem_annihilator_iff.1 hx m)
    rw [MorphismIdeal.mem_comap_hom, curriedTensor_obj_map] at h
    exact I.comp_mem_left _ (I.comp_mem_right _ h)

/-- In a braided category, if tensoring with `Y` on the left preserves the morphism ideal `I`, then
the annihilator of `X` modulo `I` is contained in the annihilator of `X ⊗ Y`. -/
lemma annihilator_le_annihilator_tensorObj_right [BraidedCategory C]
    [(tensorLeft (X ⊗ Y)).Additive] (hI : I ≤ I.comap (tensorLeft Y)) :
    annihilator φ I X ≤ annihilator φ I (X ⊗ Y) :=
  have : (tensorLeft (Y ⊗ X)).Additive := Functor.additive_of_iso (tensorLeftTensor Y X).symm
  (annihilator_le_annihilator_tensorObj_left hI).trans_eq (annihilator_congr (β_ Y X))

/-- The class of the objects on which an element `x` of the graded central ring acts nilpotently,
that is, the objects that are annihilated by a power of `x`. -/
def isNilpotentOn [∀ X : C, (tensorLeft X).Additive] (x : GradedCentralRing φ) :
    ObjectProperty C :=
  fun X ↦ ∃ n : ℕ, x ^ n ∈ annihilator φ ⊥ X

/-- An element acts nilpotently on `X` exactly when one of its powers annihilates `X`. -/
lemma isNilpotentOn_iff [∀ X : C, (tensorLeft X).Additive] {x : GradedCentralRing φ} {X : C} :
    isNilpotentOn x X ↔ ∃ n : ℕ, x ^ n ∈ annihilator φ ⊥ X := Iff.rfl

/-- A positive power of `x` acts nilpotently on `X` exactly when `x` does. -/
@[simp]
lemma isNilpotentOn_pow_iff [∀ X : C, (tensorLeft X).Additive] {x : GradedCentralRing φ} {X : C}
    {n : ℕ} (hn : n ≠ 0) : isNilpotentOn (x ^ n) X ↔ isNilpotentOn x X := by
  simp only [isNilpotentOn_iff, ← pow_mul]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨n * k, hk⟩, fun ⟨k, hk⟩ ↦
    ⟨k, Ideal.pow_mem_of_pow_mem _ hk (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hn))⟩⟩

section TensorPow

variable {φ : Discrete M ⥤ C} [φ.Monoidal] {m : M} {f : 𝟙_ C ⟶ φ.obj ⟨m⟩}

/-- Up to isomorphisms of the source and the target, the powers of a homogeneous element are its
tensor powers. -/
private lemma exists_of_pow_eq (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (n : ℕ) :
    ∃ (k : M) (e : tensorPow (φ.obj ⟨m⟩) n ≅ φ.obj ⟨k⟩),
      of φ m f ^ n = of φ k ((tensorPowUnitIso n).inv ≫ tensorPowMap f n ≫ e.hom) := by
  induction n with
  | zero => exact ⟨0, asIso φ.discreteε, by simp [one_def]⟩
  | succ n ih =>
    obtain ⟨k, e, h⟩ := ih
    refine ⟨m + k, whiskerLeftIso _ e ≪≫ asIso (φ.discreteμ rfl), ?_⟩
    have key : (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ ((tensorPowUnitIso n).inv ≫ tensorPowMap f n ≫ e.hom)) =
        (tensorPowUnitIso (n + 1)).inv ≫ tensorPowMap f (n + 1) ≫ _ ◁ e.hom := by
      rw [tensorPowUnitIso_succ_inv, Category.assoc, leftUnitor_inv_naturality_assoc,
        tensorPowMap_succ, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [pow_succ', h, of_mul_of' φ rfl, homMul_def, reassoc_of% key, Iso.trans_hom,
      whiskerLeftIso_hom, asIso_hom]

/-- If `φ` is monoidal, the `n`-th power of a homogeneous element `f` annihilates `X` modulo `I`
exactly when the action on `X` of the `n`-th tensor power of `f` lies in `I`. -/
lemma of_pow_mem_annihilator_iff {n : ℕ} :
    of φ m f ^ n ∈ annihilator φ I X ↔ X ◁ tensorPowMap f n ∈ I.hom _ _ := by
  obtain ⟨k, e, h⟩ := exists_of_pow_eq f n
  rw [h, of_mem_annihilator_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [← whiskerLeft_comp_assoc, ← whiskerLeft_comp] using
      I.comp_mem_left (X ◁ (tensorPowUnitIso n).hom) (I.comp_mem_right (X ◁ e.inv) h)
  · simpa using I.comp_mem_left (X ◁ (tensorPowUnitIso n).inv) (I.comp_mem_right (X ◁ e.hom) h)

/-- If `φ` is monoidal, a homogeneous element acts nilpotently on the same objects on which it is
tensor-nilpotent as a morphism. -/
lemma isNilpotentOn_of_eq [∀ X : C, (tensorLeft X).Additive] :
    isNilpotentOn (of φ m f) = f.isTensorNilpotentOn := by
  ext X
  simp only [isNilpotentOn_iff, Quiver.Hom.isTensorNilpotentOn_iff, of_pow_mem_annihilator_iff,
    MorphismIdeal.mem_bot]

end TensorPow

section Shift

variable {A : Type*} [AddGroup A] [HasShift C A] [∀ a : A, (shiftFunctor C a).Additive]
  [∀ X : C, (tensorLeft X).Additive] [∀ Y : C, (tensorRight Y).CommShift A]
  [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

private lemma annihilator_le_annihilator_shift (X : C) {a : A}
    (hI : I ≤ I.comap (shiftFunctor C a)) : annihilator φ I X ≤ annihilator φ I (X⟦a⟧) :=
  fun x hx ↦ mem_annihilator_iff.2 fun m ↦ by
    rw [shift_whiskerLeft]
    exact I.comp_mem_left _ (I.comp_mem_right _ ((MorphismIdeal.mem_comap_hom _ _).1
      (MorphismIdeal.le_def.1 hI _ (mem_annihilator_iff.1 hx m))))

/-- If the tensor product commutes with the shifts in the first variable and the morphism ideal `I`
is stable under the shifts, then an object and its shifts have the same annihilator modulo `I`. -/
@[simp]
lemma annihilator_shift (hI : ∀ a : A, I ≤ I.comap (shiftFunctor C a)) (X : C) (a : A) :
    annihilator φ I (X⟦a⟧) = annihilator φ I X :=
  le_antisymm ((annihilator_le_annihilator_shift _ (hI (-a))).trans_eq
    (annihilator_congr (shiftShiftNeg X a))) (annihilator_le_annihilator_shift X (hI a))

end Shift

end TauCeti.GradedCentralRing
