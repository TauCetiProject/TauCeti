/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.Monoidal.Basic
public import TauCeti.CategoryTheory.Simple.Classes
import TauCeti.CategoryTheory.Simple.Basic
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Simple constituents of a semisimple tensor unit

Let `C` be a preadditive monoidal category with kernels whose tensor unit is semisimple, but not
necessarily simple. A *unit constituent* is an isomorphism class of simple objects `E` with a
nonzero morphism `E ⟶ 𝟙_ C`. Distinct unit constituents have zero tensor product. If `E` acts as a
unit on the left of a simple object `X`, it does so on every simple constituent of `X ⊗ Y`, and
similarly on the right.

Suppose moreover that the tensor product is additive in each variable (`MonoidalPreadditive C`).
Then every simple object `X` has exactly one unit constituent `E` with `E ⊗ X ≅ X` and exactly one
unit constituent `F` with `X ⊗ F ≅ X`, and if `X ⊗ Y` has a simple constituent, for simple `X` and
`Y`, then the right unit constituent of `X` is the left one of `Y`. If the unit is simple, it is the
only unit constituent, and it acts as a unit on every simple object without this assumption.

Neither rigidity nor semisimplicity of any object other than the unit is used. The condition that
`E` acts as a unit on `X` is stated as the existence of a nonzero morphism `X ⟶ E ⊗ X`, in the form
in which tensor constituents enter `TauCeti.universalGradingGroup`.

## Main declarations

* `TauCeti.UnitConstituent`: the unit constituents, and `TauCeti.UnitConstituent.equivOfIso`: they
  are the summands of a decomposition of the unit into simple objects, each occurring once;
* `TauCeti.UnitConstituent.isZero_tensorObj_of_ne`: distinct unit constituents have zero tensor
  product;
* `TauCeti.SimpleClasses.IsLeftUnit` and `TauCeti.SimpleClasses.IsRightUnit`: a unit constituent
  is the left (right) unit of a simple class;
* `TauCeti.SimpleClasses.existsUnique_isLeftUnit` and
  `TauCeti.SimpleClasses.existsUnique_isRightUnit`: each simple class has a unique left unit and a
  unique right unit;
* `TauCeti.SimpleClasses.leftUnit` and `TauCeti.SimpleClasses.rightUnit`: these units;
* `TauCeti.SimpleClasses.IsRightUnit.eq_of_ne_zero`, `TauCeti.SimpleClasses.IsLeftUnit.of_ne_zero`
  and `TauCeti.SimpleClasses.IsRightUnit.of_ne_zero`: the units of the constituents of a tensor
  product.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.3:
  Corollary 4.3.2, Exercise 4.3.3, Remark 4.3.4 and Theorem 4.3.8
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace TauCeti

section Defs

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- A **unit constituent**: an isomorphism class of simple objects with a nonzero morphism to the
tensor unit. If `C` is preadditive with kernels and the unit is semisimple, these are the classes
of its simple summands, by `TauCeti.UnitConstituent.equivOfIso`. -/
@[ext]
structure UnitConstituent where
  /-- The underlying class of simple objects. -/
  toSimpleClass : SimpleClasses C
  /-- The representative of the class has a nonzero morphism to the tensor unit. -/
  exists_hom_ne_zero : ∃ j : toSimpleClass.repr ⟶ 𝟙_ C, j ≠ 0

variable {C}

/-- The chosen representative of a unit constituent. -/
abbrev UnitConstituent.repr (E : UnitConstituent C) : C := E.toSimpleClass.repr

/-- The unit constituent of a simple object with a nonzero morphism to the tensor unit. -/
def UnitConstituent.ofHom {X : C} [Simple X] (j : X ⟶ 𝟙_ C) (hj : j ≠ 0) : UnitConstituent C where
  toSimpleClass := SimpleClasses.classOf X
  exists_hom_ne_zero := ⟨(SimpleClasses.classOfReprIso X).hom ≫ j,
    fun h ↦ hj (by simpa using (SimpleClasses.classOfReprIso X).inv ≫= h)⟩

/-- The simple class of the unit constituent defined by `j : X ⟶ 𝟙_ C` is the class of `X`. -/
@[simp]
theorem UnitConstituent.ofHom_toSimpleClass {X : C} [Simple X] (j : X ⟶ 𝟙_ C) (hj : j ≠ 0) :
    (ofHom j hj).toSimpleClass = SimpleClasses.classOf X :=
  (rfl)

namespace SimpleClasses

/-- The unit constituent `E` is a **left unit** of the simple class `S`: the simple object `S` is a
constituent of `E ⊗ S`. If `C` is preadditive with kernels and the tensor unit is semisimple then
`E ⊗ S ≅ S`, by `TauCeti.SimpleClasses.IsLeftUnit.nonempty_iso`. -/
def IsLeftUnit (E : UnitConstituent C) (S : SimpleClasses C) : Prop :=
  ∃ a : S.repr ⟶ E.repr ⊗ S.repr, a ≠ 0

/-- The unit constituent `E` is a **right unit** of the simple class `S`: the simple object `S` is
a constituent of `S ⊗ E`. If `C` is preadditive with kernels and the tensor unit is semisimple then
`S ⊗ E ≅ S`, by `TauCeti.SimpleClasses.IsRightUnit.nonempty_iso`. -/
def IsRightUnit (S : SimpleClasses C) (E : UnitConstituent C) : Prop :=
  ∃ a : S.repr ⟶ S.repr ⊗ E.repr, a ≠ 0

/-- The defining property of `TauCeti.SimpleClasses.IsLeftUnit`. -/
theorem isLeftUnit_iff {E : UnitConstituent C} {S : SimpleClasses C} :
    IsLeftUnit E S ↔ ∃ a : S.repr ⟶ E.repr ⊗ S.repr, a ≠ 0 := Iff.rfl

/-- The defining property of `TauCeti.SimpleClasses.IsRightUnit`. -/
theorem isRightUnit_iff {S : SimpleClasses C} {E : UnitConstituent C} :
    IsRightUnit S E ↔ ∃ a : S.repr ⟶ S.repr ⊗ E.repr, a ≠ 0 := Iff.rfl

end SimpleClasses

section Biproduct

variable {ι : Type*} {S : ι → C} [∀ i, Simple (S i)] [HasBiproduct S]

/-- The summands of a decomposition `𝟙_ C ≅ ⨁ S` of the tensor unit into simple objects are pairwise
nonisomorphic, since the endomorphisms of the tensor unit commute. -/
theorem eq_of_tensorUnit_iso_biproduct_of_iso (e : 𝟙_ C ≅ ⨁ S) {i j : ι} (u : S i ≅ S j) :
    i = j := by
  by_contra hij
  -- The endomorphism `n` which moves the summand `i` to the summand `j` commutes with the
  -- projection `p` to the summand `i`, although `p ≫ n = n` and `n ≫ p = 0`.
  let p : 𝟙_ C ⟶ 𝟙_ C := e.hom ≫ biproduct.π S i ≫ biproduct.ι S i ≫ e.inv
  let n : 𝟙_ C ⟶ 𝟙_ C := e.hom ≫ biproduct.π S i ≫ u.hom ≫ biproduct.ι S j ≫ e.inv
  have hpn : p ≫ n = n := by simp [p, n]
  have hnp : n ≫ p = 0 := by simp [p, n, biproduct.ι_π_ne_assoc S (Ne.symm hij)]
  have hn : n = 0 := by rw [← hpn, scalar_comm, hnp]
  refine id_ne_zero (S i) ?_
  calc 𝟙 (S i) = (biproduct.ι S i ≫ e.inv) ≫ n ≫ e.hom ≫ biproduct.π S j ≫ u.inv := by simp [n]
    _ = 0 := by rw [hn, zero_comp, comp_zero]

end Biproduct

end Defs

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C] [MonoidalCategory C]

section Action

/-! ### The action of a simple summand of the unit -/

variable {E X : C} [Simple E]

/-- A nonzero morphism from a simple object `E` to a semisimple unit induces a split monomorphism
`E ⊗ X ⟶ X`. -/
private theorem isSplitMono_whiskerRight_leftUnitor (h1 : IsSemisimpleObject (𝟙_ C))
    {j : E ⟶ 𝟙_ C} (hj : j ≠ 0) (X : C) : IsSplitMono (j ▷ X ≫ (λ_ X).hom) := by
  have := isSplitMono_of_nonzero_from_simple h1 hj
  exact ⟨⟨(λ_ X).inv ≫ retraction j ▷ X, by simp [← comp_whiskerRight]⟩⟩

/-- A nonzero morphism from a simple object `E` to a semisimple unit induces a split monomorphism
`X ⊗ E ⟶ X`. -/
private theorem isSplitMono_whiskerLeft_rightUnitor (h1 : IsSemisimpleObject (𝟙_ C))
    {j : E ⟶ 𝟙_ C} (hj : j ≠ 0) (X : C) : IsSplitMono (X ◁ j ≫ (ρ_ X).hom) := by
  have := isSplitMono_of_nonzero_from_simple h1 hj
  exact ⟨⟨(ρ_ X).inv ≫ X ◁ retraction j, by simp [← MonoidalCategory.whiskerLeft_comp]⟩⟩

end Action

namespace SimpleClasses

variable {S T U : SimpleClasses C} {E F : UnitConstituent C}

/-- If the tensor unit is semisimple, a left unit of `S` acts on `S` by an isomorphism, through any
nonzero morphism to `𝟙_ C`. -/
private theorem IsLeftUnit.isIso_whiskerRight_leftUnitor (h1 : IsSemisimpleObject (𝟙_ C))
    (h : IsLeftUnit E S) {j : E.repr ⟶ 𝟙_ C} (hj : j ≠ 0) :
    IsIso (j ▷ S.repr ≫ (λ_ S.repr).hom) := by
  obtain ⟨a, ha⟩ := h
  have := isSplitMono_whiskerRight_leftUnitor h1 hj S.repr
  exact isIso_of_mono_of_ne_zero_to_source ha _

/-- If the tensor unit is semisimple, a right unit of `S` acts on `S` by an isomorphism, through any
nonzero morphism to `𝟙_ C`. -/
private theorem IsRightUnit.isIso_whiskerLeft_rightUnitor (h1 : IsSemisimpleObject (𝟙_ C))
    (h : IsRightUnit S E) {j : E.repr ⟶ 𝟙_ C} (hj : j ≠ 0) :
    IsIso (S.repr ◁ j ≫ (ρ_ S.repr).hom) := by
  obtain ⟨a, ha⟩ := h
  have := isSplitMono_whiskerLeft_rightUnitor h1 hj S.repr
  exact isIso_of_mono_of_ne_zero_to_source ha _

/-- If the tensor unit is semisimple, a left unit `E` of `S` satisfies `E ⊗ S ≅ S`. -/
theorem IsLeftUnit.nonempty_iso (h1 : IsSemisimpleObject (𝟙_ C)) (h : IsLeftUnit E S) :
    Nonempty (E.repr ⊗ S.repr ≅ S.repr) := by
  obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
  have := h.isIso_whiskerRight_leftUnitor h1 hj
  exact ⟨asIso (j ▷ S.repr ≫ (λ_ S.repr).hom)⟩

/-- If the tensor unit is semisimple, a right unit `E` of `S` satisfies `S ⊗ E ≅ S`. -/
theorem IsRightUnit.nonempty_iso (h1 : IsSemisimpleObject (𝟙_ C)) (h : IsRightUnit S E) :
    Nonempty (S.repr ⊗ E.repr ≅ S.repr) := by
  obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
  have := h.isIso_whiskerLeft_rightUnitor h1 hj
  exact ⟨asIso (S.repr ◁ j ≫ (ρ_ S.repr).hom)⟩

end SimpleClasses

/-- **Orthogonality of the simple summands of the unit**: if the tensor unit is semisimple, distinct
unit constituents have zero tensor product. -/
theorem UnitConstituent.isZero_tensorObj_of_ne (h1 : IsSemisimpleObject (𝟙_ C))
    {E F : UnitConstituent C} (hEF : E ≠ F) : IsZero (E.repr ⊗ F.repr) := by
  obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
  obtain ⟨k, hk⟩ := F.exists_hom_ne_zero
  have := isSplitMono_whiskerRight_leftUnitor h1 hj F.repr
  have := isSplitMono_whiskerLeft_rightUnitor h1 hk E.repr
  by_contra hne
  -- The tensor product embeds in both simple objects, so it is isomorphic to both.
  have hp : j ▷ F.repr ≫ (λ_ F.repr).hom ≠ 0 := fun h ↦ hne (IsZero.of_mono_eq_zero _ h)
  have hq : E.repr ◁ k ≫ (ρ_ E.repr).hom ≠ 0 := fun h ↦ hne (IsZero.of_mono_eq_zero _ h)
  have := isIso_of_mono_of_ne_zero hp
  have := isIso_of_mono_of_ne_zero hq
  exact hEF (UnitConstituent.ext ((SimpleClasses.eq_iff_nonempty_iso _ _).2
    ⟨(asIso (E.repr ◁ k ≫ (ρ_ E.repr).hom)).symm ≪≫ asIso (j ▷ F.repr ≫ (λ_ F.repr).hom)⟩))

section Decomposition

variable {ι : Type*} {S : ι → C} [∀ i, Simple (S i)] [HasBiproduct S]

/-- **The unit constituents are the simple summands of the tensor unit**: a decomposition
`𝟙_ C ≅ ⨁ S` into simple objects indexes the unit constituents, each exactly once. -/
def UnitConstituent.equivOfIso (e : 𝟙_ C ≅ ⨁ S) : ι ≃ UnitConstituent C :=
  Equiv.ofBijective (fun i ↦ .ofHom (biproduct.ι S i ≫ e.inv) fun h ↦ id_ne_zero (S i) (by
      simpa using h =≫ (e.hom ≫ biproduct.π S i))) <| by
    refine ⟨fun i j h ↦ ?_, fun E ↦ ?_⟩
    · obtain ⟨u⟩ := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).1
        (congrArg UnitConstituent.toSimpleClass h)
      exact eq_of_tensorUnit_iso_biproduct_of_iso e u
    · obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
      -- Some component of `j` in the decomposition is nonzero, hence an isomorphism.
      obtain ⟨i, hi⟩ : ∃ i, j ≫ e.hom ≫ biproduct.π S i ≠ 0 := by
        by_contra! h
        exact hj ((cancel_mono e.hom).1 (biproduct.hom_ext _ _ fun i ↦ by simp [h i]))
      have := isIso_of_hom_simple hi
      exact ⟨i, UnitConstituent.ext ((SimpleClasses.eq_iff_nonempty_iso _ _).2
        ⟨SimpleClasses.classOfReprIso _ ≪≫ (asIso (j ≫ e.hom ≫ biproduct.π S i)).symm⟩)⟩

/-- The unit constituent of a summand of the tensor unit is its isomorphism class. -/
@[simp]
theorem UnitConstituent.equivOfIso_apply_toSimpleClass (e : 𝟙_ C ≅ ⨁ S) (i : ι) :
    (UnitConstituent.equivOfIso e i).toSimpleClass = SimpleClasses.classOf (S i) := (rfl)

/-- A semisimple tensor unit has finitely many unit constituents. -/
theorem UnitConstituent.finite (h1 : IsSemisimpleObject (𝟙_ C)) : Finite (UnitConstituent C) := by
  obtain ⟨ι, _, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.1 h1
  exact .of_equiv ι (UnitConstituent.equivOfIso e)

end Decomposition

namespace SimpleClasses

variable {S T U : SimpleClasses C} {E F : UnitConstituent C}

/-- If the tensor unit is semisimple, a unit constituent is its own left unit. -/
theorem isLeftUnit_self (h1 : IsSemisimpleObject (𝟙_ C)) (E : UnitConstituent C) :
    IsLeftUnit E E.toSimpleClass := by
  obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
  have := isSplitMono_of_nonzero_from_simple h1 hj
  refine ⟨(λ_ E.repr).inv ≫ retraction j ▷ E.repr, fun h ↦ id_ne_zero E.repr ?_⟩
  have h' : retraction j ▷ E.repr = 0 := by rwa [← cancel_epi (λ_ E.repr).inv, comp_zero]
  -- Since `λ_ (𝟙_ C) = ρ_ (𝟙_ C)`, whiskering `j ≫ retraction j = 𝟙 E` factors through this zero.
  have hz : (λ_ E.repr).hom ≫ j ≫ retraction j = 0 := by
    rw [← leftUnitor_naturality_assoc, unitors_equal, ← rightUnitor_naturality,
      whisker_exchange_assoc, h', zero_comp]
  rwa [IsSplitMono.id, ← comp_zero, cancel_epi] at hz

/-- If the tensor unit is semisimple, a unit constituent is its own right unit. -/
theorem isRightUnit_self (h1 : IsSemisimpleObject (𝟙_ C)) (E : UnitConstituent C) :
    IsRightUnit E.toSimpleClass E :=
  -- For a unit constituent both conditions ask for a nonzero morphism `E ⟶ E ⊗ E`.
  isRightUnit_iff.2 (isLeftUnit_iff.1 (isLeftUnit_self h1 E))

/-- If the tensor unit is semisimple, a left unit of `S` is a left unit of every simple constituent
of `S ⊗ T`. -/
theorem IsLeftUnit.of_ne_zero (h1 : IsSemisimpleObject (𝟙_ C)) (hS : IsLeftUnit E S)
    {f : U.repr ⟶ S.repr ⊗ T.repr} (hf : f ≠ 0) : IsLeftUnit E U := by
  obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
  have := isSplitMono_of_nonzero_from_simple h1 hj
  have := hS.isIso_whiskerRight_leftUnitor h1 hj
  have : IsIso (j ▷ S.repr) := .of_isIso_comp_right _ (λ_ S.repr).hom
  -- The idempotent `retraction j ≫ j` of the unit acts on `S`, hence on `S ⊗ T`, by the identity.
  have hS' : retraction j ▷ S.repr ≫ j ▷ S.repr = 𝟙 _ := by
    rw [← cancel_epi (j ▷ S.repr), ← comp_whiskerRight_assoc, IsSplitMono.id, id_whiskerRight,
      Category.id_comp, Category.comp_id]
  have hST : retraction j ▷ (S.repr ⊗ T.repr) ≫ j ▷ (S.repr ⊗ T.repr) = 𝟙 _ := by
    simp [whiskerRight_tensor, ← comp_whiskerRight_assoc, hS', -comp_whiskerRight]
  refine ⟨(λ_ U.repr).inv ≫ retraction j ▷ U.repr, fun h ↦ hf ?_⟩
  have h' : retraction j ▷ U.repr = 0 := by rwa [← cancel_epi (λ_ U.repr).inv, comp_zero]
  have hf' : 𝟙_ C ◁ f = 0 := by
    rw [← Category.comp_id (𝟙_ C ◁ f), ← hST, whisker_exchange_assoc, h', zero_comp]
  rw [← cancel_epi (λ_ U.repr).hom, ← leftUnitor_naturality, hf', zero_comp, comp_zero]

/-- If the tensor unit is semisimple, a right unit of `T` is a right unit of every simple
constituent of `S ⊗ T`. -/
theorem IsRightUnit.of_ne_zero (h1 : IsSemisimpleObject (𝟙_ C)) (hT : IsRightUnit T E)
    {f : U.repr ⟶ S.repr ⊗ T.repr} (hf : f ≠ 0) : IsRightUnit U E := by
  obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
  have := isSplitMono_of_nonzero_from_simple h1 hj
  have := hT.isIso_whiskerLeft_rightUnitor h1 hj
  have : IsIso (T.repr ◁ j) := .of_isIso_comp_right _ (ρ_ T.repr).hom
  -- The idempotent `retraction j ≫ j` of the unit acts on `T`, hence on `S ⊗ T`, by the identity.
  have hT' : T.repr ◁ retraction j ≫ T.repr ◁ j = 𝟙 _ := by
    rw [← cancel_epi (T.repr ◁ j), ← whiskerLeft_comp_assoc, IsSplitMono.id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  have hST : (S.repr ⊗ T.repr) ◁ retraction j ≫ (S.repr ⊗ T.repr) ◁ j = 𝟙 _ := by
    simp [tensor_whiskerLeft, ← whiskerLeft_comp_assoc, hT', -MonoidalCategory.whiskerLeft_comp]
  refine ⟨(ρ_ U.repr).inv ≫ U.repr ◁ retraction j, fun h ↦ hf ?_⟩
  have h' : U.repr ◁ retraction j = 0 := by rwa [← cancel_epi (ρ_ U.repr).inv, comp_zero]
  have hf' : f ▷ 𝟙_ C = 0 := by
    rw [← Category.comp_id (f ▷ 𝟙_ C), ← hST, ← whisker_exchange_assoc, h', zero_comp]
  rw [← cancel_epi (ρ_ U.repr).hom, ← rightUnitor_naturality, hf', zero_comp, comp_zero]

section Preadditive

variable [MonoidalPreadditive C]

/-- If the tensor unit is semisimple and the tensor product is additive in each variable, the object
`X ⊗ (E ⊗ F) ⊗ Y` is zero for distinct unit constituents `E` and `F`. -/
private theorem isZero_tensorObj_tensorObj (h1 : IsSemisimpleObject (𝟙_ C)) (hEF : E ≠ F)
    (X Y : C) : IsZero (X ⊗ (E.repr ⊗ F.repr) ⊗ Y) :=
  (tensorLeft X).map_isZero
    ((tensorRight Y).map_isZero (UnitConstituent.isZero_tensorObj_of_ne h1 hEF))

/-- If the tensor unit is semisimple and the tensor product is additive in each variable, a simple
class has at most one left unit. -/
theorem IsLeftUnit.unique (h1 : IsSemisimpleObject (𝟙_ C)) (hE : IsLeftUnit E S)
    (hF : IsLeftUnit F S) : E = F := by
  obtain ⟨e⟩ := hE.nonempty_iso h1
  obtain ⟨f⟩ := hF.nonempty_iso h1
  by_contra hne
  refine Simple.not_isZero S.repr (IsZero.of_iso
    ((tensorRight S.repr).map_isZero (UnitConstituent.isZero_tensorObj_of_ne h1 hne)) ?_)
  exact e.symm ≪≫ whiskerLeftIso _ f.symm ≪≫ (α_ _ _ _).symm

/-- If the tensor unit is semisimple and the tensor product is additive in each variable, a simple
class has at most one right unit. -/
theorem IsRightUnit.unique (h1 : IsSemisimpleObject (𝟙_ C)) (hE : IsRightUnit S E)
    (hF : IsRightUnit S F) : E = F := by
  obtain ⟨e⟩ := hE.nonempty_iso h1
  obtain ⟨f⟩ := hF.nonempty_iso h1
  by_contra hne
  refine Simple.not_isZero S.repr (IsZero.of_iso
    ((tensorLeft S.repr).map_isZero (UnitConstituent.isZero_tensorObj_of_ne h1 hne)) ?_)
  exact f.symm ≪≫ whiskerRightIso e.symm _ ≪≫ α_ _ _ _

/-- If the tensor unit is semisimple and the tensor product is additive in each variable, every
simple class has exactly one left unit. -/
theorem existsUnique_isLeftUnit (h1 : IsSemisimpleObject (𝟙_ C)) (S : SimpleClasses C) :
    ∃! E : UnitConstituent C, IsLeftUnit E S := by
  obtain ⟨W, _, a, j, ha, hj⟩ := exists_simple_of_nonzero_to_tensor_left h1
    (fun h ↦ id_ne_zero S.repr (by simpa using h =≫ (λ_ S.repr).hom) : (λ_ S.repr).inv ≠ 0)
  let e := classOfReprIso W
  have h : IsLeftUnit (.ofHom j hj) S :=
    ⟨a ≫ e.inv ▷ S.repr, fun h ↦ ha ((cancel_mono (e.inv ▷ S.repr)).1 (h.trans zero_comp.symm))⟩
  exact ⟨_, h, fun F hF ↦ hF.unique h1 h⟩

/-- If the tensor unit is semisimple and the tensor product is additive in each variable, every
simple class has exactly one right unit. -/
theorem existsUnique_isRightUnit (h1 : IsSemisimpleObject (𝟙_ C)) (S : SimpleClasses C) :
    ∃! E : UnitConstituent C, IsRightUnit S E := by
  obtain ⟨W, _, a, j, ha, hj⟩ := exists_simple_of_nonzero_to_tensor_right h1
    (fun h ↦ id_ne_zero S.repr (by simpa using h =≫ (ρ_ S.repr).hom) : (ρ_ S.repr).inv ≠ 0)
  let e := classOfReprIso W
  have h : IsRightUnit S (.ofHom j hj) :=
    ⟨a ≫ S.repr ◁ e.inv, fun h ↦ ha ((cancel_mono (S.repr ◁ e.inv)).1 (h.trans zero_comp.symm))⟩
  exact ⟨_, h, fun F hF ↦ hF.unique h1 h⟩

/-- The left unit of a simple class, if the tensor unit is semisimple and the tensor product is
additive in each variable. -/
def leftUnit (h1 : IsSemisimpleObject (𝟙_ C)) (S : SimpleClasses C) : UnitConstituent C :=
  (existsUnique_isLeftUnit h1 S).choose

/-- The right unit of a simple class, if the tensor unit is semisimple and the tensor product is
additive in each variable. -/
def rightUnit (h1 : IsSemisimpleObject (𝟙_ C)) (S : SimpleClasses C) : UnitConstituent C :=
  (existsUnique_isRightUnit h1 S).choose

/-- The chosen left unit is a left unit. -/
@[simp]
theorem isLeftUnit_leftUnit (h1 : IsSemisimpleObject (𝟙_ C)) (S : SimpleClasses C) :
    IsLeftUnit (leftUnit h1 S) S :=
  (existsUnique_isLeftUnit h1 S).choose_spec.1

/-- The chosen right unit is a right unit. -/
@[simp]
theorem isRightUnit_rightUnit (h1 : IsSemisimpleObject (𝟙_ C)) (S : SimpleClasses C) :
    IsRightUnit S (rightUnit h1 S) :=
  (existsUnique_isRightUnit h1 S).choose_spec.1

/-- Every left unit of a simple class is the chosen one. -/
theorem IsLeftUnit.leftUnit_eq (h1 : IsSemisimpleObject (𝟙_ C)) (h : IsLeftUnit E S) :
    leftUnit h1 S = E :=
  (isLeftUnit_leftUnit h1 S).unique h1 h

/-- Every right unit of a simple class is the chosen one. -/
theorem IsRightUnit.rightUnit_eq (h1 : IsSemisimpleObject (𝟙_ C)) (h : IsRightUnit S E) :
    rightUnit h1 S = E :=
  (isRightUnit_rightUnit h1 S).unique h1 h

/-- The left unit of a unit constituent is itself. -/
@[simp]
theorem leftUnit_toSimpleClass (h1 : IsSemisimpleObject (𝟙_ C)) (E : UnitConstituent C) :
    leftUnit h1 E.toSimpleClass = E :=
  (isLeftUnit_self h1 E).leftUnit_eq h1

/-- The right unit of a unit constituent is itself. -/
@[simp]
theorem rightUnit_toSimpleClass (h1 : IsSemisimpleObject (𝟙_ C)) (E : UnitConstituent C) :
    rightUnit h1 E.toSimpleClass = E :=
  (isRightUnit_self h1 E).rightUnit_eq h1

/-! ### Units of the constituents of a tensor product -/

/-- Suppose that the tensor unit is semisimple and the tensor product is additive in each variable.
If there is a nonzero morphism to `S ⊗ T`, for example from a simple constituent, the right unit of
`S` is the left unit of `T`. -/
theorem IsRightUnit.eq_of_ne_zero (h1 : IsSemisimpleObject (𝟙_ C)) (hS : IsRightUnit S E)
    (hT : IsLeftUnit F T) {X : C} {f : X ⟶ S.repr ⊗ T.repr} (hf : f ≠ 0) : E = F := by
  obtain ⟨s⟩ := hS.nonempty_iso h1
  obtain ⟨t⟩ := hT.nonempty_iso h1
  by_contra hne
  refine hf (IsZero.eq_of_tgt (IsZero.of_iso
    (isZero_tensorObj_tensorObj h1 hne S.repr T.repr) ?_) _ _)
  exact (s.symm ⊗ᵢ t.symm) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm

end Preadditive

end SimpleClasses

section SimpleUnit

/-! ### Simple unit -/

variable [Simple (𝟙_ C)]

/-- If the tensor unit is simple, its class is the only unit constituent. -/
instance : Unique (UnitConstituent C) where
  default := .ofHom (𝟙 (𝟙_ C)) (id_ne_zero _)
  uniq E := by
    obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
    have := isIso_of_hom_simple hj
    exact UnitConstituent.ext ((SimpleClasses.eq_iff_nonempty_iso _ _).2
      ⟨asIso j ≪≫ (SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩)

/-- If the tensor unit is simple, the unit constituent is the class of the unit. -/
theorem UnitConstituent.toSimpleClass_eq_classOf_tensorUnit (E : UnitConstituent C) :
    E.toSimpleClass = SimpleClasses.classOf (𝟙_ C) := by
  rw [Unique.eq_default E]
  -- The default unit constituent is defined from the identity of the unit.
  rfl

/-- If the tensor unit is simple, every unit constituent is a left unit of every simple class. -/
@[simp]
theorem SimpleClasses.isLeftUnit_of_simple_unit (E : UnitConstituent C) (S : SimpleClasses C) :
    IsLeftUnit E S := by
  obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
  have := isIso_of_hom_simple hj
  exact ⟨(λ_ S.repr).inv ≫ inv j ▷ S.repr, fun h ↦ id_ne_zero S.repr (by
    rw [← cancel_mono ((λ_ S.repr).inv ≫ inv j ▷ S.repr), h, comp_zero, comp_zero])⟩

/-- If the tensor unit is simple, every unit constituent is a right unit of every simple class. -/
@[simp]
theorem SimpleClasses.isRightUnit_of_simple_unit (S : SimpleClasses C) (E : UnitConstituent C) :
    IsRightUnit S E := by
  obtain ⟨j, hj⟩ := E.exists_hom_ne_zero
  have := isIso_of_hom_simple hj
  exact ⟨(ρ_ S.repr).inv ≫ S.repr ◁ inv j, fun h ↦ id_ne_zero S.repr (by
    rw [← cancel_mono ((ρ_ S.repr).inv ≫ S.repr ◁ inv j), h, comp_zero, comp_zero])⟩

end SimpleUnit

end TauCeti
