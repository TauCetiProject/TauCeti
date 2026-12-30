/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import TauCeti.CategoryTheory.Abelian.SubquotientHull
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
import TauCeti.CategoryTheory.Monoidal.SubquotientHull

/-!
# Tensor generators

An object `X` with a right dual `Xᘁ` in a monoidal category with finite biproducts
*tensor-generates* the category if every object is a quotient of a subobject of a finite
direct sum of tensor words

```text
X^{⊗ a} ⊗ (Xᘁ)^{⊗ b},
```

where a tensor power with exponent zero is the tensor unit (`TauCeti.tensorPow`). Equivalently,
every object is a subquotient of `P(X, Xᘁ)` for a polynomial `P` with natural coefficients in
two variables. For the representations of an affine group scheme over a field, this is the
categorical form of the coordinate algebra being finitely generated (Deligne–Milne,
Proposition 2.20(b)).

Tensor generation is weaker than generation under finite sums and subquotients alone: the
degree-one character of `𝔾ₘ` tensor-generates its representations, but its finite sums and
subquotients only contain representations of weight one.

Tensor generation is invariant under monoidal equivalences, which lets a criterion proved for
comodules be read on any category monoidally equivalent to them.

## Main declarations

* `TauCeti.IsTensorGenerator`: the object `X` tensor-generates with its right dual, unfolded by
  `TauCeti.isTensorGenerator_iff`.
* `TauCeti.IsTensorGenerator.of_tensorPow` and `TauCeti.IsTensorGenerator.of_tensorPowRetractHull`:
  if `X` has a right dual, it suffices to reach every object from tensor powers of `X`. The dual need
  not occur in the tensor words.
* `TauCeti.IsTensorGenerator.of_closure_eq_top`: let `S : M → C` be a family in an abelian monoidal
  category which reaches every object and in which `S (μ + ν)` is a constituent of `S μ ⊗ S ν`. If
  tensoring is additive and preserves monomorphisms and epimorphisms in each variable, an object `X`
  with a right dual tensor-generates as soon as its tensor powers reach the members `S μ` for
  generators `μ` of `M`.
* `CategoryTheory.Equivalence.isTensorGenerator_obj_iff` and
  `CategoryTheory.Equivalence.exists_isTensorGenerator_iff`: tensor generators correspond under a
  monoidal equivalence.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.20.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  [HasFiniteBiproducts C]

/-- An object `X` with a right dual `Xᘁ` *tensor-generates* `C` if every object of `C` is a
quotient of a subobject of a finite direct sum of tensor words `X^{⊗ a} ⊗ (Xᘁ)^{⊗ b}`; a tensor
power with exponent zero is the tensor unit. -/
def IsTensorGenerator (X : C) [HasRightDual X] : Prop :=
  ∀ Y : C, ∃ (ι : Type) (_ : Finite ι) (a b : ι → ℕ) (Z : C)
    (i : Z ⟶ ⨁ fun j ↦ tensorPow X (a j) ⊗ tensorPow Xᘁ (b j)) (p : Z ⟶ Y), Mono i ∧ Epi p

/-- Unfolding `IsTensorGenerator`: every object is a quotient of a subobject of a finite direct
sum of tensor words in `X` and `Xᘁ`. -/
theorem isTensorGenerator_iff (X : C) [HasRightDual X] :
    IsTensorGenerator X ↔ ∀ Y : C, ∃ (ι : Type) (_ : Finite ι) (a b : ι → ℕ) (Z : C)
      (i : Z ⟶ ⨁ fun j ↦ tensorPow X (a j) ⊗ tensorPow Xᘁ (b j)) (p : Z ⟶ Y), Mono i ∧ Epi p :=
  Iff.rfl

/-- An object with a right dual tensor-generates if every object is a quotient of a subobject of a
finite direct sum of its tensor powers: the dual need not occur in the tensor words. -/
theorem IsTensorGenerator.of_tensorPow {X : C} [HasRightDual X]
    (h : ∀ Y : C, ∃ (ι : Type) (_ : Finite ι) (a : ι → ℕ) (Z : C)
      (i : Z ⟶ ⨁ fun j ↦ tensorPow X (a j)) (p : Z ⟶ Y), Mono i ∧ Epi p) :
    IsTensorGenerator X := by
  refine (isTensorGenerator_iff X).2 fun Y ↦ ?_
  obtain ⟨ι, _, a, Z, i, p, _, hp⟩ := h Y
  exact ⟨ι, inferInstance, a, fun _ ↦ 0, Z,
    i ≫ (biproduct.mapIso fun j ↦ (ρ_ (tensorPow X (a j))).symm).hom, p, mono_comp _ _, hp⟩

/-- An object `X` with a right dual tensor-generates if every object is a subquotient of a finite sum
of copies of a retract of a finite sum of tensor powers of `X`. -/
theorem IsTensorGenerator.of_tensorPowRetractHull {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [MonoidalCategory C] {X : C} [HasRightDual X]
    (h : ∀ Y : C, ∃ W, tensorPowRetractHull X W ∧ subquotientHull W Y) :
    IsTensorGenerator X := by
  refine .of_tensorPow fun Y ↦ ?_
  obtain ⟨W, hW, hY⟩ := h Y
  obtain ⟨ι, _, Z, i, p, _, hp⟩ := subquotientHull_iff.1 hY
  -- The sum of the copies of `W` is itself a retract of a finite sum of tensor powers.
  obtain ⟨κ, _, a, ⟨r⟩⟩ :=
    (tensorPowRetractHull_iff X _).1 (tensorPowRetractHull_biproduct fun _ : ι ↦ hW)
  exact ⟨κ, inferInstance, a, Z, i ≫ r.i, p, mono_comp _ _, hp⟩

section Family

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **Tensor generators from generators of an index.** Let `S : M → C` be a family of objects of an
abelian monoidal category, indexed by a type `M` with an addition, such that every object is a
subquotient of a finite direct sum of members and `S (μ + ν)` is a subquotient of a finite sum of
copies of `S μ ⊗ S ν`. Suppose that tensoring is additive and preserves monomorphisms and
epimorphisms in each variable. An object `X` with a right dual tensor-generates `C` if, for all `μ`
in a set generating `M` under addition, `S μ` is a subquotient of a finite sum of copies of a
retract of a finite sum of tensor powers of `X`. -/
theorem IsTensorGenerator.of_closure_eq_top {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [∀ X : C, (tensorLeft X).PreservesMonomorphisms]
    [∀ X : C, (tensorRight X).PreservesMonomorphisms]
    [∀ X : C, (tensorLeft X).PreservesEpimorphisms]
    [∀ X : C, (tensorRight X).PreservesEpimorphisms] {M : Type*} [Add M] {S : M → C}
    (hS : ∀ Y : C, ∃ (κ : Type) (_ : Finite κ) (f : κ → M), subquotientHull (⨁ fun k ↦ S (f k)) Y)
    (hadd : ∀ μ ν : M, subquotientHull (S μ ⊗ S ν) (S (μ + ν))) {T : Set M}
    (hT : AddSubsemigroup.closure T = ⊤) {X : C} [HasRightDual X]
    (hX : ∀ μ ∈ T, ∃ W, tensorPowRetractHull X W ∧ subquotientHull W (S μ)) :
    IsTensorGenerator X := by
  have hSμ (μ : M) : ∃ W, tensorPowRetractHull X W ∧ subquotientHull W (S μ) := by
    have hμ : μ ∈ AddSubsemigroup.closure T := hT ▸ AddSubsemigroup.mem_top μ
    induction hμ using AddSubsemigroup.closure_induction with
    | mem μ h => exact hX μ h
    | add μ ν _ _ hμ hν =>
      obtain ⟨V, hV, hVμ⟩ := hμ
      obtain ⟨W, hW, hWν⟩ := hν
      exact ⟨V ⊗ W, ObjectProperty.prop_tensor hV hW,
        subquotientHull_le_of_mem (hVμ.tensor hWν) _ (hadd μ ν)⟩
  refine .of_tensorPowRetractHull fun Y ↦ ?_
  obtain ⟨κ, _, f, hf⟩ := hS Y
  choose W hW hWf using fun k ↦ hSμ (f k)
  exact ⟨⨁ W, tensorPowRetractHull_biproduct hW, subquotientHull_le_of_mem
    (subquotientHull_biproduct _ fun k ↦ (hWf k).mono_left (biproduct.ι W k)) _ hf⟩

end Family

end TauCeti

namespace CategoryTheory.Equivalence

open TauCeti

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (E : C ≌ D) [E.functor.Monoidal]

variable [HasZeroMorphisms C] [HasFiniteBiproducts C] [HasZeroMorphisms D] [HasFiniteBiproducts D]

/-- A monoidal equivalence sends a finite direct sum of tensor words `X^{⊗ a} ⊗ (Xᘁ)^{⊗ b}` to
the direct sum of the corresponding tensor words in the image of `X` and its right dual. -/
private noncomputable def functorObjBiproductTensorWordIso (X : C) [HasRightDual X]
    [HasRightDual (E.functor.obj X)] {ι : Type} [Finite ι] (a b : ι → ℕ) :
    E.functor.obj (⨁ fun j ↦ tensorPow X (a j) ⊗ tensorPow Xᘁ (b j)) ≅
      ⨁ fun j ↦ tensorPow (E.functor.obj X) (a j) ⊗ tensorPow (E.functor.obj X)ᘁ (b j) :=
  E.functor.mapBiproduct _ ≪≫
    biproduct.mapIso (fun j ↦ (Functor.Monoidal.μIso E.functor _ _).symm ≪≫
      (E.functor.mapTensorPowIso X (a j) ⊗ᵢ
        (E.functor.mapTensorPowIso Xᘁ (b j) ≪≫
          tensorPowMapIso (E.functor.mapRightDualIso X) (b j))))

/-- **Tensor generators under a monoidal equivalence.** An object tensor-generates with its
right dual exactly when its image under a monoidal equivalence does. -/
@[simp]
theorem isTensorGenerator_obj_iff (X : C) [HasRightDual X]
    [HasRightDual (E.functor.obj X)] :
    IsTensorGenerator (E.functor.obj X) ↔ IsTensorGenerator X := by
  constructor
  · intro h Y
    obtain ⟨ι, _, a, b, Z, i, p, _, _⟩ := h (E.functor.obj Y)
    exact ⟨ι, inferInstance, a, b, E.inverse.obj Z,
      E.inverse.map (i ≫ (E.functorObjBiproductTensorWordIso X a b).inv) ≫ E.unitInv.app _,
      E.inverse.map p ≫ E.unitInv.app Y, inferInstance, inferInstance⟩
  · intro h Y
    obtain ⟨ι, _, a, b, Z, i, p, _, _⟩ := h (E.inverse.obj Y)
    exact ⟨ι, inferInstance, a, b, E.functor.obj Z,
      E.functor.map i ≫ (E.functorObjBiproductTensorWordIso X a b).hom,
      E.functor.map p ≫ E.counit.app Y, inferInstance, inferInstance⟩

include E in
/-- A category with right duals has a tensor generator exactly when a monoidally equivalent one
has. -/
theorem exists_isTensorGenerator_iff [RightRigidCategory C] [RightRigidCategory D] :
    (∃ Y : D, IsTensorGenerator Y) ↔ ∃ X : C, IsTensorGenerator X := by
  let := E.inverseMonoidal
  exact ⟨fun ⟨Y, hY⟩ ↦ ⟨E.inverse.obj Y, (E.symm.isTensorGenerator_obj_iff Y).2 hY⟩,
    fun ⟨X, hX⟩ ↦ ⟨E.functor.obj X, (E.isTensorGenerator_obj_iff X).2 hX⟩⟩

end CategoryTheory.Equivalence
