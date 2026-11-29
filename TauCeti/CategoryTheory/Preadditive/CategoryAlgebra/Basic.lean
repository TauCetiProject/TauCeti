/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Small
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Data.DFinsupp.BigOperators
public import Mathlib.Data.DFinsupp.Module

import Mathlib.Algebra.Ring.Associator
import Mathlib.Data.DFinsupp.Small
import TauCeti.Data.DFinsupp.Basic

/-!
# Category algebras of preadditive categories

The category algebra is the direct sum of all morphism groups. Its multiplication
composes single entries in diagrammatic order and is zero on noncomposable entries.
For a finite object type, the sum of the identity entries is a unit.

For finite object types this is the ring of Mitchell, *Rings with several objects*,
§7, p. 33. For arbitrary object types we use the finite-support variant of Harada,
*Perfect categories I*, pp. 338–339, before Lemma 7. The ring structure and `CategoryAlgebra.lift`
follow Mathlib's direct sum ring `Mathlib.Algebra.DirectSum.Ring` and `DirectSum.toSemiring`.

To compute an entry of a product, use `CategoryAlgebra.mul_apply_eq_sum_of_notMem` to sum over
any finite set of intermediate objects outside which the composites vanish, or
`CategoryAlgebra.mul_apply_eq_sum_row_support` to sum over the finitely many nonzero entries in the
corresponding row of the left factor. When the object type is a `Fintype`,
`CategoryAlgebra.mul_apply` sums over all intermediate objects instead. Products with a single
entry are computed by `CategoryAlgebra.single_mul_apply` and `CategoryAlgebra.mul_single_apply`.

## Main declarations

* `TauCeti.CategoryAlgebra`: the finitely supported morphism matrices of a preadditive category.
* `TauCeti.CategoryAlgebra.mul_apply_eq_sum_of_notMem`,
  `TauCeti.CategoryAlgebra.mul_apply_eq_sum_row_support` and `TauCeti.CategoryAlgebra.mul_apply`:
  the entrywise product formulas over a finite set containing the nonzero composites, over a row
  support and over a finite object type.
* `TauCeti.CategoryAlgebra.lift`: the nonunital ring homomorphism extending additive maps on the
  morphism groups that send composites to products and products of noncomposable morphisms to zero.
* `TauCeti.CategoryAlgebra.liftEquiv`: the correspondence between such families of additive maps
  and nonunital ring homomorphisms out of the category algebra.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace TauCeti

universe u v w

/-- The direct sum of the morphism groups of a preadditive category, with diagrammatic
matrix multiplication. The representation is exposed so Mathlib’s `DFinsupp` API can be
used directly for the inherited additive and function-like operations. -/
@[expose, implicit_reducible]
def CategoryAlgebra (C : Type u) [Category.{v} C] [Preadditive C] : Type (max u v) :=
  Π₀ p : C × C, (p.1 ⟶ p.2)

namespace CategoryAlgebra

open DFinsupp (single)

variable {C : Type u} [Category.{v} C] [Preadditive C]

instance : DFunLike (CategoryAlgebra C) (C × C) (fun p ↦ p.1 ⟶ p.2) :=
  inferInstanceAs (DFunLike (Π₀ p : C × C, (p.1 ⟶ p.2)) (C × C) (fun p ↦ p.1 ⟶ p.2))

instance : AddCommGroup (CategoryAlgebra C) :=
  inferInstanceAs (AddCommGroup (Π₀ p : C × C, (p.1 ⟶ p.2)))

/- Implementation note: as for Mathlib's direct sum ring `Mathlib.Algebra.DirectSum.Ring`, the
multiplication is the additive extension of a biadditive map on the summands, and associativity is
the equality `AddMonoidHom.mulLeft₃ = AddMonoidHom.mulRight₃`, checked on single entries. The
internal definitions use `Classical.decEq`; the public lemmas accept any decidable equality on
pairs of objects. -/

open Classical in
private noncomputable def mulEntry [DecidableEq (C × C)] (p q : C × C) :
    (p.1 ⟶ p.2) →+ (q.1 ⟶ q.2) →+ (Π₀ r : C × C, r.1 ⟶ r.2) :=
  if h : p.2 = q.1 then
    (AddMonoidHom.compr₂ compHom
      (DFinsupp.singleAddHom (fun p : C × C ↦ p.1 ⟶ p.2) (p.1, q.2))).comp
      (rightComp _ (eqToHom h))
  else 0

private noncomputable def mulHom [DecidableEq (C × C)] : (Π₀ p : C × C, p.1 ⟶ p.2) →+
    (Π₀ q : C × C, q.1 ⟶ q.2) →+ (Π₀ r : C × C, r.1 ⟶ r.2) :=
  DFinsupp.sumAddHom fun p ↦
    DFinsupp.liftAddHom.toAddMonoidHom.comp (AddMonoidHom.pi (mulEntry p))

@[no_expose]
noncomputable instance : Mul (CategoryAlgebra C) :=
  ⟨fun a b ↦ letI := Classical.decEq (C × C); mulHom a b⟩

private theorem mul_def [DecidableEq (C × C)] (a b : CategoryAlgebra C) : a * b = mulHom a b := by
  obtain rfl : ‹DecidableEq (C × C)› = Classical.decEq _ := Subsingleton.elim _ _
  rfl

noncomputable instance : NonUnitalNonAssocRing (CategoryAlgebra C) where
  __ := (inferInstance : AddCommGroup (CategoryAlgebra C))
  __ := (inferInstance : Mul (CategoryAlgebra C))
  zero_mul a := by
    classical
    rw [mul_def]
    exact (DFunLike.congr_fun (map_zero (mulHom (C := C))) a).trans (AddMonoidHom.zero_apply a)
  mul_zero a := by
    classical
    rw [mul_def]
    exact map_zero (mulHom a)
  left_distrib a b c := by
    classical
    simp only [mul_def]
    exact map_add (mulHom a) b c
  right_distrib a b c := by
    classical
    simp only [mul_def]
    exact DFunLike.congr_fun (map_add (mulHom (C := C)) a b) c

/-- Single entries indexed by arbitrary pairs multiply by composing their morphisms, transported
along the equality of the target of the first with the source of the second, and multiply to zero
when these objects differ. -/
theorem single_mul_single_eq [DecidableEq (C × C)] [DecidableEq C] (p q : C × C)
    (f : p.1 ⟶ p.2) (g : q.1 ⟶ q.2) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C) (single p f) (single q g) =
      if h : p.2 = q.1 then
        single (β := fun p : C × C ↦ p.1 ⟶ p.2) (p.1, q.2) (f ≫ eqToHom h ≫ g)
      else 0 := by
  calc
    _ = mulEntry p q f g := by
      rw [mul_def, mulHom, DFinsupp.sumAddHom_single (β := fun p : C × C ↦ p.1 ⟶ p.2),
        AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        DFinsupp.liftAddHom_apply_single, AddMonoidHom.pi_apply]
    _ = _ := by
      unfold mulEntry
      split_ifs
      · exact congrArg (single (β := fun p : C × C ↦ p.1 ⟶ p.2) (p.1, q.2))
          (Category.assoc _ _ _)
      · rfl

/-- Single entries multiply by composing their morphisms at the common object. -/
@[simp]
theorem single_mul_single [DecidableEq (C × C)] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C)
      (single (X, Y) f) (single (Y, Z) g) =
      single (β := fun p : C × C ↦ p.1 ⟶ p.2) (X, Z) (f ≫ g) := by
  classical
  rw [single_mul_single_eq]
  simp

/-- Single entries with mismatched middle objects multiply to zero. -/
@[simp]
theorem single_mul_single_of_ne [DecidableEq (C × C)] {X Y Z W : C} (h : Y ≠ Z) (f : X ⟶ Y)
    (g : Z ⟶ W) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C)
      (single (X, Y) f) (single (Z, W) g) = 0 := by
  classical
  rw [single_mul_single_eq]
  exact dite_eq_right h

private theorem single_mul_assoc [DecidableEq (C × C)] {X Y Z W U V : C} (f : X ⟶ Y) (g : Z ⟶ W)
    (h : U ⟶ V) :
    let mul : CategoryAlgebra C → CategoryAlgebra C → CategoryAlgebra C := (· * ·)
    mul (mul (single (X, Y) f) (single (Z, W) g)) (single (U, V) h) =
      mul (single (X, Y) f) (mul (single (Z, W) g) (single (U, V) h)) := by
  dsimp only
  by_cases h₁ : Y = Z
  · subst Z
    by_cases h₂ : W = U
    · subst U
      simp [Category.assoc]
    · simp [h₂]
  · by_cases h₂ : W = U
    · subst U
      simp [h₁]
    · simp [h₁, h₂]

/-- Biadditive maps out of the category algebra agree when they agree on pairs of single
entries. -/
private theorem addHom_ext₂ [DecidableEq (C × C)] {M : Type*} [AddCommMonoid M]
    {F G : CategoryAlgebra C →+ CategoryAlgebra C →+ M}
    (h : ∀ (p q : C × C) (f : p.1 ⟶ p.2) (g : q.1 ⟶ q.2),
      F (single p f) (single q g) = G (single p f) (single q g)) : F = G :=
  DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2) fun p f ↦
    DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2) fun q g ↦ h p q f g

noncomputable instance : NonUnitalRing (CategoryAlgebra C) where
  __ := (inferInstance : NonUnitalNonAssocRing (CategoryAlgebra C))
  mul_assoc := by
    classical
    have heq : AddMonoidHom.mulLeft₃ (R := CategoryAlgebra C) = AddMonoidHom.mulRight₃ := by
      refine addHom_ext₂ fun ⟨X, Y⟩ ⟨Z, W⟩ f g ↦ ?_
      apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
      rintro ⟨U, V⟩ h
      rw [AddMonoidHom.mulLeft₃_apply (R := CategoryAlgebra C),
        AddMonoidHom.mulRight₃_apply (R := CategoryAlgebra C)]
      exact single_mul_assoc f g h
    exact (AddMonoidHom.mulLeft₃_eq_mulRight₃_iff_associative.mp heq).assoc

section Lift

variable {A : Type*} [NonUnitalNonAssocSemiring A]

/-- The additive extension of a family of additive maps on the morphism groups, as a nonunital
ring homomorphism. The family must send composites to products and multiply noncomposable
morphisms to zero. -/
noncomputable def lift (φ : ∀ p : C × C, (p.1 ⟶ p.2) →+ A)
    (map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      φ (X, Z) (f ≫ g) = φ (X, Y) f * φ (Y, Z) g)
    (mul_eq_zero_of_ne : ∀ {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W),
      Y ≠ Z → φ (X, Y) f * φ (Z, W) g = 0) :
    CategoryAlgebra C →ₙ+* A :=
  letI := Classical.decEq (C × C)
  { DFinsupp.liftAddHom (β := fun p : C × C ↦ p.1 ⟶ p.2) φ with
    map_mul' := by
      let F : CategoryAlgebra C →+ A := DFinsupp.liftAddHom φ
      refine (AddMonoidHom.map_mul_iff F).mpr (addHom_ext₂ fun ⟨X, Y⟩ ⟨Z, W⟩ f g ↦ ?_)
      have hF (p : C × C) (h : p.1 ⟶ p.2) : F (single p h) = φ p h :=
        DFinsupp.liftAddHom_apply_single φ p h
      obtain rfl | h := eq_or_ne Y Z
      · simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
          AddMonoidHom.mul_apply, single_mul_single, hF, map_comp]
      · simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
          AddMonoidHom.mul_apply, single_mul_single_of_ne h, map_zero, hF,
          mul_eq_zero_of_ne f g h] }

/-- The additive map underlying `lift` is the additive extension `DFinsupp.liftAddHom φ`. -/
@[simp]
theorem lift_toAddMonoidHom [DecidableEq (C × C)] (φ : ∀ p : C × C, (p.1 ⟶ p.2) →+ A) (map_comp)
    (mul_eq_zero_of_ne) :
    (lift φ map_comp mul_eq_zero_of_ne : CategoryAlgebra C →+ A) =
      DFinsupp.liftAddHom (β := fun p : C × C ↦ p.1 ⟶ p.2) φ := by
  obtain rfl : ‹DecidableEq (C × C)› = Classical.decEq _ := Subsingleton.elim _ _
  rfl

/-- `lift` sends a single entry to the value of the given additive map on it. -/
@[simp]
theorem lift_single [DecidableEq (C × C)] (φ : ∀ p : C × C, (p.1 ⟶ p.2) →+ A) (map_comp)
    (mul_eq_zero_of_ne) (p : C × C) (f : p.1 ⟶ p.2) :
    lift φ map_comp mul_eq_zero_of_ne (single p f) = φ p f :=
  (DFunLike.congr_fun (lift_toAddMonoidHom φ map_comp mul_eq_zero_of_ne) (single p f)).trans
    (DFinsupp.liftAddHom_apply_single φ p f)

/-- Nonunital ring homomorphisms out of the category algebra agree when they agree on each
summand of morphisms. -/
@[ext high]
theorem nonUnitalRingHom_ext' [DecidableEq (C × C)] {F G : CategoryAlgebra C →ₙ+* A}
    (h : ∀ p : C × C,
      (F : CategoryAlgebra C →+ A).comp (DFinsupp.singleAddHom (fun p : C × C ↦ p.1 ⟶ p.2) p) =
        (G : CategoryAlgebra C →+ A).comp (DFinsupp.singleAddHom _ p)) :
    F = G :=
  NonUnitalRingHom.toAddMonoidHom_injective <| DFinsupp.addHom_ext' h

/-- Nonunital ring homomorphisms out of the category algebra are determined by their values on
single entries. -/
theorem nonUnitalRingHom_ext [DecidableEq (C × C)] {F G : CategoryAlgebra C →ₙ+* A}
    (h : ∀ (p : C × C) (f : p.1 ⟶ p.2), F (single p f) = G (single p f)) : F = G :=
  nonUnitalRingHom_ext' fun p ↦ AddMonoidHom.ext (h p)

/-- Restricting a homomorphism out of the category algebra to the summand at `p` evaluates it on
single entries. -/
private theorem comp_singleAddHom_apply [DecidableEq (C × C)] (F : CategoryAlgebra C →ₙ+* A)
    (p : C × C) (f : p.1 ⟶ p.2) :
    (F : CategoryAlgebra C →+ A).comp (DFinsupp.singleAddHom (fun p : C × C ↦ p.1 ⟶ p.2) p) f =
      F (single p f) := by
  rw [AddMonoidHom.comp_apply, DFinsupp.singleAddHom_apply, AddMonoidHom.coe_ofClass]

/-- Nonunital ring homomorphisms out of the category algebra correspond to families of additive
maps on the morphism groups that send composites to products and multiply noncomposable morphisms
to zero. The forward map is `lift`; the inverse restricts a homomorphism to the single entries. -/
noncomputable def liftEquiv [DecidableEq (C × C)] :
    {φ : ∀ p : C × C, (p.1 ⟶ p.2) →+ A //
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), φ (X, Z) (f ≫ g) = φ (X, Y) f * φ (Y, Z) g) ∧
        ∀ {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W), Y ≠ Z → φ (X, Y) f * φ (Z, W) g = 0} ≃
      (CategoryAlgebra C →ₙ+* A) where
  toFun φ := lift φ.val φ.property.1 φ.property.2
  invFun F := ⟨fun p ↦ (F : CategoryAlgebra C →+ A).comp
      (DFinsupp.singleAddHom (fun p : C × C ↦ p.1 ⟶ p.2) p),
    fun f g ↦ by
      rw [comp_singleAddHom_apply, comp_singleAddHom_apply, comp_singleAddHom_apply, ← map_mul,
        single_mul_single],
    fun f g h ↦ by
      rw [comp_singleAddHom_apply, comp_singleAddHom_apply, ← map_mul, single_mul_single_of_ne h,
        map_zero]⟩
  left_inv φ := Subtype.ext <| funext fun _ ↦ AddMonoidHom.ext fun f ↦ by
    rw [comp_singleAddHom_apply, lift_single]
  right_inv F := nonUnitalRingHom_ext fun _ f ↦ by
    rw [lift_single, comp_singleAddHom_apply]

/-- `liftEquiv` sends a compatible family to its `lift`. -/
@[simp]
theorem liftEquiv_apply [DecidableEq (C × C)] (φ) :
    (liftEquiv φ : CategoryAlgebra C →ₙ+* A) = lift φ.val φ.property.1 φ.property.2 :=
  (rfl)

/-- The inverse of `liftEquiv` evaluates a homomorphism on single entries. -/
@[simp]
theorem liftEquiv_symm_apply_coe [DecidableEq (C × C)] (F : CategoryAlgebra C →ₙ+* A)
    (p : C × C) (f : p.1 ⟶ p.2) :
    (liftEquiv.symm F).val p f = F (single p f) :=
  comp_singleAddHom_apply F p f

end Lift

section Linear

variable {R : Type*} [Semiring R] [Linear R C]

/-- An `R`-linear structure on `C` gives the entrywise `R`-module structure on the category
algebra, for any object type. -/
instance : Module R (CategoryAlgebra C) :=
  inferInstanceAs (Module R (Π₀ p : C × C, (p.1 ⟶ p.2)))

/-- The scalar action on the category algebra is entrywise. -/
@[simp]
theorem smul_apply (r : R) (a : CategoryAlgebra C) (p : C × C) : (r • a) p = r • a p :=
  DFinsupp.smul_apply (β := fun p : C × C ↦ p.1 ⟶ p.2) r a p

end Linear

/-- If the objects and all hom types are `w`-small, so is the category algebra. Finite object
types are `w`-small by `Countable.toSmall`, so for finitely many objects `w`-small hom types
suffice. -/
instance [Small.{w} C] [LocallySmall.{w} C] : Small.{w} (CategoryAlgebra C) :=
  inferInstanceAs (Small.{w} (Π₀ p : C × C, (p.1 ⟶ p.2)))

/-- Reads an entry of a single entry of the category algebra as a `DFinsupp` entry. -/
private theorem single_apply [DecidableEq (C × C)] (p q : C × C) (f : p.1 ⟶ p.2) :
    DFunLike.coe (F := CategoryAlgebra C) (single p f) q =
      single (β := fun p : C × C ↦ p.1 ⟶ p.2) p f q :=
  rfl

/-- Left multiplication by a single entry composes it with the row of `b` at its target. -/
theorem single_mul_apply [DecidableEq (C × C)] {X Z U V : C} (f : U ⟶ V) (b : CategoryAlgebra C) :
    (HMul.hMul (α := CategoryAlgebra C) (single (U, V) f) b) (X, Z) =
      single (β := fun p : C × C ↦ p.1 ⟶ p.2) (U, V) f (X, V) ≫ b (V, Z) := by
  let product := (DFinsupp.evalAddMonoidHom (β := fun p : C × C ↦ p.1 ⟶ p.2) (X, Z)).comp
    (AddMonoidHom.mulLeft (R := CategoryAlgebra C) (single (U, V) f))
  let comp := (leftComp Z (single (β := fun p : C × C ↦ p.1 ⟶ p.2) (U, V) f (X, V))).comp
    (DFinsupp.evalAddMonoidHom (β := fun p : C × C ↦ p.1 ⟶ p.2) (V, Z))
  have hproduct (c : CategoryAlgebra C) :
      product c = (HMul.hMul (α := CategoryAlgebra C) (single (U, V) f) c) (X, Z) := rfl
  have hcomp (c : CategoryAlgebra C) :
      comp c = single (β := fun p : C × C ↦ p.1 ⟶ p.2) (U, V) f (X, V) ≫ c (V, Z) := rfl
  suffices h : product = comp by rw [← hproduct, ← hcomp, h]
  apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
  rintro ⟨W, T⟩ g
  rw [hproduct, hcomp]
  obtain rfl | h := eq_or_ne V W
  · rw [single_mul_single]
    simp only [single_apply]
    obtain rfl | hx := eq_or_ne U X <;> obtain rfl | hz := eq_or_ne T Z <;> simp [*]
  · rw [single_mul_single_of_ne h, DFinsupp.zero_apply,
      DFinsupp.single_eq_of_ne (i := (W, T)) (fun e ↦ h (congrArg Prod.fst e)), comp_zero]

/-- A single entry from `X` multiplies the row of `b` at its target into row `X`. -/
@[simp]
theorem single_mul_apply_same [DecidableEq (C × C)] {X Y Z : C} (f : X ⟶ Y)
    (b : CategoryAlgebra C) :
    (HMul.hMul (α := CategoryAlgebra C) (single (X, Y) f) b) (X, Z) = f ≫ b (Y, Z) := by
  rw [single_mul_apply, DFinsupp.single_eq_same]

/-- Left multiplication by a single entry from `U` vanishes outside row `U`. -/
@[simp]
theorem single_mul_apply_of_ne [DecidableEq (C × C)] {X Z U V : C} (h : U ≠ X) (f : U ⟶ V)
    (b : CategoryAlgebra C) :
    (HMul.hMul (α := CategoryAlgebra C) (single (U, V) f) b) (X, Z) = 0 := by
  rw [single_mul_apply, DFinsupp.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e).symm),
    zero_comp]

/-- Row `X` of an element of the category algebra, as an additive map. -/
private noncomputable def row (X : C) : CategoryAlgebra C →+ Π₀ Y : C, X ⟶ Y :=
  DFinsupp.comapDomain.addMonoidHom (β := fun p : C × C ↦ p.1 ⟶ p.2) (Prod.mk X)
    (Prod.mk_right_injective X)

private theorem row_eq_comapDomain (X : C) (a : CategoryAlgebra C) :
    row X a = DFinsupp.comapDomain (β := fun p : C × C ↦ p.1 ⟶ p.2) (Prod.mk X)
      (Prod.mk_right_injective X) a := by
  rw [row, DFinsupp.comapDomain.addMonoidHom_apply]

private theorem row_apply (X Y : C) (a : CategoryAlgebra C) : row X a Y = a (X, Y) := by
  rw [row_eq_comapDomain, DFinsupp.comapDomain_apply]

private theorem row_single_same [DecidableEq (C × C)] [DecidableEq C] {X Y : C} (f : X ⟶ Y) :
    row X (single (X, Y) f) = single Y f := by
  rw [row_eq_comapDomain]
  exact DFinsupp.comapDomain_single (β := fun p : C × C ↦ p.1 ⟶ p.2) (Prod.mk X)
    (Prod.mk_right_injective X) Y f

private theorem row_single_of_ne [DecidableEq (C × C)] {X U V : C} (h : X ≠ U) (f : U ⟶ V) :
    row X (single (U, V) f) = 0 := by
  rw [row_eq_comapDomain]
  exact DFinsupp.comapDomain_single_of_notMem_range (β := fun p : C × C ↦ p.1 ⟶ p.2)
    (Prod.mk_right_injective X) (i := (U, V)) (fun ⟨_, e⟩ ↦ h (congrArg Prod.fst e)) f

private theorem notMem_row_support_iff {X Y : C} [DecidableEq C]
    [∀ (Y : C) (f : X ⟶ Y), Decidable (f ≠ 0)]
    {a : CategoryAlgebra C} : Y ∉ (row X a).support ↔ a (X, Y) = 0 := by
  rw [DFinsupp.notMem_support_iff, row_apply]

/-- Each product entry sums composites over the support of the corresponding row of `a`. -/
theorem mul_apply_eq_sum_row_support [DecidableEq C] (a b : CategoryAlgebra C) (X Z : C)
    [∀ (Y : C) (f : X ⟶ Y), Decidable (f ≠ 0)] :
    (a * b) (X, Z) = ∑ Y ∈ (DFinsupp.comapDomain (β := fun p : C × C ↦ p.1 ⟶ p.2)
      (Prod.mk X) (Prod.mk_right_injective X) a).support, a (X, Y) ≫ b (Y, Z) := by
  classical
  let sumComp := DFinsupp.sumAddHom fun Y ↦ rightComp X (b (Y, Z))
  let product := (DFinsupp.evalAddMonoidHom (β := fun p : C × C ↦ p.1 ⟶ p.2) (X, Z)).comp
    (AddMonoidHom.mulRight b)
  have hproduct (c : CategoryAlgebra C) : product c = (c * b) (X, Z) := rfl
  have hrightComp (Y : C) (f : X ⟶ Y) : rightComp X (b (Y, Z)) f = f ≫ b (Y, Z) := rfl
  have h : product = sumComp.comp (row X) := by
    apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
    rintro ⟨U, V⟩ f
    rw [hproduct, AddMonoidHom.comp_apply]
    by_cases h : X = U
    · subst U
      rw [single_mul_apply_same, row_single_same, DFinsupp.sumAddHom_single, hrightComp]
    · rw [single_mul_apply_of_ne (Ne.symm h), row_single_of_ne h, map_zero]
  rw [← hproduct, h, AddMonoidHom.comp_apply, DFinsupp.sumAddHom_apply, ← row_eq_comapDomain]
  exact Finset.sum_congr rfl fun Y _ ↦ by
    rw [row_apply]
    exact hrightComp Y _

/-- Each product entry sums composites over any finite set of intermediate objects outside which
the composites vanish. -/
theorem mul_apply_eq_sum_of_notMem (a b : CategoryAlgebra C) (X Z : C) (s : Finset C)
    (hs : ∀ Y ∉ s, a (X, Y) ≫ b (Y, Z) = 0) :
    (a * b) (X, Z) = ∑ Y ∈ s, a (X, Y) ≫ b (Y, Z) := by
  classical
  rw [mul_apply_eq_sum_row_support, ← row_eq_comapDomain]
  exact Finset.sum_congr_of_eq_on_inter (fun Y _ hY ↦ hs Y hY)
    (fun Y _ hY ↦ by rw [notMem_row_support_iff.mp hY, zero_comp]) fun _ _ _ ↦ rfl

/-- Right multiplication by a single entry composes the column of `a` at its source with it. -/
theorem mul_single_apply [DecidableEq (C × C)] {X Z U V : C} (a : CategoryAlgebra C)
    (g : U ⟶ V) :
    (HMul.hMul (β := CategoryAlgebra C) a (single (U, V) g)) (X, Z) =
      a (X, U) ≫ single (β := fun p : C × C ↦ p.1 ⟶ p.2) (U, V) g (U, Z) := by
  rw [mul_apply_eq_sum_of_notMem _ _ X Z {U}, Finset.sum_singleton]
  intro Y hY
  rw [DFinsupp.single_eq_of_ne fun e ↦ Finset.notMem_singleton.mp hY (congrArg Prod.fst e),
    comp_zero]

/-- A single entry into `Z` multiplies the column of `a` at its source into column `Z`. -/
@[simp]
theorem mul_single_apply_same [DecidableEq (C × C)] {X Y Z : C} (a : CategoryAlgebra C)
    (g : Y ⟶ Z) :
    (HMul.hMul (β := CategoryAlgebra C) a (single (Y, Z) g)) (X, Z) = a (X, Y) ≫ g := by
  rw [mul_single_apply, DFinsupp.single_eq_same]

/-- Right multiplication by a single entry into `V` vanishes outside column `V`. -/
@[simp]
theorem mul_single_apply_of_ne [DecidableEq (C × C)] {X Z U V : C} (h : V ≠ Z)
    (a : CategoryAlgebra C) (g : U ⟶ V) :
    (HMul.hMul (β := CategoryAlgebra C) a (single (U, V) g)) (X, Z) = 0 := by
  rw [mul_single_apply, DFinsupp.single_eq_of_ne (fun e ↦ h (congrArg Prod.snd e).symm),
    comp_zero]

/-- Each product entry is the sum of the composites through the intermediate objects. -/
theorem mul_apply [Fintype C] (a b : CategoryAlgebra C) (X Z : C) :
    (a * b) (X, Z) = ∑ Y : C, a (X, Y) ≫ b (Y, Z) :=
  mul_apply_eq_sum_of_notMem a b X Z Finset.univ fun Y hY ↦ absurd (Finset.mem_univ Y) hY

/-- Multiplying by the identity entries at `X` on the left and at `Y` on the right cuts an element
down to its single entry at `(X, Y)`. -/
@[simp]
theorem single_id_mul_mul_single_id [DecidableEq (C × C)] (X Y : C) (a : CategoryAlgebra C) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C)
        (HMul.hMul (α := CategoryAlgebra C) (single (X, X) (𝟙 X)) a) (single (Y, Y) (𝟙 Y)) =
      single (β := fun p : C × C ↦ p.1 ⟶ p.2) (X, Y) (a (X, Y)) := by
  refine DFunLike.ext (F := CategoryAlgebra C) _ _ fun ⟨U, V⟩ ↦ ?_
  rw [single_apply]
  obtain rfl | hV := eq_or_ne Y V
  · rw [mul_single_apply_same, Category.comp_id]
    obtain rfl | hU := eq_or_ne X U
    · rw [single_mul_apply_same, Category.id_comp, DFinsupp.single_eq_same]
    · rw [single_mul_apply_of_ne hU, DFinsupp.single_eq_of_ne fun e ↦ hU (congrArg Prod.fst e).symm]
  · rw [mul_single_apply_of_ne hV, DFinsupp.single_eq_of_ne fun e ↦ hV (congrArg Prod.snd e).symm]

section Linear

variable {R : Type*} [Semiring R] [Linear R C]

/-- Scaling a single entry scales its morphism. -/
private theorem smul_single [DecidableEq (C × C)] (r : R) (p : C × C) (f : p.1 ⟶ p.2) :
    DistribSMul.toAddMonoidHom (CategoryAlgebra C) r (single p f) =
      single (β := fun p : C × C ↦ p.1 ⟶ p.2) p (r • f) :=
  (DFinsupp.single_smul (β := fun p : C × C ↦ p.1 ⟶ p.2) (i := p) r f).symm

/-- Scalars pass from the left factor of a product, by linearity of composition in its first
argument. -/
instance : IsScalarTower R (CategoryAlgebra C) (CategoryAlgebra C) where
  smul_assoc r a b := by
    classical
    rw [smul_eq_mul, smul_eq_mul]
    have h : (AddMonoidHom.mul (R := CategoryAlgebra C)).comp
          (DistribSMul.toAddMonoidHom (CategoryAlgebra C) r) =
        AddMonoidHom.mul.compr₂ (DistribSMul.toAddMonoidHom (CategoryAlgebra C) r) := by
      refine addHom_ext₂ fun ⟨X, Y⟩ ⟨Z, W⟩ f g ↦ ?_
      obtain rfl | h := eq_or_ne Y Z
      · simp only [AddMonoidHom.comp_apply, AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply,
          smul_single, single_mul_single, Linear.smul_comp]
      · simp only [AddMonoidHom.comp_apply, AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply,
          smul_single, single_mul_single_of_ne h, map_zero]
    exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- Scalars pass into the right factor of a product, by linearity of composition in its second
argument. -/
instance : SMulCommClass R (CategoryAlgebra C) (CategoryAlgebra C) where
  smul_comm r a b := by
    classical
    rw [smul_eq_mul, smul_eq_mul]
    have h : AddMonoidHom.mul.compr₂ (DistribSMul.toAddMonoidHom (CategoryAlgebra C) r) =
        (AddMonoidHom.mul (R := CategoryAlgebra C)).compl₂
          (DistribSMul.toAddMonoidHom (CategoryAlgebra C) r) := by
      refine addHom_ext₂ fun ⟨X, Y⟩ ⟨Z, W⟩ f g ↦ ?_
      obtain rfl | h := eq_or_ne Y Z
      · simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply,
          smul_single, single_mul_single, Linear.comp_smul]
      · simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply,
          smul_single, single_mul_single_of_ne h, map_zero]
    exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

end Linear

section Finite

variable [Finite C]

private noncomputable def identity : CategoryAlgebra C :=
  letI := Fintype.ofFinite C
  letI := Classical.decEq (C × C)
  ∑ X : C, single (β := fun p : C × C ↦ p.1 ⟶ p.2) (X, X) (𝟙 X)

private theorem identity_apply_diag (X : C) : (identity : CategoryAlgebra C) (X, X) = 𝟙 X := by
  let := Fintype.ofFinite C
  let := Classical.decEq (C × C)
  calc
    _ = ∑ Y : C, single (β := fun p : C × C ↦ p.1 ⟶ p.2) (Y, Y) (𝟙 Y) (X, X) :=
      DFinsupp.finsetSum_apply (β := fun p : C × C ↦ p.1 ⟶ p.2) _ _ _
    _ = _ := by
      rw [Finset.sum_eq_single X]
      · exact DFinsupp.single_eq_same
      · intro Y _ h
        exact DFinsupp.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e).symm)
      · simp

private theorem identity_apply_of_ne {X Y : C} (h : X ≠ Y) :
    (identity : CategoryAlgebra C) (X, Y) = 0 := by
  let := Fintype.ofFinite C
  let := Classical.decEq (C × C)
  calc
    _ = ∑ Z : C, single (β := fun p : C × C ↦ p.1 ⟶ p.2) (Z, Z) (𝟙 Z) (X, Y) :=
      DFinsupp.finsetSum_apply (β := fun p : C × C ↦ p.1 ⟶ p.2) _ _ _
    _ = 0 := Finset.sum_eq_zero fun Z _ ↦ DFinsupp.single_eq_of_ne
      (fun e ↦ h ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm))

private theorem identity_mul (a : CategoryAlgebra C) : identity * a = a := by
  let := Fintype.ofFinite C
  apply DFunLike.ext
  rintro ⟨X, Z⟩
  rw [mul_apply, Finset.sum_eq_single X, identity_apply_diag, Category.id_comp]
  · intro Y _ h
    rw [identity_apply_of_ne h.symm, zero_comp]
  · simp

private theorem mul_identity (a : CategoryAlgebra C) : a * identity = a := by
  let := Fintype.ofFinite C
  apply DFunLike.ext
  rintro ⟨X, Z⟩
  rw [mul_apply, Finset.sum_eq_single Z, identity_apply_diag, Category.comp_id]
  · intro Y _ h
    rw [identity_apply_of_ne h, comp_zero]
  · simp

@[no_expose]
noncomputable instance : One (CategoryAlgebra C) := ⟨identity⟩

private theorem one_def : (1 : CategoryAlgebra C) = identity := rfl

noncomputable instance : Ring (CategoryAlgebra C) where
  __ := (inferInstance : AddCommGroup (CategoryAlgebra C))
  __ := (inferInstance : NonUnitalSemiring (CategoryAlgebra C))
  __ := (inferInstance : One (CategoryAlgebra C))
  one_mul a := by rw [one_def]; exact identity_mul a
  mul_one a := by rw [one_def]; exact mul_identity a
  natCast := fun n ↦ n • (1 : CategoryAlgebra C)
  natCast_zero := zero_nsmul _
  natCast_succ := fun n ↦ succ_nsmul _ n
  intCast := fun n ↦ n • (1 : CategoryAlgebra C)
  intCast_ofNat := fun n ↦ natCast_zsmul _ n
  intCast_negSucc := fun n ↦ negSucc_zsmul _ n

/-- The diagonal entries of the unit are the identity morphisms. -/
@[simp]
theorem one_apply_diag (X : C) : (1 : CategoryAlgebra C) (X, X) = 𝟙 X := by
  rw [one_def]
  exact identity_apply_diag X

/-- The entries of the unit off the diagonal vanish. -/
@[simp]
theorem one_apply_of_ne {X Y : C} (h : X ≠ Y) : (1 : CategoryAlgebra C) (X, Y) = 0 := by
  rw [one_def]
  exact identity_apply_of_ne h

end Finite

/-- The unit is the sum of the identity morphisms in the diagonal entries. -/
theorem one_eq_sum_single [Fintype C] [DecidableEq (C × C)] :
    (1 : CategoryAlgebra C) = ∑ X : C, (single (X, X) (𝟙 X) : CategoryAlgebra C) := by
  -- The two sums differ only in their enumeration of the objects and their decidable equality.
  rw [one_def, identity]
  congr!

section Algebra

variable [Finite C] (R : Type*) [CommSemiring R] [Linear R C]

/-- The entrywise scalar action makes the finite-object category ring an algebra. -/
noncomputable instance : Algebra R (CategoryAlgebra C) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- The diagonal entries of the image of a scalar `r` are `r` times the identity morphisms. -/
@[simp]
theorem algebraMap_apply_diag (r : R) (X : C) :
    (algebraMap R (CategoryAlgebra C) r) (X, X) = r • 𝟙 X := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_diag]

/-- The entries of the image of a scalar off the diagonal vanish. -/
@[simp]
theorem algebraMap_apply_of_ne (r : R) {X Y : C} (h : X ≠ Y) :
    (algebraMap R (CategoryAlgebra C) r) (X, Y) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_of_ne h, smul_zero]

end Algebra

/-- The diagonal entries of the integer cast of `n` are `n` times the identity morphisms. -/
@[simp]
theorem intCast_apply_diag [Finite C] (n : ℤ) (X : C) :
    (n : CategoryAlgebra C) (X, X) = n • 𝟙 X := by
  simpa only [eq_intCast] using algebraMap_apply_diag ℤ n X

/-- The entries of an integer cast off the diagonal vanish. -/
@[simp]
theorem intCast_apply_of_ne [Finite C] (n : ℤ) {X Y : C} (h : X ≠ Y) :
    (n : CategoryAlgebra C) (X, Y) = 0 := by
  simpa only [eq_intCast] using algebraMap_apply_of_ne ℤ n h

end CategoryAlgebra

end TauCeti
