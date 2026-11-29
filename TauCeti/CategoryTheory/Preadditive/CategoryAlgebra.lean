/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Small
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.Data.DFinsupp.Module
public import Mathlib.RingTheory.Idempotents

import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Ring.Associator
import Mathlib.Data.DFinsupp.Small

/-!
# Category algebras of preadditive categories

The category algebra is the direct sum of all morphism groups. Its multiplication
composes single entries in diagrammatic order and is zero on noncomposable entries.
For a finite object type, the sum of the identity entries is a unit. The corresponding
orthogonal idempotents recover the object components of modules over the algebra.

For finite object types this is the ring of Mitchell, *Rings with several objects*,
§7, p. 33. For arbitrary object types we use the finite-support variant of Harada,
*Perfect categories I*, pp. 338–339, before Lemma 7.

The bundled multiplication and the ring-law proofs follow Mathlib's direct sum ring
`Mathlib.Algebra.DirectSum.Ring`: multiplication is an additive extension of a bilinear map on
the summands, associativity is the equality `AddMonoidHom.mulLeft₃ = AddMonoidHom.mulRight₃`
checked on single entries, and `CategoryAlgebra.lift` follows `DirectSum.toSemiring`.

## Main declarations

* `TauCeti.CategoryAlgebra`: the finitely supported morphism matrices of a preadditive category.
* `TauCeti.CategoryAlgebra.mul_apply_eq_sum_row_support`: the entrywise product formula over a
  row support.
* `TauCeti.CategoryAlgebra.lift`: the nonunital ring homomorphism extending additive maps on the
  morphism groups that respect composition.
* `TauCeti.categoryAlgebraSingleObjRingEquiv`: the one-object comparison with the original ring.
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

private noncomputable def mulEntry (p q : C × C) :
    (p.1 ⟶ p.2) →+ (q.1 ⟶ q.2) →+ (Π₀ r : C × C, r.1 ⟶ r.2) := by
  classical
  exact if h : p.2 = q.1 then
    (AddMonoidHom.compr₂ compHom
      (DFinsupp.singleAddHom (fun p : C × C ↦ p.1 ⟶ p.2) (p.1, q.2))).comp
      (rightComp _ (eqToHom h))
  else 0

open Classical in
private noncomputable def mulHom : (Π₀ p : C × C, p.1 ⟶ p.2) →+
    (Π₀ q : C × C, q.1 ⟶ q.2) →+ (Π₀ r : C × C, r.1 ⟶ r.2) :=
  DFinsupp.sumAddHom fun p ↦
    DFinsupp.liftAddHom.toAddMonoidHom.comp (AddMonoidHom.pi (mulEntry p))

@[no_expose]
noncomputable instance : Mul (CategoryAlgebra C) :=
  ⟨fun a b ↦ mulHom a b⟩

private theorem mul_def (a b : CategoryAlgebra C) : a * b = mulHom a b := (rfl)

noncomputable instance : NonUnitalNonAssocRing (CategoryAlgebra C) where
  __ := (inferInstance : AddCommGroup (CategoryAlgebra C))
  __ := (inferInstance : Mul (CategoryAlgebra C))
  zero_mul a := by
    exact (DFunLike.congr_fun (map_zero (mulHom (C := C))) a).trans (AddMonoidHom.zero_apply a)
  mul_zero a := by exact map_zero (mulHom a)
  left_distrib a b c := by exact map_add (mulHom a) b c
  right_distrib a b c := by exact DFunLike.congr_fun (map_add (mulHom (C := C)) a b) c

open Classical in
private theorem single_mul_single_eq (p q : C × C) (f : p.1 ⟶ p.2) (g : q.1 ⟶ q.2) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C) (single p f) (single q g) =
      if h : p.2 = q.1 then
        single (β := fun p : C × C ↦ p.1 ⟶ p.2) (p.1, q.2) (f ≫ eqToHom h ≫ g)
      else 0 := by
  calc
    _ = mulEntry p q f g := by
      rw [mul_def, mulHom, DFinsupp.sumAddHom_single (β := fun p : C × C ↦ p.1 ⟶ p.2)]
      exact DFinsupp.liftAddHom_apply_single (fun q ↦ mulEntry p q f) q g
    _ = _ := by
      unfold mulEntry
      split_ifs
      · exact congrArg (single (β := fun p : C × C ↦ p.1 ⟶ p.2) (p.1, q.2))
          (Category.assoc _ _ _)
      · rfl

open Classical in
/-- Single entries multiply by composing their morphisms at the common object. -/
@[simp]
theorem single_mul_single {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C)
      (single (X, Y) f) (single (Y, Z) g) =
      single (β := fun p : C × C ↦ p.1 ⟶ p.2) (X, Z) (f ≫ g) := by
  rw [single_mul_single_eq]
  simp

open Classical in
/-- Single entries with mismatched middle objects multiply to zero. -/
@[simp]
theorem single_mul_single_of_ne {X Y Z W : C} (h : Y ≠ Z) (f : X ⟶ Y) (g : Z ⟶ W) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C)
      (single (X, Y) f) (single (Z, W) g) = 0 := by
  rw [single_mul_single_eq]
  exact dite_eq_right h

open Classical in
private theorem single_mul_assoc {X Y Z W U V : C} (f : X ⟶ Y) (g : Z ⟶ W) (h : U ⟶ V) :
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

noncomputable instance : NonUnitalRing (CategoryAlgebra C) where
  __ := (inferInstance : NonUnitalNonAssocRing (CategoryAlgebra C))
  mul_assoc := by
    classical
    have heq : AddMonoidHom.mulLeft₃ (R := CategoryAlgebra C) = AddMonoidHom.mulRight₃ := by
      apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
      rintro ⟨X, Y⟩ f
      apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
      rintro ⟨Z, W⟩ g
      apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
      rintro ⟨U, V⟩ h
      exact single_mul_assoc f g h
    exact (AddMonoidHom.mulLeft₃_eq_mulRight₃_iff_associative.mp heq).assoc

section Lift

variable {A : Type*} [NonUnitalNonAssocSemiring A]

open Classical in
/-- The additive extension of a family of additive maps on the morphism groups, as a nonunital
ring homomorphism. The family must send composites to products and multiply noncomposable
morphisms to zero. -/
noncomputable def lift (φ : ∀ p : C × C, (p.1 ⟶ p.2) →+ A)
    (map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      φ (X, Z) (f ≫ g) = φ (X, Y) f * φ (Y, Z) g)
    (mul_eq_zero_of_ne : ∀ {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W),
      Y ≠ Z → φ (X, Y) f * φ (Z, W) g = 0) :
    CategoryAlgebra C →ₙ+* A where
  __ := DFinsupp.liftAddHom (β := fun p : C × C ↦ p.1 ⟶ p.2) φ
  map_mul' := by
    let F : CategoryAlgebra C →+ A := DFinsupp.liftAddHom φ
    refine (AddMonoidHom.map_mul_iff F).mpr ?_
    apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
    rintro ⟨X, Y⟩ f
    apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
    rintro ⟨Z, W⟩ g
    have hF (p : C × C) (h : p.1 ⟶ p.2) : F (single p h) = φ p h :=
      DFinsupp.liftAddHom_apply_single φ p h
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.mul_apply]
    by_cases h : Y = Z
    · subst Z
      rw [single_mul_single, hF, hF, hF, map_comp]
    · rw [single_mul_single_of_ne h, map_zero, hF, hF, mul_eq_zero_of_ne f g h]

open Classical in
/-- `lift` sends a single entry to the value of the given additive map on it. -/
@[simp]
theorem lift_single (φ : ∀ p : C × C, (p.1 ⟶ p.2) →+ A) (map_comp) (mul_eq_zero_of_ne)
    (p : C × C) (f : p.1 ⟶ p.2) :
    lift φ map_comp mul_eq_zero_of_ne (single p f) = φ p f :=
  DFinsupp.liftAddHom_apply_single φ p f

open Classical in
/-- Nonunital ring homomorphisms out of the category algebra are determined by their values on
single entries. -/
theorem nonUnitalRingHom_ext {F G : CategoryAlgebra C →ₙ+* A}
    (h : ∀ (p : C × C) (f : p.1 ⟶ p.2), F (single p f) = G (single p f)) : F = G :=
  NonUnitalRingHom.toAddMonoidHom_injective <|
    DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2) h

end Lift

section Linear

variable {R : Type*} [Semiring R] [Linear R C]

/-- An `R`-linear structure on `C` gives the entrywise `R`-module structure on the category
algebra, for any object type. -/
instance : Module R (CategoryAlgebra C) :=
  inferInstanceAs (Module R (Π₀ p : C × C, (p.1 ⟶ p.2)))

private theorem smul_apply (r : R) (a : CategoryAlgebra C) (p : C × C) : (r • a) p = r • a p :=
  DFinsupp.smul_apply (β := fun p : C × C ↦ p.1 ⟶ p.2) r a p

end Linear

/-- If the objects and all hom types are `w`-small, so is the category algebra. Finite object
types are `w`-small by `Countable.toSmall`, so for finitely many objects `w`-small hom types
suffice. -/
instance [Small.{w} C] [LocallySmall.{w} C] : Small.{w} (CategoryAlgebra C) :=
  inferInstanceAs (Small.{w} (Π₀ p : C × C, (p.1 ⟶ p.2)))

section Finite

variable [Finite C]

open Classical in
private noncomputable def identity : CategoryAlgebra C :=
  letI := Fintype.ofFinite C
  ∑ X : C, single (β := fun p : C × C ↦ p.1 ⟶ p.2) (X, X) (𝟙 X)

open Classical in
private theorem identity_mul_single (p : C × C) (f : p.1 ⟶ p.2) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C)
      identity (single p f) = single p f := by
  classical
  let := Fintype.ofFinite C
  rw [identity, Finset.sum_mul, Finset.sum_eq_single p.1]
  · rcases p with ⟨X, Y⟩
    simp
  · intro X _ h
    exact single_mul_single_of_ne h _ _
  · simp

open Classical in
private theorem single_mul_identity (p : C × C) (f : p.1 ⟶ p.2) :
    HMul.hMul (α := CategoryAlgebra C) (β := CategoryAlgebra C)
      (single p f) identity = single p f := by
  classical
  let := Fintype.ofFinite C
  rw [identity, Finset.mul_sum, Finset.sum_eq_single p.2]
  · rcases p with ⟨X, Y⟩
    simp
  · intro X _ h
    exact single_mul_single_of_ne h.symm _ _
  · simp

@[no_expose]
noncomputable instance : One (CategoryAlgebra C) := ⟨identity⟩

private theorem one_mul' (a : CategoryAlgebra C) : identity * a = a := by
  classical
  have h : AddMonoidHom.mulLeft (identity : CategoryAlgebra C) = AddMonoidHom.id _ :=
    DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2) identity_mul_single
  exact DFunLike.congr_fun h a

private theorem mul_one' (a : CategoryAlgebra C) : a * identity = a := by
  classical
  have h : AddMonoidHom.mulRight (identity : CategoryAlgebra C) = AddMonoidHom.id _ :=
    DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2) single_mul_identity
  exact DFunLike.congr_fun h a

noncomputable instance : Ring (CategoryAlgebra C) where
  __ := (inferInstance : AddCommGroup (CategoryAlgebra C))
  __ := (inferInstance : NonUnitalSemiring (CategoryAlgebra C))
  __ := (inferInstance : One (CategoryAlgebra C))
  one_mul a := by exact one_mul' a
  mul_one a := by exact mul_one' a
  natCast := fun n ↦ n • (1 : CategoryAlgebra C)
  natCast_zero := zero_nsmul _
  natCast_succ := fun n ↦ succ_nsmul _ n
  intCast := fun n ↦ n • (1 : CategoryAlgebra C)
  intCast_ofNat := fun n ↦ natCast_zsmul _ n
  intCast_negSucc := fun n ↦ negSucc_zsmul _ n

end Finite

open Classical in
/-- The unit is the sum of the identity morphisms in the diagonal entries. -/
theorem one_eq_sum_single [Fintype C] :
    (1 : CategoryAlgebra C) = ∑ X : C, (single (X, X) (𝟙 X) : CategoryAlgebra C) := by
  -- The two sums differ only in their chosen enumeration of the finite object type.
  have h : Fintype.ofFinite C = (inferInstance : Fintype C) := Subsingleton.elim _ _
  exact congrArg (fun i : Fintype C ↦
    @Finset.univ C i |>.sum fun X ↦ (single (X, X) (𝟙 X) : CategoryAlgebra C)) h

@[simp]
theorem one_apply_diag [Finite C] (X : C) : (1 : CategoryAlgebra C) (X, X) = 𝟙 X := by
  classical
  let := Fintype.ofFinite C
  rw [one_eq_sum_single]
  calc
    _ = ∑ Y : C, single (β := fun p : C × C ↦ p.1 ⟶ p.2) (Y, Y) (𝟙 Y) (X, X) :=
      DFinsupp.finsetSum_apply (β := fun p : C × C ↦ p.1 ⟶ p.2) _ _ _
    _ = _ := by
      rw [Finset.sum_eq_single X]
      · exact DFinsupp.single_eq_same
      · intro Y _ h
        exact DFinsupp.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e).symm)
      · simp

@[simp]
theorem one_apply_of_ne [Finite C] {X Y : C} (h : X ≠ Y) : (1 : CategoryAlgebra C) (X, Y) = 0 := by
  classical
  let := Fintype.ofFinite C
  rw [one_eq_sum_single]
  calc
    _ = ∑ Z : C, single (β := fun p : C × C ↦ p.1 ⟶ p.2) (Z, Z) (𝟙 Z) (X, Y) :=
      DFinsupp.finsetSum_apply (β := fun p : C × C ↦ p.1 ⟶ p.2) _ _ _
    _ = 0 := Finset.sum_eq_zero fun Z _ ↦ DFinsupp.single_eq_of_ne
      (fun e ↦ h ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm))

open Classical in
/-- The diagonal identity entries are a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_single_id [Fintype C] :
    CompleteOrthogonalIdempotents (R := CategoryAlgebra C) (fun X : C ↦ single (X, X) (𝟙 X)) :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨fun _ _ h ↦ single_mul_single_of_ne h _ _, one_eq_sum_single.symm⟩

open Classical in
/-- Left multiplication by a single entry composes it with the row of `b` at its target. -/
theorem single_mul_apply {X Z U V : C} (f : U ⟶ V) (b : CategoryAlgebra C) :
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
    -- Read the category-algebra entries as `DFinsupp` entries, where the `single` lemmas apply.
    change single (β := fun p : C × C ↦ p.1 ⟶ p.2) (U, T) (f ≫ g) (X, Z) =
      single (β := fun p : C × C ↦ p.1 ⟶ p.2) (U, V) f (X, V) ≫
        single (β := fun p : C × C ↦ p.1 ⟶ p.2) (V, T) g (V, Z)
    obtain rfl | hx := eq_or_ne U X <;> obtain rfl | hz := eq_or_ne T Z <;> simp [*]
  · rw [single_mul_single_of_ne h, DFinsupp.zero_apply,
      DFinsupp.single_eq_of_ne (i := (W, T)) (fun e ↦ h (congrArg Prod.fst e)), comp_zero]

open Classical in
/-- A single entry from `X` multiplies the row of `b` at its target into row `X`. -/
@[simp]
theorem single_mul_apply_same {X Y Z : C} (f : X ⟶ Y) (b : CategoryAlgebra C) :
    (HMul.hMul (α := CategoryAlgebra C) (single (X, Y) f) b) (X, Z) = f ≫ b (Y, Z) := by
  rw [single_mul_apply, DFinsupp.single_eq_same]

open Classical in
/-- Left multiplication by a single entry from `U` vanishes outside row `U`. -/
@[simp]
theorem single_mul_apply_of_ne {X Z U V : C} (h : U ≠ X) (f : U ⟶ V) (b : CategoryAlgebra C) :
    (HMul.hMul (α := CategoryAlgebra C) (single (U, V) f) b) (X, Z) = 0 := by
  rw [single_mul_apply, DFinsupp.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e).symm),
    zero_comp]

open Classical in
/-- Each product entry sums composites over the support of the corresponding row of `a`. -/
theorem mul_apply_eq_sum_row_support (a b : CategoryAlgebra C) (X Z : C) :
    (a * b) (X, Z) = ∑ Y ∈ (DFinsupp.comapDomain (β := fun p : C × C ↦ p.1 ⟶ p.2)
      (Prod.mk X) (Prod.mk_right_injective X) a).support, a (X, Y) ≫ b (Y, Z) := by
  let rowHom : CategoryAlgebra C →+ Π₀ Y : C, X ⟶ Y :=
    { toFun := DFinsupp.comapDomain (Prod.mk X) (Prod.mk_right_injective X)
      map_zero' := DFinsupp.comapDomain_zero _ _
      map_add' := DFinsupp.comapDomain_add _ _ }
  let sumComp := DFinsupp.sumAddHom fun Y ↦ rightComp X (b (Y, Z))
  let product := (DFinsupp.evalAddMonoidHom (β := fun p : C × C ↦ p.1 ⟶ p.2) (X, Z)).comp
    (AddMonoidHom.mulRight b)
  have hrowHom (c : CategoryAlgebra C) :
      rowHom c = DFinsupp.comapDomain (Prod.mk X) (Prod.mk_right_injective X) c := rfl
  have hproduct (c : CategoryAlgebra C) : product c = (c * b) (X, Z) := rfl
  have hrightComp (Y : C) (f : X ⟶ Y) : rightComp X (b (Y, Z)) f = f ≫ b (Y, Z) := rfl
  have h : product = sumComp.comp rowHom := by
    apply DFinsupp.addHom_ext (β := fun p : C × C ↦ p.1 ⟶ p.2)
    rintro ⟨U, V⟩ f
    rw [hproduct, AddMonoidHom.comp_apply, hrowHom, single_mul_apply]
    by_cases h : X = U
    · subst U
      rw [DFinsupp.single_eq_same, DFinsupp.comapDomain_single, DFinsupp.sumAddHom_single,
        hrightComp]
    · have hrow : DFinsupp.comapDomain (Prod.mk X) (Prod.mk_right_injective X)
          (single (β := fun p : C × C ↦ p.1 ⟶ p.2) (U, V) f) = 0 := by
        ext Y
        rw [DFinsupp.comapDomain_apply, DFinsupp.zero_apply]
        exact DFinsupp.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e))
      rw [hrow, map_zero, DFinsupp.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e)), zero_comp]
  rw [← hproduct, h, AddMonoidHom.comp_apply, hrowHom, DFinsupp.sumAddHom_apply]
  rfl

open Classical in
/-- Right multiplication by a single entry composes the column of `a` at its source with it. -/
theorem mul_single_apply {X Z U V : C} (a : CategoryAlgebra C) (g : U ⟶ V) :
    (HMul.hMul (β := CategoryAlgebra C) a (single (U, V) g)) (X, Z) =
      a (X, U) ≫ single (β := fun p : C × C ↦ p.1 ⟶ p.2) (U, V) g (U, Z) := by
  rw [mul_apply_eq_sum_row_support, Finset.sum_eq_single U]
  · intro Y _ hY
    rw [DFinsupp.single_eq_of_ne (fun e ↦ hY (congrArg Prod.fst e)), comp_zero]
  · intro hU
    rw [DFinsupp.notMem_support_iff, DFinsupp.comapDomain_apply] at hU
    rw [hU, zero_comp]

open Classical in
/-- A single entry into `Z` multiplies the column of `a` at its source into column `Z`. -/
@[simp]
theorem mul_single_apply_same {X Y Z : C} (a : CategoryAlgebra C) (g : Y ⟶ Z) :
    (HMul.hMul (β := CategoryAlgebra C) a (single (Y, Z) g)) (X, Z) = a (X, Y) ≫ g := by
  rw [mul_single_apply, DFinsupp.single_eq_same]

open Classical in
/-- Right multiplication by a single entry into `V` vanishes outside column `V`. -/
@[simp]
theorem mul_single_apply_of_ne {X Z U V : C} (h : V ≠ Z) (a : CategoryAlgebra C) (g : U ⟶ V) :
    (HMul.hMul (β := CategoryAlgebra C) a (single (U, V) g)) (X, Z) = 0 := by
  rw [mul_single_apply, DFinsupp.single_eq_of_ne (fun e ↦ h (congrArg Prod.snd e).symm),
    comp_zero]

/-- Each product entry is the sum of the composites through the intermediate objects. -/
theorem mul_apply [Fintype C] (a b : CategoryAlgebra C) (X Z : C) :
    (a * b) (X, Z) = ∑ Y : C, a (X, Y) ≫ b (Y, Z) := by
  classical
  rw [mul_apply_eq_sum_row_support]
  exact DFinsupp.sum_eq_sum_fintype
    (DFinsupp.comapDomain (β := fun p : C × C ↦ p.1 ⟶ p.2)
      (Prod.mk X) (Prod.mk_right_injective X) a)
    (f := fun Y f ↦ f ≫ b (Y, Z)) (fun _ ↦ zero_comp)

section Linear

variable {R : Type*} [Semiring R] [Linear R C]

/-- Scalars pass from the left factor of a product, by linearity of composition in its first
argument. -/
instance : IsScalarTower R (CategoryAlgebra C) (CategoryAlgebra C) where
  smul_assoc r a b := by
    classical
    rw [smul_eq_mul, smul_eq_mul]
    apply DFunLike.ext
    rintro ⟨X, Z⟩
    rw [smul_apply, mul_apply_eq_sum_row_support, mul_apply_eq_sum_row_support, Finset.smul_sum]
    -- The row of `r • a` is supported inside the row of `a`; the extra terms vanish.
    have hsub : (DFinsupp.comapDomain (β := fun p : C × C ↦ p.1 ⟶ p.2)
          (Prod.mk X) (Prod.mk_right_injective X) (r • a)).support ⊆
        (DFinsupp.comapDomain (β := fun p : C × C ↦ p.1 ⟶ p.2)
          (Prod.mk X) (Prod.mk_right_injective X) a).support := by
      intro Y hY
      rw [DFinsupp.mem_support_iff, DFinsupp.comapDomain_apply] at hY ⊢
      exact fun h ↦ hY (by rw [smul_apply, h, smul_zero])
    rw [Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun Y _ ↦ by rw [smul_apply, Linear.smul_comp]
    · intro Y _ hY
      rw [DFinsupp.notMem_support_iff, DFinsupp.comapDomain_apply] at hY
      rw [hY, zero_comp]

/-- Scalars pass into the right factor of a product, by linearity of composition in its second
argument. -/
instance : SMulCommClass R (CategoryAlgebra C) (CategoryAlgebra C) where
  smul_comm r a b := by
    classical
    rw [smul_eq_mul, smul_eq_mul]
    apply DFunLike.ext
    rintro ⟨X, Z⟩
    rw [smul_apply, mul_apply_eq_sum_row_support, mul_apply_eq_sum_row_support, Finset.smul_sum]
    exact Finset.sum_congr rfl fun Y _ ↦ by rw [smul_apply, Linear.comp_smul]

end Linear

section Algebra

variable [Finite C] (R : Type*) [CommSemiring R] [Linear R C]

/-- The entrywise scalar action makes the finite-object category ring an algebra. -/
noncomputable instance : Algebra R (CategoryAlgebra C) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

@[simp]
theorem algebraMap_apply_diag (r : R) (X : C) :
    (algebraMap R (CategoryAlgebra C) r) (X, X) = r • 𝟙 X := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_diag]

@[simp]
theorem algebraMap_apply_of_ne (r : R) {X Y : C} (h : X ≠ Y) :
    (algebraMap R (CategoryAlgebra C) r) (X, Y) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_of_ne h, smul_zero]

end Algebra

@[simp]
theorem intCast_apply_diag [Finite C] (n : ℤ) (X : C) :
    (n : CategoryAlgebra C) (X, X) = n • 𝟙 X := by
  simpa only [eq_intCast] using algebraMap_apply_diag ℤ n X

@[simp]
theorem intCast_apply_of_ne [Finite C] (n : ℤ) {X Y : C} (h : X ≠ Y) :
    (n : CategoryAlgebra C) (X, Y) = 0 := by
  simpa only [eq_intCast] using algebraMap_apply_of_ne ℤ n h

end CategoryAlgebra

/-- The additive part of `categoryAlgebraSingleObjRingEquiv`. -/
private noncomputable def singleObjAddEquiv (A : Type u) [Ring A] :
    CategoryAlgebra (SingleObj Aᵐᵒᵖ) ≃+ A :=
  letI : Unique (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ) :=
    uniqueOfSubsingleton (SingleObj.star Aᵐᵒᵖ, SingleObj.star Aᵐᵒᵖ)
  (DirectSum.id Aᵐᵒᵖ (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ)).trans MulOpposite.opAddEquiv.symm

private theorem singleObjAddEquiv_apply (A : Type u) [Ring A]
    (a : CategoryAlgebra (SingleObj Aᵐᵒᵖ)) :
    singleObjAddEquiv A a = MulOpposite.unop (a (SingleObj.star _, SingleObj.star _)) :=
  letI : Unique (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ) :=
    uniqueOfSubsingleton (SingleObj.star Aᵐᵒᵖ, SingleObj.star Aᵐᵒᵖ)
  congrArg MulOpposite.unop
    (DirectSum.id_apply (M := Aᵐᵒᵖ) (ι := SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ) a)

/-- Evaluation at the unique entry followed by `MulOpposite.unop` identifies the category algebra
of `SingleObj Aᵐᵒᵖ` with `A`. Diagrammatic composition reverses the multiplication in `Aᵐᵒᵖ`, so
this composite is multiplicative. -/
noncomputable def categoryAlgebraSingleObjRingEquiv (A : Type u) [Ring A] :
    CategoryAlgebra (SingleObj Aᵐᵒᵖ) ≃+* A :=
  AddEquiv.toRingEquiv (singleObjAddEquiv A) fun a b ↦ by
    rw [singleObjAddEquiv_apply, singleObjAddEquiv_apply, singleObjAddEquiv_apply,
      CategoryAlgebra.mul_apply, Fintype.sum_subsingleton _ (SingleObj.star _),
      SingleObj.comp_as_mul, MulOpposite.unop_mul]

@[simp]
theorem categoryAlgebraSingleObjRingEquiv_apply (A : Type u) [Ring A]
    (a : CategoryAlgebra (SingleObj Aᵐᵒᵖ)) :
    categoryAlgebraSingleObjRingEquiv A a =
      MulOpposite.unop (a (SingleObj.star _, SingleObj.star _)) :=
  singleObjAddEquiv_apply A a

open Classical in
@[simp]
theorem categoryAlgebraSingleObjRingEquiv_symm_apply (A : Type u) [Ring A] (a : A) :
    (categoryAlgebraSingleObjRingEquiv A).symm a =
      DFinsupp.single (β := fun _ : SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ ↦ Aᵐᵒᵖ)
        (SingleObj.star _, SingleObj.star _) (MulOpposite.op a) :=
  letI : Unique (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ) :=
    uniqueOfSubsingleton (SingleObj.star Aᵐᵒᵖ, SingleObj.star Aᵐᵒᵖ)
  calc (categoryAlgebraSingleObjRingEquiv A).symm a
      = (DirectSum.id Aᵐᵒᵖ (SingleObj Aᵐᵒᵖ × SingleObj Aᵐᵒᵖ)).symm (MulOpposite.op a) := rfl
    _ = _ := by
      -- `DirectSum.of` is `DFinsupp.single` up to the choice of decidable equality.
      rw [DirectSum.id_symm_apply, DirectSum.of, DFinsupp.singleAddHom_apply]
      congr
      exact Subsingleton.elim _ _

end TauCeti
