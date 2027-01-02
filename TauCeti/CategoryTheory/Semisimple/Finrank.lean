/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.Linear.Biproduct
public import TauCeti.CategoryTheory.Semisimple.Multiplicity
import Mathlib.CategoryTheory.Linear.Yoneda
import TauCeti.Algebra.Category.ModuleCat.Biproducts

/-!
# Ranks of modules attached to a finite semisimple category

Let `R` be a ring with the strong rank condition, for example a nontrivial commutative ring or a
division ring, and `F` an additive functor from a finite semisimple category to `R`-modules whose
values on the simple objects are finite free. A decomposition of `X` into simple objects decomposes
`F.obj X`, so the rank of `F.obj X` is the sum of the ranks on the simple classes, counted with the
multiplicities of `X`
(`CategoryTheory.Functor.finrank_obj_eq_sum`). For an additive functor `F` to an `R`-linear category
and an object `S` of this category, the same holds for the modules `S ⟶ F.obj X`, if they are finite
free for simple `X` (`CategoryTheory.Functor.finrank_hom_obj_eq_sum`).

Over an algebraically closed field, Schur's lemma identifies the multiplicity of a simple object
in a finite semisimple category with the dimension of the corresponding Hom space. Both
orientations are recorded: morphisms from the simple object and morphisms to it have the same
dimension, equal to its decomposition multiplicity.

For this, algebraic closedness and finite dimensionality are essential. Over a nonsplit
field, the endomorphism division algebra of a simple object can have dimension greater than one,
so the dimension of its Hom space need not equal its decomposition multiplicity.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

open TauCeti

section Simple

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [HasZeroMorphisms C] (F : C ⥤ ModuleCat R)
  (S : C) [Simple S]

/-- The value of a functor to modules on a simple object has the rank of its value on the chosen
representative of the simple class. -/
theorem finrank_obj_classOf_repr :
    Module.finrank R (F.obj (SimpleClasses.classOf S).repr) = Module.finrank R (F.obj S) :=
  (F.mapIso (SimpleClasses.classOfReprIso S)).toLinearEquiv.finrank_eq

/-- The value of a functor to modules on a simple object is free, if its value on the chosen
representative of the simple class is. -/
theorem free_obj_of_simple [Module.Free R (F.obj (SimpleClasses.classOf S).repr)] :
    Module.Free R (F.obj S) :=
  .of_equiv (F.mapIso (SimpleClasses.classOfReprIso S)).toLinearEquiv

/-- The value of a functor to modules on a simple object is finitely generated, if its value on the
chosen representative of the simple class is. -/
theorem finite_obj_of_simple [Module.Finite R (F.obj (SimpleClasses.classOf S).repr)] :
    Module.Finite R (F.obj S) :=
  .equiv (F.mapIso (SimpleClasses.classOfReprIso S)).toLinearEquiv

end Simple

section Module

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type*} [Ring R] [StrongRankCondition R] {C : Type*} [Category* C] [Abelian C]
  [IsFiniteSemisimpleCategory C] (F : C ⥤ ModuleCat R) [F.Additive]
  [∀ S : SimpleClasses C, Module.Free R (F.obj S.repr)]
  [∀ S : SimpleClasses C, Module.Finite R (F.obj S.repr)]

/-- The rank of the value at `X` of an additive functor from a finite semisimple category to modules
over a ring with the strong rank condition is the sum, over the simple classes `S`, of the
multiplicity of `S` in `X` times the rank of the value at `S`, if the values at the simple objects
are finite free. -/
theorem finrank_obj_eq_sum (X : C) :
    Module.finrank R (F.obj X) =
      (simpleMultiplicities X).sum fun S n ↦ n * Module.finrank R (F.obj S.repr) := by
  obtain ⟨ι, _, f, _, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp
    (IsFiniteSemisimpleCategory.isSemisimpleObject X)
  have (i : ι) := F.free_obj_of_simple (f i)
  have (i : ι) := F.finite_obj_of_simple (f i)
  rw [(F.mapIso e).toLinearEquiv.finrank_eq, (F.mapBiproductLinearEquiv f).finrank_eq,
    Module.finrank_pi_fintype,
    simpleMultiplicities_eq_of_iso_biproduct f e,
    ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [F.finrank_obj_classOf_repr]

end Module

section Hom

variable (R : Type*) [Ring R] [StrongRankCondition R] {C : Type*} [Category* C] [Abelian C]
  [IsFiniteSemisimpleCategory C] {D : Type*} [Category* D] [Preadditive D]
  [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Additive] (S : D)
  [∀ T : SimpleClasses C, Module.Free R (S ⟶ F.obj T.repr)]
  [∀ T : SimpleClasses C, Module.Finite R (S ⟶ F.obj T.repr)]

/-- Let `F` be an additive functor from a finite semisimple category to an `R`-linear category, for
a ring `R` with the strong rank condition, such that `S ⟶ F.obj T` is finite free for each simple
`T`. The rank of `S ⟶ F.obj X` is the sum, over the simple classes `T`, of the multiplicity of `T`
in `X` times the rank of `S ⟶ F.obj T`. -/
theorem finrank_hom_obj_eq_sum (X : C) :
    Module.finrank R (S ⟶ F.obj X) =
      (simpleMultiplicities X).sum fun T n ↦ n * Module.finrank R (S ⟶ F.obj T.repr) := by
  -- The value of `F ⋙ (linearCoyoneda R D).obj (.op S)` at `X` is by definition `S ⟶ F.obj X`.
  have (T : SimpleClasses C) :
      Module.Free R ((F ⋙ (linearCoyoneda R D).obj (.op S)).obj T.repr) :=
    inferInstanceAs (Module.Free R (S ⟶ F.obj T.repr))
  have (T : SimpleClasses C) :
      Module.Finite R ((F ⋙ (linearCoyoneda R D).obj (.op S)).obj T.repr) :=
    inferInstanceAs (Module.Finite R (S ⟶ F.obj T.repr))
  simpa using (F ⋙ (linearCoyoneda R D).obj (.op S)).finrank_obj_eq_sum X

end Hom

end CategoryTheory.Functor

namespace TauCeti

universe v u w

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The dimension of the morphisms from a simple object to an object is the multiplicity of that
simple object in the target. -/
@[simp]
theorem finrank_hom_simple_eq_simpleMultiplicities (S X : C) [Simple S] :
    Module.finrank k (S ⟶ X) = simpleMultiplicities X (SimpleClasses.classOf S) := by
  have h : Module.finrank k (S ⟶ X) =
      (simpleMultiplicities X).sum fun T n ↦ n * Module.finrank k (S ⟶ T.repr) :=
    (𝟭 C).finrank_hom_obj_eq_sum k S X
  rw [h, Finsupp.sum_eq_single (SimpleClasses.classOf S)]
  · rw [(finrank_hom_simple_simple_eq_one_iff k S _).2 ⟨(SimpleClasses.classOfReprIso S).symm⟩,
      mul_one]
  · intro T _ hT
    rw [(finrank_hom_simple_simple_eq_zero_iff k S _).2, mul_zero]
    exact ⟨fun e ↦ hT (by
      rw [(SimpleClasses.classOf_eq_iff_nonempty_iso S T.repr).2 ⟨e⟩, SimpleClasses.classOf_repr])⟩
  · exact fun _ ↦ zero_mul _

/-- The dimension of the morphisms from an object to a simple object is the multiplicity of that
simple object in the source. -/
@[simp]
theorem finrank_homTo_simple_eq_simpleMultiplicities (X S : C) [Simple S] :
    Module.finrank k (X ⟶ S) = simpleMultiplicities X (SimpleClasses.classOf S) := by
  classical
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp
    (IsFiniteSemisimpleCategory.isSemisimpleObject X)
  let := hι
  let := hf
  let := hbf
  rw [simpleMultiplicities_apply_classOf_eq_sum f e S,
    (CategoryTheory.Linear.homCongr k e (Iso.refl S)).finrank_eq,
    finrank_hom_biproduct]
  simp_rw [CategoryTheory.finrank_hom_simple_simple]
  simp only [Iso.nonempty_iso_symm]

end TauCeti
