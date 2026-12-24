/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.CategoryTheory.Comma.Reflection.Indecomposable
import TauCeti.Algebra.Category.FGModuleCat.DivisionRing
import TauCeti.Algebra.Category.FGModuleCat.Zero

/-!
# The vertex summand over a division ring

For a nonzero linear map `g`, take a vector with nonzero image. A linear
functional taking value one on that image exhibits the identity of the
regular module as a composite through `g`. Thus in a comma category over
finite-dimensional spaces, one can test for a vertex summand using just
the one-dimensional space. For an additive functor from an additive category these
vertex retracts split off as direct summands. For indecomposable objects the only exception
to preservation of indecomposability is the corresponding vertex simple.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

open CategoryTheory Limits

universe u v w z

namespace CategoryTheory.Comma

variable {D : Type u} [Ring D] {E : Type v} [Ring E] {T : Type*} [Category* T]
    {L : FGModuleCat.{w} D ⥤ T} {R : FGModuleCat.{z} E ⥤ T}

/-- Dimensions of the left and right components, in this order, as an integral vector. -/
noncomputable def dimensionVector (X : Comma L R) : ℤ × ℤ :=
  (Module.finrank D X.left, Module.finrank E X.right)

@[simp]
theorem dimensionVector_fst (X : Comma L R) :
    X.dimensionVector.1 = Module.finrank D X.left := (rfl)

@[simp]
theorem dimensionVector_snd (X : Comma L R) :
    X.dimensionVector.2 = Module.finrank E X.right := (rfl)

/-- The dimension vector is constant on isomorphism classes. -/
theorem dimensionVector_eq_of_iso {X Y : Comma L R} (e : X ≅ Y) :
    X.dimensionVector = Y.dimensionVector := by
  have hl := (FGModuleCat.isoToLinearEquiv ((Comma.fst L R).mapIso e)).finrank_eq
  have hr := (FGModuleCat.isoToLinearEquiv ((Comma.snd L R).mapIso e)).finrank_eq
  exact Prod.ext (congrArg Nat.cast hl) (congrArg Nat.cast hr)

end CategoryTheory.Comma

namespace FGModuleCat

variable {D : Type u} [DivisionRing D]

section

variable {A : Type*} [Category* A] [HasZeroObject A] [HasZeroMorphisms A]
  (F : A ⥤ FGModuleCat.{u} D) [F.PreservesZeroMorphisms]

/-- Surjectivity of the incoming map excludes precisely a one-dimensional sink retract. -/
theorem epi_iff_not_retract_atSink (X : Comma F (𝟭 _)) :
    Epi X.hom ↔ ¬ Nonempty (Retract (Comma.atSink F (of D D)) X) :=
  Comma.epi_iff_not_retract_atSink F X (of D D)
    (isZero_iff_subsingleton.not.mpr (not_subsingleton D)) exists_comp_eq_id_of_ne_zero

/-- Injectivity of the outgoing map excludes precisely a one-dimensional source retract. -/
theorem mono_iff_not_retract_atSource (X : Comma (𝟭 _) F) :
    Mono X.hom ↔ ¬ Nonempty (Retract (Comma.atSource F (of D D)) X) := by
  refine Comma.mono_iff_not_retract_atSource F X (of D D)
    (isZero_iff_subsingleton.not.mpr (not_subsingleton D)) ?_
  intro Y Z g hg
  obtain ⟨i, p, hip⟩ := exists_comp_eq_id_of_ne_zero g hg
  exact ⟨p, i, (Category.assoc _ _ _).trans hip⟩

end

variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A] [HasBinaryProducts A]
  (F : A ⥤ FGModuleCat.{u} D) [F.Additive]

/-- For an indecomposable object, only the sink simple fails the epimorphism test. -/
theorem epi_iff_not_iso_atSink {X : Comma F (𝟭 _)}
    (hX : Indecomposable X) :
    Epi X.hom ↔ ¬ Nonempty (X ≅ Comma.atSink F (of D D)) :=
  Comma.epi_iff_not_iso_atSink F (of D D)
    (isZero_iff_subsingleton.not.mpr (not_subsingleton D)) exists_comp_eq_id_of_ne_zero hX

/-- For an indecomposable object, only the source simple fails the monomorphism test. -/
theorem mono_iff_not_iso_atSource {X : Comma (𝟭 _) F}
    (hX : Indecomposable X) :
    Mono X.hom ↔ ¬ Nonempty (X ≅ Comma.atSource F (of D D)) :=
  Comma.mono_iff_not_iso_atSource F (of D D)
    (isZero_iff_subsingleton.not.mpr (not_subsingleton D)) exists_comp_eq_id_of_ne_zero hX

open CategoryTheory.Comma

/-- Kernel reflection preserves an indecomposable object precisely off the sink simple. -/
theorem indecomposable_kernelFunctor_obj_iff {X : Comma F (𝟭 _)} (hX : Indecomposable X) :
    Indecomposable ((kernelFunctor F).obj X) ↔ ¬ Nonempty (X ≅ atSink F (of D D)) :=
  Comma.indecomposable_kernelFunctor_obj_iff F (of D D)
    (isZero_iff_subsingleton.not.mpr (not_subsingleton D)) exists_comp_eq_id_of_ne_zero hX

/-- Cokernel reflection preserves an indecomposable object precisely off the source simple. -/
theorem indecomposable_cokernelFunctor_obj_iff {X : Comma (𝟭 _) F} (hX : Indecomposable X) :
    Indecomposable ((cokernelFunctor F).obj X) ↔ ¬ Nonempty (X ≅ atSource F (of D D)) :=
  Comma.indecomposable_cokernelFunctor_obj_iff F (of D D)
    (isZero_iff_subsingleton.not.mpr (not_subsingleton D)) exists_comp_eq_id_of_ne_zero hX

end FGModuleCat
