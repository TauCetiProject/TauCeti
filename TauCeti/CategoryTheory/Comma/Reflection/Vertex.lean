/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Comma.Reflection
public import TauCeti.CategoryTheory.Preadditive.Comma

/-!
# Objects supported at the reflected vertex

The obstruction to surjectivity of the incoming map is a summand supported
at the sink. Dually, a summand at the source obstructs injectivity.
The converse uses a nonzero object whose identity factors through each
nonzero morphism, as for a line in a category of vector spaces.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Comma

open Limits ZeroObject

variable {A B : Type*} [Category A] [Category B]

section

variable [HasZeroMorphisms A] [HasZeroMorphisms B]

variable (F : A ⥤ B) [F.PreservesZeroMorphisms]

/-- Kernel reflection kills exactly the objects concentrated at the sink. -/
@[simp]
theorem isZero_kernelFunctor_obj_iff [HasKernels B] (X : Comma F (𝟭 B)) :
    IsZero ((kernelFunctor F).obj X) ↔ IsZero X.left :=
  (isZero_iff _).trans ⟨And.right, fun h ↦
    ⟨IsZero.of_mono_eq_zero (kernel.ι X.hom) ((F.map_isZero h).eq_of_tgt _ _), h⟩⟩

/-- Cokernel reflection kills exactly the objects concentrated at the source. -/
@[simp]
theorem isZero_cokernelFunctor_obj_iff [HasCokernels B] (X : Comma (𝟭 B) F) :
    IsZero ((cokernelFunctor F).obj X) ↔ IsZero X.right :=
  (isZero_iff _).trans ⟨And.left, fun h ↦
    ⟨h, IsZero.of_epi_eq_zero (cokernel.π X.hom) ((F.map_isZero h).eq_of_src _ _)⟩⟩

end

variable (F : A ⥤ B) [HasZeroObject A]

section

variable [HasZeroMorphisms B]

/-- An object supported at the sink, with value `U`. -/
@[to_dual (attr := simps, implicit_reducible) atSource
/-- An object supported at the source, with value `U`. -/]
def atSink (U : B) : Comma F (𝟭 B) := ⟨0, U, 0⟩

end

variable [HasZeroMorphisms A] [Preadditive B] [F.PreservesZeroMorphisms]

/-- If the identity of a nonzero object `U` factors through every nonzero map in `B`,
a map out of `F.obj a` is epic precisely when the object it defines has no summand
supported at the sink with value `U`. -/
@[to_dual mono_iff_not_retract_atSource
/-- If the identity of a nonzero object `U` factors through every nonzero map in `B`,
a map into `F.obj a` is monic precisely when the object it defines has no summand
supported at the source with value `U`. -/]
theorem epi_iff_not_retract_atSink (X : Comma F (𝟭 B)) (U : B) (hU : ¬ IsZero U)
    (h : ∀ {Y Z : B} (g : Y ⟶ Z), g ≠ 0 → ∃ (i : U ⟶ Y) (p : Z ⟶ U), i ≫ g ≫ p = 𝟙 U) :
    Epi X.hom ↔ ¬ Nonempty (Retract (atSink F U) X) := by
  constructor
  · rintro he ⟨r⟩
    have hw : r.r.right = 0 := (Preadditive.epi_iff_cancel_zero _).mp he _ _ (by
      simpa using r.r.w.symm)
    apply hU
    rw [IsZero.iff_id_eq_zero]
    have hi : r.i.right ≫ r.r.right = 𝟙 U := congrArg CommaMorphism.right r.retract
    rw [← hi, hw, comp_zero]
  · intro hn
    refine Preadditive.epi_of_cancel_zero _ fun g hg ↦ ?_
    by_contra hne
    obtain ⟨i, p, hip⟩ := h g hne
    apply hn
    refine ⟨⟨⟨0, i, by simp⟩, ⟨0, g ≫ p, by simp [← Category.assoc, hg]⟩, ?_⟩⟩
    exact hom_ext _ _ (by simp) hip

end CategoryTheory.Comma
