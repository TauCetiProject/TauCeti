/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import TauCeti.CategoryTheory.Comma.Reflection.Basic
public import TauCeti.CategoryTheory.Preadditive.Comma
import TauCeti.CategoryTheory.Preadditive.Indecomposable.Split

/-!
# Objects supported at the reflected vertex

Let `F : A ⥤ B` preserve zero morphisms, with `A` pointed and `B` preadditive.
Suppose the identity of a nonzero object `U` factors through every nonzero morphism
in `B`. An incoming map is an epimorphism exactly when the object supported at the
sink with value `U` is not a retract. Dually, an outgoing map is a monomorphism
exactly when the corresponding source object is not a retract.

For an additive functor between additive categories, the retract test on an
indecomposable object becomes an isomorphism test if the target has kernels in
the sink case or cokernels in the source case.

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

section

variable [HasZeroMorphisms A] [Preadditive B] [F.PreservesZeroMorphisms]

/-- If the identity of a nonzero object `U` factors through every nonzero map in `B`,
the incoming map of `X` is epic precisely when `atSink F U` is not a retract of `X`. -/
@[to_dual mono_iff_not_retract_atSource
/-- If the identity of a nonzero object `U` factors through every nonzero map in `B`,
the outgoing map of `X` is monic precisely when `atSource F U` is not a retract of `X`. -/]
theorem epi_iff_not_retract_atSink (X : Comma F (𝟭 B)) (U : B) (hU : ¬ IsZero U)
    (h : ∀ {Y Z : B} (g : Y ⟶ Z), g ≠ 0 → ∃ (i : U ⟶ Y) (p : Z ⟶ U), i ≫ g ≫ p = 𝟙 U) :
    Epi X.hom ↔ ¬ Nonempty (Retract (atSink F U) X) := by
  constructor
  · rintro he ⟨r⟩
    have hw : r.r.right = 0 := (Preadditive.epi_iff_cancel_zero _).mp he _ _ (by
      simpa using r.r.w.symm)
    exact hU ((IsZero.iff_isSplitEpi_eq_zero (r.map (snd F (𝟭 B))).r).mpr hw)
  · intro hn
    refine Preadditive.epi_of_cancel_zero _ fun g hg ↦ ?_
    by_contra hne
    obtain ⟨i, p, hip⟩ := h g hne
    apply hn
    refine ⟨⟨⟨0, i, by simp⟩, ⟨0, g ≫ p, by simp [← Category.assoc, hg]⟩, ?_⟩⟩
    exact hom_ext _ _ (by simp) hip

end

variable [Preadditive A] [Preadditive B] [F.Additive] [HasBinaryProducts A]
  [HasBinaryProducts B] (U : B) (hU : ¬ IsZero U)
  (h : ∀ {Y Z : B} (g : Y ⟶ Z), g ≠ 0 → ∃ (i : U ⟶ Y) (p : Z ⟶ U), i ≫ g ≫ p = 𝟙 U)

include hU h

/-- For an indecomposable object, the incoming map fails to be epic exactly at `atSink F U`. -/
theorem epi_iff_not_iso_atSink [HasKernels B] {X : Comma F (𝟭 B)}
    (hX : Indecomposable X) :
    Epi X.hom ↔ ¬ Nonempty (X ≅ atSink F U) := by
  rw [epi_iff_not_retract_atSink F X U hU h]
  have : HasEqualizers B := Preadditive.hasEqualizers_of_hasKernels
  refine not_congr ⟨?_, fun ⟨e⟩ ↦ ⟨Retract.ofIso e.symm⟩⟩
  rintro ⟨r⟩
  have : HasLimit (parallelPair r.r 0 ⋙ Comma.fst F (𝟭 _)) := by
    refine @hasLimit_of_iso _ _ _ _ _ _ ?_ (diagramIsoParallelPair _).symm
    -- The projected parallel pair ends at zero, so both arrows are equal.
    change HasEqualizer r.r.left 0
    rw [(isZero_zero A).eq_of_tgt r.r.left 0]
    infer_instance
  have := hX.isIso_of_isSplitEpi r.r fun hz ↦
    hU ((isZero_iff _).mp hz).2
  exact ⟨asIso r.r⟩

/-- For an indecomposable object, the outgoing map fails to be monic exactly at `atSource F U`. -/
theorem mono_iff_not_iso_atSource [HasCokernels B] {X : Comma (𝟭 B) F}
    (hX : Indecomposable X) :
    Mono X.hom ↔ ¬ Nonempty (X ≅ atSource F U) := by
  rw [mono_iff_not_retract_atSource F X U hU (by
    intro Y Z g hg
    obtain ⟨i, p, hip⟩ := h g hg
    exact ⟨p, i, (Category.assoc _ _ _).trans hip⟩)]
  have : HasCoequalizers B := Preadditive.hasCoequalizers_of_hasCokernels
  refine not_congr ⟨?_, fun ⟨e⟩ ↦ ⟨Retract.ofIso e.symm⟩⟩
  rintro ⟨r⟩
  have : HasColimit (parallelPair r.i 0 ⋙ Comma.snd (𝟭 _) F) := by
    refine @hasColimit_of_iso _ _ _ _ _ _ ?_ (diagramIsoParallelPair _)
    -- The projected parallel pair starts at zero, so both arrows are equal.
    change HasCoequalizer r.i.right 0
    rw [(isZero_zero A).eq_of_src r.i.right 0]
    infer_instance
  have := hX.isIso_of_isSplitMono r.i fun hz ↦
    hU ((isZero_iff _).mp hz).1
  exact ⟨(asIso r.i).symm⟩

end CategoryTheory.Comma
