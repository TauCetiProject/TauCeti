/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Functor
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The exact structure created by a functor

Let `U : A ⥤ C` be an additive functor and `E` an exact structure on `C`. If `U` creates kernels,
cokernels, pullbacks and pushouts, then the short complexes of `A` whose image under `U` is a
conflation of `E` form an exact structure `E.created U` on `A`.

This is the exact structure that objects with additional structure inherit from their underlying
objects, as soon as the limits and colimits in Quillen's axioms are computed on underlying objects.
For instance, `U` can be the functor forgetting the endomorphism in the category of pairs of an
object of `C` and an endomorphism of it. In contrast to `TauCeti.ExactStructure.induced`, no exact
structure on `A` is needed to begin with.

## Main definitions

* `TauCeti.ExactStructure.created`: the exact structure `E.created U` on `A`.

## Main results

* `TauCeti.ExactStructure.created_conflation_iff`, `TauCeti.ExactStructure.created_isInflation_iff`
  and `TauCeti.ExactStructure.created_isDeflation_iff`: conflations, inflations and deflations are
  detected by `U`.
* `TauCeti.ExactStructure.isConflationExact_created_iff`: a functor `G` into `A` is exact exactly
  when `G ⋙ U` is.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Definition 2.1.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v v' v'' u u' u''

namespace ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {A : Type u'} [Category.{v'} A] {E : ExactStructure C} {U : A ⥤ C}

/-- The image of a span whose first leg is sent to an inflation has a pushout. -/
private theorem hasColimit_span_comp {X Y Z : A} {i : X ⟶ Y} (g : X ⟶ Z)
    (hi : E.IsInflation (U.map i)) : HasColimit (span i g ⋙ U) :=
  have := E.hasPushouts_inflations.hasPushout (U.map g) hi
  hasColimit_of_iso (F := span (U.map i) (U.map g)) (spanCompIso U i g)

/-- The image of a cospan whose first leg is sent to a deflation has a pullback. -/
private theorem hasLimit_cospan_comp {X Y Z : A} {p : Y ⟶ X} (g : Z ⟶ X)
    (hp : E.IsDeflation (U.map p)) : HasLimit (cospan p g ⋙ U) :=
  have := E.hasPullbacks_deflations.hasPullback (U.map g) hp
  hasLimit_of_iso (F := cospan (U.map p) (U.map g)) (cospanCompIso U p g).symm

variable [Preadditive A] [U.Additive] [CreatesLimitsOfShape WalkingParallelPair U]
  [CreatesColimitsOfShape WalkingParallelPair U]

variable (E U) in
/-- The short complexes of `A` whose image under `U` is a conflation of `E`. -/
private def createdConflationClass : ConflationClass A where
  Conflation S := E.Conflation (S.map U)
  isKernelCokernelPair _ hS := (E.isKernelCokernelPair _ hS).of_map U
  isClosedUnderIsomorphisms := ⟨fun e hS ↦ E.conflation_of_iso (U.mapShortComplex.mapIso e) hS⟩

/-- A morphism whose image is an inflation has a cokernel, which `U` preserves. -/
private theorem createdConflationClass_isInflation_iff {X Y : A} (i : X ⟶ Y) :
    (createdConflationClass E U).IsInflation i ↔ E.IsInflation (U.map i) := by
  rw [ConflationClass.isInflation_iff]
  refine ⟨fun ⟨_, _, _, h⟩ ↦ E.isInflation_f h, fun h ↦ ?_⟩
  obtain ⟨_, _, _, hS⟩ := (ConflationClass.isInflation_iff _ _).1 h
  have : HasCokernel (U.map i) := ⟨⟨⟨_, (E.isKernelCokernelPair _ hS).gIsCokernel⟩⟩⟩
  have : HasColimit (parallelPair i 0 ⋙ U) := hasColimit_of_iso (U.mapParallelPairZeroIso i)
  have : HasCokernel i := hasColimit_of_created _ U
  exact ⟨cokernel i, cokernel.π i, cokernel.condition i,
    E.conflation_of_isColimit_of_isInflation (isColimitMapCoconeCoforkEquiv' U
      (cokernel.condition i) (isColimitOfPreserves U (cokernelIsCokernel i))) h⟩

/-- A morphism whose image is a deflation has a kernel, which `U` preserves. -/
private theorem createdConflationClass_isDeflation_iff {Y Z : A} (p : Y ⟶ Z) :
    (createdConflationClass E U).IsDeflation p ↔ E.IsDeflation (U.map p) := by
  rw [ConflationClass.isDeflation_iff]
  refine ⟨fun ⟨_, _, _, h⟩ ↦ E.isDeflation_g h, fun h ↦ ?_⟩
  obtain ⟨_, _, _, hS⟩ := (ConflationClass.isDeflation_iff _ _).1 h
  have : HasKernel (U.map p) := ⟨⟨⟨_, (E.isKernelCokernelPair _ hS).fIsKernel⟩⟩⟩
  have : HasLimit (parallelPair p 0 ⋙ U) := hasLimit_of_iso (U.mapParallelPairZeroIso p).symm
  have : HasKernel p := hasLimit_of_created _ U
  exact ⟨kernel p, kernel.ι p, kernel.condition p,
    E.conflation_of_isLimit_of_isDeflation (isLimitMapConeForkEquiv' U
      (kernel.condition p) (isLimitOfPreserves U (kernelIsKernel p))) h⟩

variable [HasZeroObject A] [HasBinaryBiproducts A] [CreatesLimitsOfShape WalkingCospan U]
  [CreatesColimitsOfShape WalkingSpan U]

variable (E U) in
/-- **The exact structure created by a functor** `U : A ⥤ C` that creates kernels, cokernels,
pullbacks and pushouts: a short complex of `A` is a conflation when its image under `U` is a
conflation of `E`. -/
noncomputable def created : ExactStructure A where
  toConflationClass := createdConflationClass E U
  isInflation_id X := (createdConflationClass_isInflation_iff _).2
    (U.map_id X ▸ E.isInflation_id _)
  isDeflation_id X := (createdConflationClass_isDeflation_iff _).2
    (U.map_id X ▸ E.isDeflation_id _)
  isInflation_comp i j hi hj := (createdConflationClass_isInflation_iff _).2
    (U.map_comp i j ▸ E.isInflation_comp _ _ ((createdConflationClass_isInflation_iff i).1 hi)
      ((createdConflationClass_isInflation_iff j).1 hj))
  isDeflation_comp p q hp hq := (createdConflationClass_isDeflation_iff _).2
    (U.map_comp p q ▸ E.isDeflation_comp _ _ ((createdConflationClass_isDeflation_iff p).1 hp)
      ((createdConflationClass_isDeflation_iff q).1 hq))
  hasPushouts_inflations := ⟨fun g hi ↦
    have := hasColimit_span_comp g ((createdConflationClass_isInflation_iff _).1 hi)
    hasColimit_of_created _ U⟩
  isStableUnderCobaseChange_inflations := ⟨fun {_ _ _ _ _ g _ _} sq hi ↦ by
    have h := (createdConflationClass_isInflation_iff _).1 hi
    have := hasColimit_span_comp g h
    exact (createdConflationClass_isInflation_iff _).2
      (E.isStableUnderCobaseChange_inflations.of_isPushout (sq.flip.map U).flip h)⟩
  hasPullbacks_deflations := ⟨fun g hp ↦
    have := hasLimit_cospan_comp g ((createdConflationClass_isDeflation_iff _).1 hp)
    hasLimit_of_created _ U⟩
  isStableUnderBaseChange_deflations := ⟨fun {_ _ _ _ f _ _ _} sq hp ↦ by
    have h := (createdConflationClass_isDeflation_iff _).1 hp
    have := hasLimit_cospan_comp f h
    exact (createdConflationClass_isDeflation_iff _).2
      (E.isStableUnderBaseChange_deflations.of_isPullback (sq.map U) h)⟩

/-- A short complex is a conflation of the created exact structure exactly when its image is a
conflation. -/
@[simp]
theorem created_conflation_iff (S : ShortComplex A) :
    (E.created U).Conflation S ↔ E.Conflation (S.map U) :=
  Iff.rfl

/-- A morphism is an inflation of the created exact structure exactly when its image is an
inflation. -/
@[simp]
theorem created_isInflation_iff {X Y : A} (i : X ⟶ Y) :
    (E.created U).IsInflation i ↔ E.IsInflation (U.map i) :=
  createdConflationClass_isInflation_iff i

/-- A morphism is a deflation of the created exact structure exactly when its image is a
deflation. -/
@[simp]
theorem created_isDeflation_iff {Y Z : A} (p : Y ⟶ Z) :
    (E.created U).IsDeflation p ↔ E.IsDeflation (U.map p) :=
  createdConflationClass_isDeflation_iff p

variable (E U)

/-- The functor `U` is conflation-exact for the exact structure it creates. -/
theorem isConflationExact_created : (E.created U).IsConflationExact E U where
  map_conflation hS := hS

/-- The functor `U` reflects the conflations of the exact structure it creates. -/
theorem reflectsConflations_created : (E.created U).ReflectsConflations E U where
  reflects_conflation hS := hS

/-- A functor `G` into `A` is conflation-exact for the exact structure created by `U` exactly when
`G ⋙ U` is conflation-exact. -/
theorem isConflationExact_created_iff {K : Type u''} [Category.{v''} K] [Preadditive K]
    [HasZeroObject K] [HasBinaryBiproducts K] {E' : ExactStructure K} (G : K ⥤ A) [G.Additive] :
    E'.IsConflationExact (E.created U) G ↔ E'.IsConflationExact E (G ⋙ U) := by
  refine ⟨fun hG ↦ hG.comp (E.isConflationExact_created U), fun hG ↦ ⟨fun hS ↦ ?_⟩⟩
  simpa only [created_conflation_iff, ShortComplex.map_comp] using hG.map_conflation hS

end ExactStructure

end TauCeti
