/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A converse to Schur's lemma when subobjects split

In a preadditive category with kernels, an object `X` into which every monomorphism splits is
simple exactly when its endomorphism ring is nontrivial and every nonzero endomorphism is a
unit. This criterion retains division endomorphism rings larger than the coefficient field,
as occur for representations over nonsplitting fields. The splitting hypothesis concerns
subobjects of `X` only; it holds, for instance, when every object is injective, or for
semisimple modules over an arbitrary ring.

The sufficiency (`CategoryTheory.simple_of_nontrivial_end_of_isUnit`) needs no kernels, nor do
its consequences below. The nontriviality condition excludes zero objects. Splitting is essential
for the converse: an arbitrary object with a division endomorphism ring need not be simple.
`CategoryTheory.simple_of_mulEquiv_end` transports this criterion along a multiplicative
isomorphism from a group with zero, such as a division ring. In a `k`-linear category, a
one-dimensional endomorphism space suffices for simplicity of such an object over any division
ring `k` (`CategoryTheory.simple_of_finrank_end_eq_one`); algebraic closure is not needed.

An object with only trivial idempotent endomorphisms is simple if it is nonzero and its
monomorphisms split. This also proves preservation of simple objects by fully faithful
functors from idempotent-complete sources into categories with split monomorphisms.

## Finite-dimensional representations

After importing `Mathlib.RepresentationTheory.FinGroupCharZero`, apply
`CategoryTheory.simple_iff_nontrivial_end_and_isUnit V` to `V : FDRep k G`,
where `k` is a field, `G` is a finite group, and `[NeZero (Nat.card G : k)]`.
Mathlib's Maschke instance supplies injectivity of every such representation, so every
monomorphism `f` into `V` splits with retraction `Injective.factorThru (𝟙 _) f`. In particular,
taking `V := TauCeti.indFDRep A` gives the endomorphism-division criterion for induction
over arbitrary fields whose characteristic does not divide the group order; neither
characteristic zero nor algebraic closure is needed.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.2, Schur's lemma.
* Mathlib's `CategoryTheory.isIso_of_hom_simple` supplies the forward implication.
  The converse uses the retraction argument of `FDRep.simple_iff_end_is_rank_one`, replacing
  its scalar-endomorphism hypothesis by invertibility of nonzero endomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

variable {C : Type*} [Category* C]

/-- **A nonzero object whose only idempotent endomorphisms are `0` and `𝟙` is simple**, when every
monomorphism `f` into it has some `g` with `f ≫ g ≫ f = f`. -/
theorem simple_of_idempotent_eq_zero_or_id [HasZeroMorphisms C] {X : C} (hX : ¬ IsZero X)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X)
    (hreg : ∀ ⦃Y : C⦄ (f : Y ⟶ X), Mono f → ∃ g : X ⟶ Y, f ≫ g ≫ f = f) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun _ h0 ↦ hX ?_, fun hf ↦ ?_⟩
    · obtain rfl := h0
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : Y ⟶ X), comp_zero]
    obtain ⟨g, hg⟩ := hreg f inferInstance
    have hfg : f ≫ g = 𝟙 Y := by rw [← cancel_mono f, Category.assoc, hg, Category.id_comp]
    rcases h (g ≫ f) (by rw [Category.assoc, reassoc_of% hfg]) with h0 | h1
    · exact absurd (by rw [← hg, h0, comp_zero]) hf
    · exact ⟨⟨g, hfg, h1⟩⟩

end TauCeti

namespace CategoryTheory

section ZeroMorphisms

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
  [HasZeroMorphisms D]

/-- A fully faithful functor from an idempotent-complete category with zero morphisms sends
simple objects to simple objects if every monomorphism in the target splits. -/
theorem Functor.simple_obj_of_splitMonoCategory [IsIdempotentComplete C] [SplitMonoCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (X : C) [Simple X] : Simple (F.obj X) := by
  refine TauCeti.simple_of_idempotent_eq_zero_or_id
    (fun h ↦ Simple.not_isZero X (IsZero.of_full_of_faithful_of_isZero F X h)) ?_ ?_
  · intro p hp
    have hp' : F.preimage p ≫ F.preimage p = F.preimage p := by
      rw [← F.preimage_comp, hp]
    obtain ⟨Y, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X (F.preimage p) hp'
    have : IsSplitMono i := IsSplitMono.mk' ⟨e, hi⟩
    by_cases hz : i = 0
    · left
      have hp0 : F.preimage p = 0 := by rw [← he, hz, comp_zero]
      simpa using congrArg (fun f : X ⟶ X ↦ F.map f) hp0
    · right
      have : IsIso i := (Simple.mono_isIso_iff_nonzero i).2 hz
      have h : e ≫ i = 𝟙 X := by
        apply (cancel_epi i).1
        rw [← Category.assoc, hi, Category.id_comp, Category.comp_id]
      have hp1 : F.preimage p = 𝟙 X := he.symm.trans h
      simpa using congrArg (fun f : X ⟶ X ↦ F.map f) hp1
  · intro Y f hf
    let := hf
    let := isSplitMono_of_mono f
    exact ⟨retraction f, by simp⟩

end ZeroMorphisms

open Limits

variable {C : Type*} [Category* C] [Preadditive C]

/-- If every monomorphism into `X` splits, an object whose endomorphism ring is nontrivial and in
which every nonzero element is a unit is simple. -/
theorem simple_of_nontrivial_end_of_isUnit (X : C)
    (hsplit : ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], IsSplitMono f)
    [Nontrivial (End X)] (hunit : ∀ f : End X, f ≠ 0 → IsUnit f) : Simple X := by
  refine ⟨fun {Y} f _ => ⟨fun hi hf => ?_, fun hf => ?_⟩⟩
  · have hzero : (1 : End X) = 0 := by
      apply End.ext
      simpa using congrArg (fun g : Y ⟶ X => inv f ≫ g) hf
    exact one_ne_zero hzero
  · have := hsplit f
    have hp : retraction f ≫ f ≠ 0 := by
      intro h
      apply hf
      calc
        f = (f ≫ retraction f) ≫ f := by rw [IsSplitMono.id, Category.id_comp]
        _ = 0 := by rw [Category.assoc, h, comp_zero]
    have hu : IsUnit (End.of (retraction f ≫ f)) :=
      hunit _ (fun h => hp (congrArg End.asHom h))
    have : IsIso (retraction f ≫ f) := (isUnit_iff_isIso _).mp hu
    have : Epi f := epi_of_epi (retraction f) f
    exact isIso_of_epi_of_isSplitMono f

/-- If every monomorphism into `X` splits, simplicity of `X` is equivalent to having a nontrivial
endomorphism ring in which every nonzero element is a unit. -/
theorem simple_iff_nontrivial_end_and_isUnit [HasKernels C] (X : C)
    (hsplit : ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], IsSplitMono f) :
    Simple X ↔ Nontrivial (End X) ∧ ∀ f : End X, f ≠ 0 → IsUnit f := by
  constructor
  · intro h
    exact ⟨inferInstance, fun f hf => isUnit_iff_ne_zero.mpr hf⟩
  · rintro ⟨_, hunit⟩
    exact simple_of_nontrivial_end_of_isUnit X hsplit hunit

/-- If every monomorphism into `X` splits, an object whose endomorphism monoid is
multiplicatively isomorphic to a group with zero, for instance a division ring, is simple. -/
theorem simple_of_mulEquiv_end (X : C)
    (hsplit : ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], IsSplitMono f) {D : Type*}
    [GroupWithZero D] (e : D ≃* End X) : Simple X := by
  have : Nontrivial (End X) := e.symm.toEquiv.nontrivial
  refine simple_of_nontrivial_end_of_isUnit X hsplit fun f hf => ?_
  have hne : e.symm f ≠ 0 := by simpa using hf
  simpa using (isUnit_iff_ne_zero.mpr hne).map e

/-- If every monomorphism into `X` splits, a one-dimensional endomorphism space forces
simplicity over any division ring. The converse requires a scalar-Schur hypothesis. -/
theorem simple_of_finrank_end_eq_one (k : Type*) [DivisionRing k] [Linear k C] (X : C)
    (hsplit : ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], IsSplitMono f)
    (h : Module.finrank k (X ⟶ X) = 1) : Simple X := by
  have hEnd : Module.finrank k (End X) = 1 :=
    (End.linearEquiv (R := k) (X := X)).finrank_eq.trans h
  have : Nontrivial (End X) := Module.nontrivial_of_finrank_eq_succ hEnd
  have hspan := (finrank_eq_one_iff_of_ne_zero' (1 : End X) one_ne_zero).mp hEnd
  refine simple_of_nontrivial_end_of_isUnit X hsplit fun f hf => ?_
  obtain ⟨c, rfl⟩ := hspan f
  have hc : c ≠ 0 := by rintro rfl; exact hf (zero_smul k 1)
  refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [hc]

end CategoryTheory
