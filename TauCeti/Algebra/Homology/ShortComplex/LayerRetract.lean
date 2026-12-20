/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.CategoryTheory.Exact.KernelCokernelPair

/-!
# Restricting a kernel–cokernel pair to a summand

A morphism of middle terms extends uniquely to a morphism of kernel–cokernel pairs if its
composite from the first source term to the last target term vanishes. For example, this
condition holds automatically when all maps between these two terms are zero.

If the morphism is the projector onto a summand, split the induced idempotents at both ends.
This gives a retract of the original short complex with the chosen summand in the middle.
For a filtration by a homological system, this restricts a maximal layer to a summand as in
Pérez Terrazas, *A note on homological systems*, Corollary 0.8(3).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {C : Type*} [Category* C]

namespace IsKernelCokernelPair

variable [HasZeroMorphisms C] {S T : ShortComplex C}

/-- A map of middle terms extends uniquely when it preserves the specified kernels. -/
theorem existsUnique_hom_of_comp_eq_zero (hS : IsKernelCokernelPair S)
    (hT : IsKernelCokernelPair T) (f : S.X₂ ⟶ T.X₂) (w : S.f ≫ f ≫ T.g = 0) :
    ∃! φ : S ⟶ T, φ.τ₂ = f := by
  let a := hT.lift (S.f ≫ f) (by rwa [assoc])
  let b := hS.desc (f ≫ T.g) w
  refine ⟨ShortComplex.homMk a f b (hT.lift_f _ _) (hS.g_desc _ _).symm, rfl, ?_⟩
  intro ψ hψ
  refine ShortComplex.hom_ext _ _ ?_ hψ ?_
  · exact hT.eq_lift _ _ _ (by rw [ψ.comm₁₂, hψ])
  · exact hS.eq_desc _ _ _ (by rw [← ψ.comm₂₃, hψ])

/-- Split the idempotents at both ends of a kernel–cokernel pair induced by a projector
on the middle term. The resulting retraction of complexes extends the given retraction. -/
theorem exists_retract [IsIdempotentComplete C] (h : IsKernelCokernelPair S)
    {X : C} (r : Retract X S.X₂) (hw : S.f ≫ r.r ≫ r.i ≫ S.g = 0) :
    ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0)
      (d : Retract (ShortComplex.mk i p w) S), d.i.τ₂ = r.i ∧ d.r.τ₂ = r.r := by
  obtain ⟨e, he, hu⟩ := h.existsUnique_hom_of_comp_eq_zero h (r.r ≫ r.i) (by rwa [assoc])
  have hee : e ≫ e = e := hu _ (by simp [he])
  obtain ⟨A, iA, pA, hiA, hpA⟩ := IsIdempotentComplete.idempotents_split _ e.τ₁
    (congrArg (fun φ : S ⟶ S ↦ φ.τ₁) hee)
  obtain ⟨B, iB, pB, hiB, hpB⟩ := IsIdempotentComplete.idempotents_split _ e.τ₃
    (congrArg (fun φ : S ⟶ S ↦ φ.τ₃) hee)
  have wf : iA ≫ S.f = (iA ≫ S.f ≫ r.r) ≫ r.i := by
    rw [assoc, assoc, ← he, ← e.comm₁₂, ← hpA, ← assoc, ← assoc, hiA, id_comp]
  have wg : (r.i ≫ S.g) = (r.i ≫ S.g ≫ pB) ≫ iB := by
    rw [assoc, assoc, hpB, ← e.comm₂₃, he, ← assoc, ← assoc, r.retract, id_comp]
  have w : (iA ≫ S.f ≫ r.r) ≫ r.i ≫ S.g ≫ pB = 0 := by
    rw [← assoc, ← wf, assoc, S.zero_assoc, zero_comp, comp_zero]
  refine ⟨A, B, _, _, w, ⟨ShortComplex.homMk iA r.i iB wf wg,
    ShortComplex.homMk pA r.r pB ?_ ?_, ?_⟩, rfl, rfl⟩
  · change pA ≫ iA ≫ S.f ≫ r.r = _
    rw [← assoc, hpA, e.comm₁₂_assoc, he, assoc, r.retract, comp_id]
  · change r.r ≫ r.i ≫ S.g ≫ pB = _
    rw [← assoc, ← he, e.comm₂₃_assoc, ← hpB, assoc, hiB, comp_id]
  · ext <;> simp [hiA, hiB]

end IsKernelCokernelPair

end TauCeti
