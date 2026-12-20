/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.LayerRetract
public import TauCeti.CategoryTheory.Exact.BaseChange
import TauCeti.CategoryTheory.Preadditive.Pushout

/-!
# Retracts of conflations

Every retract of a conflation in the category of short complexes is a conflation. Pull back
the original deflation along the inclusion at the right end. The retraction then induces a
split epimorphism from the pullback onto the new middle term. The corresponding kernel
square is a pushout, so its lower map is an inflation.

In an idempotent complete category this lets us restrict a conflation to a summand of the
middle term as soon as the projector preserves the first term.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C]

namespace TauCeti.ExactStructure

variable [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C)
  {S T : ShortComplex C}

/-- Conflations are closed under retracts in the category of short complexes. -/
theorem conflation_of_retract (h : E.Conflation S) (d : Retract T S) : E.Conflation T := by
  have hT := (E.isKernelCokernelPair _ h).of_retract d
  have := hT.mono_f
  have : HasPullback S.g d.i.τ₃ :=
    E.hasPullbacks_deflations.hasPullback _ (E.isDeflation_g h)
  let sq := IsPullback.of_hasPullback S.g d.i.τ₃
  have hb := E.conflation_baseChange h sq
  rw [baseChange_def] at hb
  let p := pullback.fst S.g d.i.τ₃ ≫ d.r.τ₂
  have : IsSplitEpi p := by
    refine ⟨⟨sq.lift d.i.τ₂ T.g d.i.comm₂₃, ?_⟩⟩
    dsimp [p]
    rw [← assoc, sq.lift_fst]
    exact (d.map ShortComplex.π₂).retract
  have hp : p ≫ T.g = pullback.snd S.g d.i.τ₃ := by
    have h₃ : d.i.τ₃ ≫ d.r.τ₃ = 𝟙 _ := (d.map ShortComplex.π₃).retract
    dsimp [p]
    rw [assoc, d.r.comm₂₃, ← assoc, sq.w, assoc, h₃, comp_id]
  have ha : baseChangeι S sq ≫ p = d.r.τ₁ ≫ T.f := by
    dsimp [p]
    rw [← assoc, baseChangeι_fst, d.r.comm₁₂]
  have po := IsPushout.of_isWeakLimit_kernelFork_of_isSplitEpi
    (E.isKernelCokernelPair _ hb).fIsKernel.isWeakLimit T.zero hp ha
  exact E.conflation_of_isKernelCokernelPair_of_isInflation hT
    (E.isStableUnderCobaseChange_inflations.of_isPushout po.flip (E.isInflation_f hb))

/-- If a projector on the middle term preserves the inflation, its image lies in a conflation
whose other terms are retracts of the corresponding terms of the original conflation. -/
theorem exists_conflation_retract [IsIdempotentComplete C] (h : E.Conflation S)
    {X : C} (r : Retract X S.X₂) (hw : S.f ≫ r.r ≫ r.i ≫ S.g = 0) :
    ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0),
      E.Conflation (ShortComplex.mk i p w) ∧ Nonempty (Retract A S.X₁) ∧
        Nonempty (Retract B S.X₃) := by
  obtain ⟨A, B, i, p, w, d, -, -⟩ := (E.isKernelCokernelPair _ h).exists_retract r hw
  exact ⟨A, B, i, p, w, E.conflation_of_retract h d, ⟨d.map ShortComplex.π₁⟩,
    ⟨d.map ShortComplex.π₃⟩⟩

end TauCeti.ExactStructure
