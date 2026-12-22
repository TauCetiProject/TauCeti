/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.AdicSystem
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Completeness of limits of adic systems

For a finitely generated ideal `I`, the limit of any `I`-adic system is adically complete.
Thus `IsAdicSystem.limQuotientEquiv` recovers every term by reduction, even for infinitely
generated modules over an incomplete ring. This is the completeness and reduction assertion
of A. Yekutieli, *Flatness and completion revisited*, Theorem 1.8 (arXiv:1606.01832v3).

Each projection factors through a quotient of the limit. Evaluating a point of the completion
in those quotients therefore gives a retraction of the completion map. Finite generation is
used only for Mathlib's `AdicCompletion.isAdicComplete`.
-/

public section

namespace TauCeti.ModuleTower.IsAdicSystem

open AdicCompletion

universe v u

variable {A : Type u} [CommRing A] {I : Ideal A} {F : ModuleTower.{v} A}

/-- The limit of an adic system is a linear retract of its adic completion, even when
the ideal is infinitely generated. -/
theorem exists_leftInverse_adicCompletionOf (hF : F.IsAdicSystem I) :
    ∃ r : AdicCompletion I F.lim →ₗ[A] F.lim, Function.LeftInverse r (of I F.lim) := by
  let f := fun n ↦ (I ^ (n + 1) • ⊤ : Submodule A F.lim).liftQ (F.limπ n)
    (hF.pow_smul_top_le_ker _)
  have compat (n : ℕ) :
      F.transition n ∘ₗ f (n + 1) = f n ∘ₗ transitionMap I F.lim (Nat.le_succ (n + 1)) := by
    ext x
    simp [f, transitionMap]
  have h (n : ℕ) : F.transition n ∘ₗ (f (n + 1) ∘ₗ eval I F.lim (n + 2)) =
      f n ∘ₗ eval I F.lim (n + 1) := by
    rw [← LinearMap.comp_assoc, compat, LinearMap.comp_assoc, transitionMap_comp_eval]
  refine ⟨F.limLift (fun n ↦ f n ∘ₗ eval I F.lim (n + 1)) h, fun x ↦ F.lim_ext fun n ↦ ?_⟩
  rw [← LinearMap.comp_apply, limπ_comp_limLift, LinearMap.comp_apply, eval_of]
  exact Submodule.liftQ_apply _ _ x

/-- The limit of an adic system is adically complete for every finitely generated ideal.
With `have := hF.isAdicComplete_lim hI`, the projection equivalences
`hF.limQuotientEquiv n` and `hF.limBaseChangeEquiv n` apply at every level. -/
theorem isAdicComplete_lim (hF : F.IsAdicSystem I) (hI : I.FG) :
    IsAdicComplete I F.lim := by
  obtain ⟨r, hr⟩ := hF.exists_leftInverse_adicCompletionOf
  have : IsAdicComplete I (AdicCompletion I F.lim) := AdicCompletion.isAdicComplete hI
  exact { toIsHausdorff := of_injective_iff.mp hr.injective
          toIsPrecomplete := IsPrecomplete.of_surjective I r hr.surjective }

end TauCeti.ModuleTower.IsAdicSystem
