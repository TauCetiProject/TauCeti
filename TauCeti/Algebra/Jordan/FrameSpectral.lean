/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Jordan.Frame
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.Group.Action.Basic

/-!
# Spectral expansions in a Jordan frame

Refine the complete system of a spectral resolution to a Jordan frame. Give each member
of the frame the coefficient of the idempotent it came from. The coefficients can now
repeat, and the frame can be empty in the zero algebra.
-/

public section

namespace TauCeti.Jordan

/-- Every element of a finite-dimensional formally real Jordan algebra over a real closed
field is a linear combination of a Jordan frame. -/
theorem exists_isJordanFrame_spectral (K : Type*) [Field K] [IsRealClosed K]
    {J : Type*} [NonAssocCommSemiring J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] (x : J) :
    ∃ (r : ℕ) (c : Fin r → J) (a : Fin r → K), IsJordanFrame c ∧ x = ∑ i, a i • c i := by
  let : NonAssocCommRing J :=
    { ‹NonAssocCommSemiring J›, Module.addCommMonoidToAddCommGroup K (M := J) with }
  let : IsScalarTower K J J := IsScalarTower.of_commMagma K J
  obtain ⟨n, p, a, hp, -, hx⟩ := spectralResolution K x
  obtain ⟨r, c, f, hc, hf⟩ := hp.exists_frame_refinement K
  refine ⟨r, c, a ∘ f, hc, hx.trans ?_⟩
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_fiberwise_apply f fun j i ↦ a i • c j)
  rw [hf i, Finset.smul_sum]
  exact Finset.sum_subtype _ (fun j ↦ by simp) (fun j ↦ a i • c j)

/-- A complete system refines to a Jordan frame whose span still contains the given
element. The refinement records which frame members sum to each original idempotent. -/
theorem IsCompleteSystem.exists_isJordanFrame_of_mem_span (K : Type*) [CommRing K] [IsDomain K]
    [NeZero (2 : K)] {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Type*} [NonAssocCommSemiring J]
    [Module K J] [SMulCommClass K J J] [Module.IsTorsionFree K J] [Module.Finite K J]
    [IsCommJordan J] {e : ι → J} (he : IsCompleteSystem e) {x : J}
    (hx : x ∈ Submodule.span K (Set.range e)) :
    ∃ (m : ℕ) (q : Fin m → J) (f : Fin m → ι), IsJordanFrame q ∧
      (∀ i, ∑ j with f j = i, q j = e i) ∧ x ∈ Submodule.span K (Set.range q) := by
  obtain ⟨m, q, f, hq, hf⟩ := he.exists_frame_refinement K
  refine ⟨m, q, f, hq, fun i ↦ (hf i).symm, Submodule.span_le.mpr ?_ hx⟩
  rintro _ ⟨i, rfl⟩
  rw [hf i]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩

end TauCeti.Jordan
