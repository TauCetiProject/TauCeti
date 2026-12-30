/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance.Rational
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Rational dominance is well founded on the dominant weights

Let `P` be a reduced root datum with base `b`. The strict form of the rational dominance order
`μ ≤_ℚ λ` (`RootPairing.Base.RatLE`) is well founded on the dominant weights
(`RootPairing.Base.wellFounded_ratLE_ne_dominantChamber`): the pairing with the sum of the positive
coroots is a nonnegative integer on a dominant weight, and it decreases along the strict order. The
datum need not be semisimple.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [P.IsReduced] (b : P.Base)

/-- **The strict rational dominance order is well founded on the dominant weights** of a reduced
root datum. The pairing with the sum of the positive coroots is a nonnegative integer that decreases
along it. -/
theorem wellFounded_ratLE_ne_dominantChamber :
    WellFounded fun x y : dominantChamber P b ↦ b.RatLE (x : M) y ∧ x ≠ y := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : P.flip.IsReduced := P.instFlipIsReduced
  let f (x : dominantChamber P b) : ℤ := P.toLinearMap x (twoWeylVector P.flip b.flip)
  have hf (x : dominantChamber P b) : 0 ≤ f x := by
    have h := sum_root_mem_posRootCone_of_subset P.flip b.flip subset_rfl
    rw [← twoWeylVector_def] at h
    exact P.flip.toLinearMap_apply_nonneg_of_mem_posRootCone (b := b.flip)
      ((mem_dominantChamber P b x).mp x.property) h
  refine Subrelation.wf (r := InvImage (· < ·) fun x ↦ (f x).toNat) (fun {x y} h ↦ ?_)
    (InvImage.wf _ Nat.lt_wfRel.wf)
  have h1 : f x < f y := h.1.toLinearMap_apply_lt (Subtype.coe_ne_coe.mpr h.2)
    ((mem_openDominantChamber P.flip b.flip _).mp
      (twoWeylVector_mem_openDominantChamber P.flip b.flip))
  exact (Int.toNat_lt_toNat ((hf x).trans_lt h1)).mpr h1

end RootPairing.Base
