/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecisionTree.Sensitivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Minimal

/-!
# Nisan's bound: certificate complexity is at most sensitivity times block sensitivity

Let `f : (Fin n → Bool) → Bool` be a Boolean function. Nisan's theorem bounds the certificate
complexity by the sensitivity and the block sensitivity: `C(f) ≤ s(f) · bs(f)`.

A block `B` whose flip changes the value of `f` at `x`, but such that no proper sub-block does, is
small: every variable of `B` is sensitive at `flipBlock x B`, since flipping it there gives the
flip of a proper sub-block of `B`. So such a block has at most `s(f)` variables. Shrinking each of
`bs(f, x)` pairwise disjoint sensitive blocks at `x` to such a minimal sensitive block, the union of
the shrunken blocks is a certificate at `x`: an input agreeing with `x` on the union but with the
other value differs from `x` on one more sensitive block, disjoint from all of them.

## Main results

* `TauCeti.card_le_sensitivityAt_flipBlock_of_minimal`: a minimal block whose flip changes the
  value of `f` at `x` has at most `sensitivityAt f (flipBlock x B)` variables.
* `TauCeti.exists_subset_card_le_sensitivity`: every such block contains one with at most `s(f)`
  variables.
* `TauCeti.certComplexityAt_le_sensitivity_mul_blockSensitivityAt`: the certificate complexity at
  `x` is at most `s(f)` times the block sensitivity at `x`.
* `TauCeti.certComplexity_le_sensitivity_mul_blockSensitivity`: Nisan's bound
  `C(f) ≤ s(f) · bs(f)`.

## References

* Noam Nisan, *CREW PRAMs and decision trees*, SIAM Journal on Computing 20 (1991), 999–1007.
* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Lemma 3 and Theorem 2.
-/

public section

open Finset
open scoped symmDiff

namespace TauCeti

variable {n : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool} {B : Finset (Fin n)}

/-- If the flip of the block `B` changes the value of `f` at `x` but the flip of no proper
sub-block does, then every variable of `B` is sensitive at `flipBlock x B`, so `B` has at most
`sensitivityAt f (flipBlock x B)` variables. -/
theorem card_le_sensitivityAt_flipBlock_of_minimal
    (hB : Minimal (fun C => f (flipBlock x C) ≠ f x) B) :
    #B ≤ sensitivityAt f (flipBlock x B) := by
  classical
  rw [sensitivityAt_eq_card]
  refine card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, ?_⟩
  -- Flipping `i` at `flipBlock x B` flips the proper sub-block `B.erase i` at `x`.
  have hsymm : B ∆ {i} = B.erase i := by
    ext j
    by_cases hj : j = i <;> simp [mem_symmDiff, hj, hi]
  have herase : f (flipBlock x (B.erase i)) = f x := by
    by_contra h
    exact notMem_erase i B (hB.2 h (erase_subset i B) hi)
  rw [flipBlock_flipBlock_symmDiff, hsymm, herase]
  exact hB.1.symm

/-- Every block whose flip changes the value of `f` at `x` contains such a block with at most
`s(f)` variables. -/
theorem exists_subset_card_le_sensitivity (hB : f (flipBlock x B) ≠ f x) :
    ∃ C ⊆ B, f (flipBlock x C) ≠ f x ∧ #C ≤ sensitivity f := by
  obtain ⟨C, hCB, hC⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun C => f (flipBlock x C) ≠ f x) B hB
  exact ⟨C, hCB, hC.1,
    (card_le_sensitivityAt_flipBlock_of_minimal hC).trans (sensitivityAt_le_sensitivity f _)⟩

variable (f x) in
/-- The certificate complexity at `x` is at most `s(f)` times the block sensitivity at `x`. -/
theorem certComplexityAt_le_sensitivity_mul_blockSensitivityAt :
    certComplexityAt f x ≤ sensitivity f * blockSensitivityAt f x := by
  classical
  obtain ⟨𝓑, h𝓑, hf, hcard⟩ := exists_card_eq_blockSensitivityAt f x
  -- Shrink each block of a largest disjoint family of sensitive blocks to at most `s(f)`
  -- variables; the union `S` of the shrunken blocks is the certificate.
  choose! g hgB hg hgs using fun B (hB : B ∈ 𝓑) => exists_subset_card_le_sensitivity (hf B hB)
  have hgdisj : ∀ B ∈ 𝓑, ∀ C ∈ 𝓑, B ≠ C → Disjoint (g B) (g C) :=
    fun B hB C hC hBC => (h𝓑 hB hC hBC).mono (hgB B hB) (hgB C hC)
  refine certComplexityAt_le_iff.2 ⟨𝓑.biUnion g, isCertificate_iff.2 fun y hy => ?_, ?_⟩
  · -- Otherwise the variables where `y` differs from `x` form one more sensitive block.
    by_contra hne
    have hinj : Set.InjOn g 𝓑 := fun B hB C hC hBC => by
      by_contra h
      have := hgdisj B hB C hC h
      rw [hBC, disjoint_self] at this
      exact (nonempty_of_flipBlock_ne (hg C hC)).ne_empty this
    have hlt := card_lt_blockSensitivityAt (f := f) (x := x) (𝓑 := 𝓑.image g) (D := {i | x i ≠ y i})
      ?_ ?_ (by rwa [flipBlock_filter_ne]) ?_
    · rw [card_image_of_injOn hinj, hcard] at hlt
      exact hlt.false
    · rw [coe_image]
      rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hBC
      exact hgdisj B hB C hC (ne_of_apply_ne g hBC)
    · simpa using hg
    · simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun B hB => disjoint_left.2 fun i hi hiB =>
        (mem_filter.1 hi).2 (hy i (mem_biUnion.2 ⟨B, hB, hiB⟩)).symm
  · rw [mul_comm, ← hcard]
    exact card_biUnion_le_card_mul _ _ _ hgs

variable (f) in
/-- **Nisan's bound.** Certificate complexity is at most sensitivity times block sensitivity:
`C(f) ≤ s(f) · bs(f)`. -/
theorem certComplexity_le_sensitivity_mul_blockSensitivity :
    certComplexity f ≤ sensitivity f * blockSensitivity f :=
  certComplexity_le_iff.2 fun x =>
    (certComplexityAt_le_sensitivity_mul_blockSensitivityAt f x).trans
      (Nat.mul_le_mul_left _ (blockSensitivityAt_le_blockSensitivity f x))

end TauCeti
