/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Pi
public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.StringLength
import TauCeti.LinearAlgebra.RootSystem.Pi.Automorphism
import TauCeti.LinearAlgebra.RootSystem.Pi.Dominance

/-!
# Saturated sets and string lengths in an orthogonal sum of root pairings

Let `P k` be a finite family of root pairings with bases `b k`. In the orthogonal sum
`RootPairing.pi P` with the base `RootPairing.Base.pi b`, membership in the saturated set of a
weight `μ` is tested factor by factor, like integral dominance (`RootPairing.rootLE_pi_iff`). A root
of the sum lies in one factor `k`, and the root string through a member `x` of the saturated set
only moves the component of `x` at `k`. So its length is that of the root string through `x k` in
the factor `k`.

If a component of `x` outside the factor `k` does not lie in the saturated set, then no member of
the string does. The length then has the default value `0`, whatever the length in the factor is.

The same statements are given for coweights, that is, for the dual root pairings and dual bases. The
affine Schubert varieties of a product of groups use them in this form.

## Main results

* `RootPairing.mem_saturatedSet_pi_iff`, `RootPairing.mem_saturatedSet_flip_pi_iff`: membership in
  the saturated set of a weight or of a coweight is tested factor by factor.
* `RootPairing.saturatedStringLength_pi`, `RootPairing.saturatedStringLength_flip_pi`: the string
  length of a root of the factor `k` is its string length in this factor.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 (orthogonal sums).
-/

public section

open Function

namespace RootPairing

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R] [NeZero (2 : R)]
  {ι M N : κ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
  [∀ k, AddCommGroup (N k)] [∀ k, Module R (N k)] {P : ∀ k, RootPairing (ι k) R (M k) (N k)}
  {b : ∀ k, (P k).Base}

section Weight

variable {μ x y : ∀ k, M k}

/-- **The saturated set of a weight of an orthogonal sum** is the product of the saturated sets of
its components. -/
@[simp]
theorem mem_saturatedSet_pi_iff :
    x ∈ (pi P).saturatedSet (Base.pi b) μ ↔ ∀ k, x k ∈ (P k).saturatedSet (b k) (μ k) := by
  simp only [mem_saturatedSet_iff, Subtype.forall, Subgroup.mk_smul]
  refine ⟨fun h k w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have := rootLE_pi_iff.mp (h (Equiv.piAut P (Pi.mulSingle k w)) ?_) k
    · simpa using this
    · rw [weylGroup_pi]
      exact Subgroup.mem_map_of_mem _ ((Subgroup.mulSingle_mem_pi _ _).mpr fun _ ↦ hw)
  · rw [weylGroup_pi] at hw
    obtain ⟨f, hf, rfl⟩ := hw
    rw [Equiv.piAut_smul, rootLE_pi_iff]
    exact fun k ↦ h k _ (hf k (Set.mem_univ k))

/-- **String lengths in an orthogonal sum.** If the components of `x` at the factors other than `k`
lie in the saturated sets of those of `μ`, then the string of a root of the factor `k` through `x`
is as long as its string through `x k` in this factor. -/
theorem saturatedStringLength_pi {k : κ}
    (h : ∀ l ≠ k, x l ∈ (P l).saturatedSet (b l) (μ l)) (i : ι k) :
    (pi P).saturatedStringLength (Base.pi b) μ x ⟨k, i⟩ =
      (P k).saturatedStringLength (b k) (μ k) (x k) i := by
  rw [saturatedStringLength_def, saturatedStringLength_def]
  refine congrArg sSup (Set.ext fun n ↦ mem_saturatedSet_pi_iff.trans ⟨fun hn ↦ ?_, fun hn l ↦ ?_⟩)
  · simpa using hn k
  · obtain rfl | hl := eq_or_ne l k
    · simpa using hn
    · simpa [Pi.single_eq_of_ne hl] using h l hl

end Weight

section Coweight

variable {μ y : ∀ k, N k}

/-- **The saturated set of a coweight of an orthogonal sum** is the product of the saturated sets of
its components. -/
@[simp]
theorem mem_saturatedSet_flip_pi_iff :
    y ∈ (pi P).flip.saturatedSet (Base.pi b).flip μ ↔
      ∀ k, y k ∈ (P k).flip.saturatedSet (b k).flip (μ k) :=
  Base.flip_pi_induction b (p := fun Q c ↦ y ∈ Q.saturatedSet c μ ↔ _) mem_saturatedSet_pi_iff

/-- **String lengths of coweights in an orthogonal sum.** If the components of `y` at the factors
other than `k` lie in the saturated sets of those of `μ`, then the string of a root of the factor
`k` through `y` is as long as its string through `y k` in this factor. -/
theorem saturatedStringLength_flip_pi {k : κ}
    (h : ∀ l ≠ k, y l ∈ (P l).flip.saturatedSet (b l).flip (μ l)) (i : ι k) :
    (pi P).flip.saturatedStringLength (Base.pi b).flip μ y ⟨k, i⟩ =
      (P k).flip.saturatedStringLength (b k).flip (μ k) (y k) i :=
  Base.flip_pi_induction b (p := fun Q c ↦ Q.saturatedStringLength c μ y ⟨k, i⟩ = _)
    (saturatedStringLength_pi h i)

end Coweight

end RootPairing
