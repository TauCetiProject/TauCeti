/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer

/-!
# Symmetrizers under extension of scalars

Let `P` be a crystallographic root pairing over a ring `R` of characteristic zero, on `M` and `N`
with `N` finite and free, and let `S` be an `R`-algebra of characteristic zero with
`algebraMap R S` injective. The extension of scalars `P.baseChange S` has the same symmetrizers as
`P` (`RootPairing.isSymmetrizer_baseChange_iff`), because it has the same integral pairing values.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [Module.Free R N] [Module.Finite R N]

/-- The symmetrizers of the extension of scalars are the symmetrizers of the root pairing. -/
@[simp]
theorem isSymmetrizer_baseChange_iff [CharZero R] [CharZero S] [P.IsCrystallographic]
    {d : ι → ℕ} : (P.baseChange S).IsSymmetrizer d ↔ P.IsSymmetrizer d := by
  refine ⟨fun hd ↦ ⟨hd.pos, fun i j ↦ ?_⟩, fun hd ↦ ⟨hd.pos, fun i j ↦ ?_⟩⟩
  · simpa only [baseChange_pairingIn] using hd.mul_pairingIn i j
  · simpa only [baseChange_pairingIn] using hd.mul_pairingIn i j

end RootPairing
