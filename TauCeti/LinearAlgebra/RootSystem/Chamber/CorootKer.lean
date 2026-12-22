/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Base.Basic

/-!
# Dominant weights positive on some simple coroot

A dominant weight on which no simple coroot is positive is killed by every simple coroot, so by
every coroot. For a semisimple root datum such a weight is `0`; in general these weights are the
characters trivial on the coroots, which form `RootPairing.corootKer`.

## Main results

* `RootPairing.Base.exists_coroot'_pos_of_mem_dominantChamber`: a dominant weight outside
  `P.corootKer` is positive on some simple coroot.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [PartialOrder R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- A dominant weight that some coroot does not kill is positive on some simple coroot. -/
theorem exists_coroot'_pos_of_mem_dominantChamber {x : M} (hx : x ∈ dominantChamber P b)
    (hne : x ∉ P.corootKer) : ∃ i ∈ b.support, 0 < P.coroot' i x := by
  by_contra! h
  refine hne (mem_corootKer.mpr (P.coroot'_eq_zero_of_forall_mem_support b fun i hi ↦ ?_))
  exact (((mem_dominantChamber P b x).mp hx i hi).eq_of_not_lt (h i hi)).symm

end RootPairing.Base
