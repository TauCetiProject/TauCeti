/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Defs

/-!
# Proportional roots

If two roots of a finite root pairing are proportional, `α = t • β`, then their coroots are
proportional in the other direction, `β^∨ = t • α^∨` (Mathlib's
`RootPairing.coroot_eq_smul_coroot_iff`), and so the two roots have the same reflection. In a
nonreduced root pairing this identifies the reflections at `α` and `2α`. The pairings of `α` with
the coroots are `t` times those of `β`.

## Main results

* `RootPairing.pairing_eq_mul_of_root_eq_smul`: if `α = t • β`, then `⟨α, γ^∨⟩ = t ⟨β, γ^∨⟩`.
* `RootPairing.reflection_eq_of_root_eq_smul`: proportional roots have the same reflection.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The pairing is homogeneous in the root: if `α = t • β`, then `⟨α, γ^∨⟩ = t ⟨β, γ^∨⟩` for every
coroot `γ^∨`. -/
theorem pairing_eq_mul_of_root_eq_smul {i j : ι} {t : R} (h : P.root i = t • P.root j) (k : ι) :
    P.pairing i k = t * P.pairing j k := by
  rw [← P.root_coroot_eq_pairing, h, map_smul, LinearMap.smul_apply, P.root_coroot_eq_pairing,
    smul_eq_mul]

/-- Proportional roots have the same reflection: if `α = t • β`, then the coroot of `β` is
`t` times that of `α`, and `s_α = s_β`. -/
theorem reflection_eq_of_root_eq_smul [Finite ι] [HasUniqueDiv M] [HasUniqueDiv N] {i j : ι}
    {t : R} (h : P.root i = t • P.root j) : P.reflection i = P.reflection j := by
  have hc : P.coroot j = t • P.coroot i := coroot_eq_smul_coroot_iff.mpr h
  ext x
  simp [reflection_apply, coroot', h, hc, smul_smul, mul_comm]

end RootPairing
