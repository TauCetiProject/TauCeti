/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic

/-!
# The kernel of an invariant form

An invariant form `(·, ·)` of a root pairing satisfies `(α, α) ≠ 0` for every root `α`, but it can
be degenerate. If the root pairing has a base and the coefficient ring has no zero divisors, this
file proves that the kernel of the form meets the span of the roots only in `0`. The root pairing
need not be finite.

Mathlib's `RootPairing.disjoint_rootSpan_ker_rootForm` is the case of the canonical form of a finite
anisotropic root pairing over a domain, where no base is needed.

## Main results

* `RootPairing.InvariantForm.disjoint_rootSpan_ker_form`: the span of the roots and the kernel of an
  invariant form are disjoint.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

/-- **The kernel of an invariant form meets the span of the roots only in `0`**, for a root pairing
with a base over a ring without zero divisors. An invariant form satisfies `(α, α) ≠ 0` for every
root `α`. It need not be definite, and the root pairing need not be finite. -/
theorem InvariantForm.disjoint_rootSpan_ker_form [NoZeroDivisors R] (B : P.InvariantForm)
    (b : P.Base) : Disjoint (P.rootSpan R) (LinearMap.ker B.form) := by
  refine Submodule.disjoint_def.mpr fun v hv hker ↦ ?_
  obtain ⟨c, rfl⟩ := b.mem_rootSpan_iff_exists_sum_smul_root.mp hv
  have hform (w : M) : B.form w (∑ i ∈ b.support, c i • P.root i) = 0 := by
    have hsymm := B.symm.eq w (∑ i ∈ b.support, c i • P.root i)
    rw [RingHom.id_apply] at hsymm
    rw [hsymm, LinearMap.mem_ker.mp hker, LinearMap.zero_apply]
  have h0 : ∑ i ∈ b.support, (c i * B.form (P.root i) (P.root i)) • P.coroot i = 0 := by
    refine (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective (LinearMap.ext fun w ↦ ?_)
    rw [map_zero, LinearMap.zero_apply, ← mul_zero 2, ← hform w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, B.two_mul_apply_root, LinearMap.flip_apply]
    ring
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 := linearIndepOn_finset_iff.mp b.linearIndepOn_coroot _ h0 i hi
  rw [(mul_eq_zero.mp hi0).resolve_right (B.ne_zero i), zero_smul]

end RootPairing
