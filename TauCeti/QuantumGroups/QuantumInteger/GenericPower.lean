/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Basic

/-!
# Generic quantum parameters and their powers

A parameter with a generic positive power is itself generic. For a Cartan datum this passes from
one of the parameters `qᵢ = q ^ dᵢ` to `q`.

## Main results

* `TauCeti.IsGenericQuantumParameter.of_pow`: if `q ^ k` is generic and `k ≠ 0`, then `q` is
  generic.
-/

public section

namespace TauCeti

variable {M₀ : Type*} [MonoidWithZero M₀]

/-- An element with a generic power `q ^ k`, `k ≠ 0`, is generic. The converse is
`IsGenericQuantumParameter.pow`. -/
theorem IsGenericQuantumParameter.of_pow {q : M₀} {k : ℕ} (hk : k ≠ 0)
    (hq : IsGenericQuantumParameter (q ^ k)) : IsGenericQuantumParameter q :=
  isGenericQuantumParameter_iff.2 ⟨ne_zero_pow hk hq.ne_zero, fun n hn hpow =>
    hq.pow_ne_one hn (by rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow])⟩

end TauCeti
