/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.ChevalleyTwist

/-!
# The Chevalley twist of `V(λ)`

Let `^ωV(λ)` be the vector space `V(λ)` with `u ∈ U` acting as `ω(u)`, where `ω` is the Chevalley
involution. The highest vector `u_λ`, seen in `^ωV(λ)`, is a lowest vector `ξ` of weight `-λ`: it is
killed by every `Fᵢ` and generates `^ωV(λ)`. For generic `q` the weights of `^ωV(λ)` lie in
`-λ + Q⁺`.

For generic `q` the module `^ωV(λ)` is integrable, by `isIntegrable_irreducibleIntegrable` and
`isIntegrable_chevalleyTwist_iff`, but in general it is not in Kashiwara's category `O_int`. If the
index set is finite, it is in `O_int` exactly when `V(λ)` is finite-dimensional.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwist_highestVector_mem_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_smul_chevalleyTwist_highestVector`,
  `TauCeti.QuantizedEnvelopingAlgebra.span_chevalleyTwist_highestVector`: the lowest vector.
* `add_mem_closure_of_weightSpace_chevalleyTwist_irreducibleIntegrable_ne_bot`, in the namespace
  `TauCeti.QuantizedEnvelopingAlgebra`: the weights of `^ωV(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.inOint_chevalleyTwist_irreducibleIntegrable_iff`: `^ωV(λ)`
  lies in `O_int` exactly when `V(λ)` is finite-dimensional.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.4.
* H. Bao, W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  1731–1738, §2.2.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

/-- The lowest vector `ξ = u_λ` of `^ωV(λ)` has weight `-λ`. -/
theorem chevalleyTwist_highestVector_mem_weightSpace :
    chevalleyTwist D q _ (highestVector D q lam) ∈
      weightSpace D q (ChevalleyTwist D q (IrreducibleIntegrable D q lam)) (-lam) := by
  rw [chevalleyTwist_mem_weightSpace_iff, neg_neg]
  exact highestVector_mem_weightSpace

/-- The lowest vector `ξ = u_λ` of `^ωV(λ)` is killed by every `Fᵢ`. -/
theorem f_smul_chevalleyTwist_highestVector (i : ι) :
    f D q i • chevalleyTwist D q _ (highestVector D q lam) = 0 := by
  simp

/-- The lowest vector `ξ = u_λ` generates `^ωV(λ)`. -/
theorem span_chevalleyTwist_highestVector :
    Submodule.span (QuantizedEnvelopingAlgebra D q)
      {chevalleyTwist D q _ (highestVector D q lam)} = ⊤ :=
  span_singleton_chevalleyTwist_eq_top_iff.mpr span_highestVector

/-- For generic `q`, the weights of `^ωV(λ)` lie in `-λ + Q⁺`: if `^ωV(λ)_μ ≠ 0` then `μ + λ` is a
sum of simple roots. -/
theorem add_mem_closure_of_weightSpace_chevalleyTwist_irreducibleIntegrable_ne_bot
    (hq : IsGenericQuantumParameter q) {μ : X}
    (h : weightSpace D q (ChevalleyTwist D q (IrreducibleIntegrable D q lam)) μ ≠ ⊥) :
    μ + lam ∈ AddSubmonoid.closure (Set.range D.root) := by
  rw [add_comm, ← sub_neg_eq_add]
  exact sub_mem_closure_of_weightSpace_irreducibleIntegrable_ne_bot hq <|
    weightSpace_chevalleyTwist_eq_bot_iff.not.mp h

/-- **When `^ωV(λ)` lies in `O_int`.** Let the index set be finite and `q` generic. Then the
Chevalley twist of `V(λ)` lies in `O_int` exactly when `V(λ)` is finite-dimensional. -/
theorem inOint_chevalleyTwist_irreducibleIntegrable_iff [Finite ι]
    (hq : IsGenericQuantumParameter q) :
    InOint D q (ChevalleyTwist D q (IrreducibleIntegrable D q lam)) ↔
      Module.Finite K (IrreducibleIntegrable D q lam) :=
  inOint_chevalleyTwist_iff_finite_of_span_singleton_eq_top hq highestVector_mem_weightSpace
    e_smul_highestVector span_highestVector

end TauCeti.QuantizedEnvelopingAlgebra
