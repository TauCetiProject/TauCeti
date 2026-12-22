/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# When the antipode of a quantized enveloping algebra is an involution

The square of the antipode of `U_q(D)` multiplies `Eᵢ` and `Fᵢ` by powers of `qᵢ²`, where
`qᵢ = q^(dᵢ)`. For `q ≠ 0` these generators are nonzero, so the antipode is an involution if and
only if `qᵢ² = 1` for all `i`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.involutive_antipodeLinearEquiv_iff`: for `q ≠ 0`, the antipode
  is an involution if and only if `qᵢ² = 1` for all `i`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K}

/-- For `q ≠ 0`, the antipode of the quantized enveloping algebra is an involution if and only if
`qᵢ² = 1` for all `i`, where `qᵢ = q^(dᵢ)`. -/
theorem involutive_antipodeLinearEquiv_iff (hq : q ≠ 0) :
    Function.Involutive (antipodeLinearEquiv D q) ↔ ∀ i, (q ^ D.symmetrizer i) ^ 2 = 1 := by
  constructor
  · intro h i
    have hi := h (f D q i)
    rw [antipodeLinearEquiv_antipodeLinearEquiv_f] at hi
    exact smul_left_injective K ((f_eq_zero_iff D q i).not.2 hq) (by simpa using hi)
  · intro h x
    have hS : (antipodeSqEquiv D q).toAlgHom = AlgHom.id K _ := by
      apply hom_ext <;> intro a <;> simp [h, inv_pow]
    rw [antipodeLinearEquiv_antipodeLinearEquiv]
    exact AlgHom.congr_fun hS x

end TauCeti.QuantizedEnvelopingAlgebra
