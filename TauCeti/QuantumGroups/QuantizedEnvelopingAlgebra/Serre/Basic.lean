/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Sum

import TauCeti.QuantumGroups.HalfAlgebra.Serre

/-!
# The quantum Serre relations in the quantized enveloping algebra

The quantum Serre elements lie in the radical of Lusztig's form when the quantum factorials
`[1 - aᵢⱼ]_(qᵢ)!` are nonzero (`TauCeti.serreSum_mem_halfRadical`), so the quantum Serre relations
hold among the `Eᵢ` and among the `Fᵢ` of `TauCeti.QuantizedEnvelopingAlgebra D q`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.4 and §3.1.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K) {i j : ι}

/-- The positive quantum Serre relation in `QuantizedEnvelopingAlgebra D q` for `i ≠ j`, when
`[1 - aᵢⱼ]_(qᵢ)! ≠ 0`. -/
theorem serreE_eq_zero (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (e D q) i j = 0 := by
  rw [← lift_serreSum_ι]
  exact freeAlgebraLift_e_eq_zero_of_mem_halfRadical (serreSum_mem_halfRadical D q hij hfac)

/-- The negative quantum Serre relation in `QuantizedEnvelopingAlgebra D q` for `i ≠ j`, when
`[1 - aᵢⱼ]_(qᵢ)! ≠ 0`. -/
theorem serreF_eq_zero (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    serreSum D q (f D q) i j = 0 := by
  rw [← lift_serreSum_ι]
  exact freeAlgebraLift_f_eq_zero_of_mem_halfRadical (serreSum_mem_halfRadical D q hij hfac)

end TauCeti.QuantizedEnvelopingAlgebra
