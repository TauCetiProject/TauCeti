/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.Order.Hom.PowersetCard

/-!
# Plücker coordinates on the two-row quotient graph chart

`Matrix.plucker_fin_two_graph` computes the six coordinates of the graph matrix on the
`p12 = 1` chart of the rank-two quotient Grassmannian of a free module of rank four.
The column pairs are read via `Set.powersetCard.ofLtPair`, and the ordered minors are
evaluated using `TauCeti.plucker` and `Matrix.det_fin_two`.
-/

public section

open Set.powersetCard
open scoped Matrix

namespace Matrix

/-- On the `p12 = 1` quotient graph chart, the Plücker coordinates in order
`p12, p13, p14, p23, p24, p34` are `1, c, d, -a, -b, a * d - b * c`.
The column pairs in the formula are zero-indexed. For the quotient graph chart convention,
see [Nitsure, Construction of Hilbert and Quot Schemes](https://arxiv.org/abs/math/0504590), §1. -/
theorem plucker_fin_two_graph {R : Type*} [CommRing R] (a b c d : R) :
    (fun i : Fin 6 ↦ TauCeti.plucker (Matrix.row !![1, 0, a, b; 0, 1, c, d])
      ((ofLtPair (I := Fin 4))
        (![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
           ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩] i))) =
      ![1, c, d, -a, -b, a * d - b * c] := by
  funext i
  simp only [TauCeti.plucker_apply, Matrix.det_fin_two, Matrix.of_apply,
    coe_ofFinEmbEquiv_symm_ofLtPair, Matrix.row_apply]
  fin_cases i <;>
    simp only [Fin.reduceFinMk, Matrix.cons_val, one_mul, mul_one, mul_zero, zero_mul,
      sub_zero, zero_sub]

end Matrix
