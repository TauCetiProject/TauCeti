/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Plucker
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.Order.Hom.PowersetCard
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Checks for the Plücker map

The point of the chart of `G(2, A⁴)` indexed by the first two basis vectors with quotient matrix
`((1, 0, a, b), (0, 1, c, d))` has Plücker coordinates `(1 : c : d : -a : -b : ad - bc)`, and these
satisfy the Plücker relation `p₁₂ p₃₄ - p₁₃ p₂₄ + p₁₄ p₂₃ = 0`.

`TauCeti.plucker_fin_two_graph` computes the tuple as sorted maximal minors using
`TauCeti.plucker` and `Set.powersetCard.ofLtPair`;
`TauCeti.Grassmannian.exteriorPower_map_two_mulVecLin`
computes it via the exterior-power map and proves the relation.
-/

public section

namespace TauCeti.Grassmannian

variable {A : Type*} [CommRing A]

/-- **The Plücker coordinates of a point of `G(2, A⁴)`.** The quotient `q : A⁴ → A²` with matrix
`((1, 0, a, b), (0, 1, c, d))`, the point of the chart indexed by the first two basis vectors,
has `⋀² q (eᵢ ∧ eⱼ) = pᵢⱼ f₁ ∧ f₂` with
`(p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄) = (1, c, d, -a, -b, ad - bc)`, and these satisfy the Plücker
relation `p₁₂ p₃₄ - p₁₃ p₂₄ + p₁₄ p₂₃ = 0`. By
`Module.Grassmannian.toSubmodule_plucker_ofSurjective`, the Plücker point of `ker q` is the kernel
of `⋀² q`, the linear form with these coordinates. Without the signs of the exterior power, the
coordinates `(1, c, d, a, b, ad - bc)` would give `2(ad - bc)` in the relation. -/
theorem exteriorPower_map_two_mulVecLin (a b c d : A) :
    let q := (!![1, 0, a, b; 0, 1, c, d] : Matrix (Fin 2) (Fin 4) A).mulVecLin
    let e : Fin 4 → Fin 4 → A := fun i ↦ Pi.single i 1
    let w := exteriorPower.ιMulti A 2 ![(Pi.single 0 1 : Fin 2 → A), Pi.single 1 1]
    exteriorPower.map 2 q (exteriorPower.ιMulti A 2 ![e 0, e 1]) = (1 : A) • w ∧
      exteriorPower.map 2 q (exteriorPower.ιMulti A 2 ![e 0, e 2]) = c • w ∧
      exteriorPower.map 2 q (exteriorPower.ιMulti A 2 ![e 0, e 3]) = d • w ∧
      exteriorPower.map 2 q (exteriorPower.ιMulti A 2 ![e 1, e 2]) = (-a) • w ∧
      exteriorPower.map 2 q (exteriorPower.ιMulti A 2 ![e 1, e 3]) = (-b) • w ∧
      exteriorPower.map 2 q (exteriorPower.ιMulti A 2 ![e 2, e 3]) = (a * d - b * c) • w ∧
      1 * (a * d - b * c) - c * (-b) + d * (-a) = 0 := by
  intro q e w
  let P : Matrix (Fin 2) (Fin 4) A := !![1, 0, a, b; 0, 1, c, d]
  -- the `j`-th column of `P` gives `q (e j)`
  have hcol (j : Fin 4) : q (e j) = ∑ i, P i j • (Pi.single i 1 : Fin 2 → A) := by
    ext l
    fin_cases l <;> simp [q, e, P, Matrix.mulVec, dotProduct, Pi.single_apply]
  -- `⋀² q (eᵢ ∧ eⱼ)` is the `2 × 2` minor of `P` on the columns `i, j`
  have key (i j : Fin 4) : exteriorPower.map 2 q (exteriorPower.ιMulti A 2 ![e i, e j]) =
      (P 0 i * P 1 j - P 1 i * P 0 j) • w := by
    rw [exteriorPower.map_apply_ιMulti_two, hcol, hcol, ← Matrix.det_fin_two_of]
    convert exteriorPower.ιMulti_sum_smul !![P 0 i, P 1 i; P 0 j, P 1 j] ![_, _] using 2
    ext l : 1
    fin_cases l <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by ring⟩ <;> rw [key] <;> congr 1 <;> simp [P, mul_comm]

open Set.powersetCard in
/-- On the `p12 = 1` quotient graph chart, the Plücker coordinates in order
`p12, p13, p14, p23, p24, p34` are `1, c, d, -a, -b, a * d - b * c`.
The label `pij` uses one-indexed columns `i, j`; the statement indexes it via
`ofLtPair` at the zero-indexed pair `(i - 1, j - 1)`.
For the chart convention, see [Nitsure, Construction of Hilbert and Quot Schemes]
(https://arxiv.org/abs/math/0504590), §1. -/
theorem _root_.TauCeti.plucker_fin_two_graph {R : Type*} [CommRing R] (a b c d : R) :
    (fun i : Fin 6 ↦ plucker (Matrix.row !![1, 0, a, b; 0, 1, c, d])
      ((ofLtPair (I := Fin 4))
        (![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
           ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩] i))) =
      ![1, c, d, -a, -b, a * d - b * c] := by
  funext i
  simp only [plucker_apply, Matrix.det_fin_two, Matrix.of_apply,
    coe_ofFinEmbEquiv_symm_ofLtPair, Matrix.row_apply]
  fin_cases i <;>
    simp only [Fin.reduceFinMk, Matrix.cons_val, one_mul, mul_one, mul_zero, zero_mul,
      sub_zero, zero_sub]

end TauCeti.Grassmannian
