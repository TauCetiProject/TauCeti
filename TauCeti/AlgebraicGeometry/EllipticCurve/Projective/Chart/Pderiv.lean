/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Basic

import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Partial derivatives on the charts of the projective Weierstrass cubic

Let `W'` be a Weierstrass curve over a commutative ring `R`, with homogeneous Weierstrass polynomial
`W(X₀, X₁, X₂)`. This file studies where the classes of the partial derivatives `∂W/∂Xⱼ` in the ring
`ChartRing W' i` of the chart `D₊(Xᵢ)` vanish. There is no condition on the discriminant.

## Main results

* `WeierstrassCurve.Projective.mk_pderiv_mem_of_forall_ne`: Euler's relation on the chart `D₊(Xᵢ)`:
  an ideal containing `∂W/∂Xⱼ` for all `j ≠ i` contains `∂W/∂Xᵢ`.
* `WeierstrassCurve.Projective.mk_pderiv_two_notMem_of_chartPoint_two_mem`: on the chart `D₊(Y)`,
  the derivative `∂W/∂Z` does not vanish at a point where `Z` vanishes.
-/

public section

open MvPolynomial

namespace WeierstrassCurve.Projective

variable {R : Type*} [CommRing R] (W' : Projective R)

/-- **Euler's relation on a chart.** On the chart `D₊(Xᵢ)`, an ideal containing the partial
derivatives `∂W/∂Xⱼ` with `j ≠ i` contains `∂W/∂Xᵢ` as well. -/
theorem mk_pderiv_mem_of_forall_ne {i : Fin 3} {P : Ideal (W'.ChartRing i)}
    (h : ∀ j ≠ i, Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation i)))
      (pderiv j W'.polynomial) ∈ P) (j : Fin 3) :
    Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation i))) (pderiv j W'.polynomial) ∈
      P := by
  obtain rfl | hj := eq_or_ne j i
  swap
  · exact h j hj
  let π := Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation j)))
  have hW : π W'.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, W'.chartRelation_zero j⟩)
  have hX : π (X j) = 1 := (W'.chartPoint_apply j j).symm.trans (W'.chartPoint_self j)
  have := congrArg π W'.isHomogeneous_polynomial.sum_X_mul_pderiv
  rw [map_sum, map_nsmul, hW, smul_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), map_mul,
    hX, one_mul, add_eq_zero_iff_eq_neg] at this
  rw [this]
  exact neg_mem (sum_mem fun k hk ↦ map_mul π _ _ ▸
    P.mul_mem_left _ (h k (Finset.ne_of_mem_erase hk)))

/-- On the chart `D₊(Y)`, the partial derivative `∂W/∂Z` does not vanish at a point where `Z`
vanishes. -/
theorem mk_pderiv_two_notMem_of_chartPoint_two_mem {P : Ideal (W'.ChartRing 1)} (hP : P ≠ ⊤)
    (hz : W'.chartPoint 1 2 ∈ P) :
    Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation 1))) (pderiv 2 W'.polynomial) ∉
      P := by
  -- the equation gives `X³ = 0` there, and `∂W/∂Z` is `Y² = 1` up to a multiple of `X`
  let φ := algebraMap R (W'.ChartRing 1)
  let x := W'.chartPoint 1 0
  let z := W'.chartPoint 1 2
  have hy : W'.chartPoint 1 1 = 1 := W'.chartPoint_self 1
  have h := W'.equation_chartPoint 1
  rw [equation_iff, hy] at h
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h
  have hx : x ^ 3 ∈ P := by
    have hx3 : x ^ 3 = (1 + φ W'.a₁ * x + φ W'.a₃ * z - φ W'.a₂ * x ^ 2 - φ W'.a₄ * x * z -
        φ W'.a₆ * z ^ 2) * z := by
      linear_combination -h
    exact hx3 ▸ P.mul_mem_left _ hz
  have hd : Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation 1)))
      (pderiv 2 W'.polynomial) = 1 + ((φ W'.a₁ - φ W'.a₂ * x) * x +
        (φ (2 * W'.a₃) - φ (2 * W'.a₄) * x - φ (3 * W'.a₆) * z) * z) := by
    have h2 := W'.polynomialZ_eq
    rw [polynomialZ] at h2
    -- the structure map of the chart ring is the quotient map applied to constants, by definition
    have hC (r : R) : Ideal.Quotient.mk (Ideal.span (Set.range (W'.chartRelation 1))) (C r) = φ r :=
      rfl
    rw [h2]
    simp only [map_add, map_sub, map_mul, map_pow, ← chartPoint_apply, hy, hC]
    ring
  rw [hd]
  -- modulo `P` this is `1 + u x` with `x ^ 3 = 0`, and `1 + (u x) ^ 3` is a multiple of `1 + u x`
  intro hmem
  let u := φ W'.a₁ - φ W'.a₂ * x
  let v := φ (2 * W'.a₃) - φ (2 * W'.a₄) * x - φ (3 * W'.a₆) * z
  refine hP (P.eq_top_iff_one.mpr ?_)
  rw [show (1 : W'.ChartRing 1) = (1 - u * x + (u * x) ^ 2) * (1 + (u * x + v * z)) -
    (1 - u * x + (u * x) ^ 2) * v * z - u ^ 3 * x ^ 3 by ring]
  exact sub_mem (sub_mem (P.mul_mem_left _ hmem) (P.mul_mem_left _ hz)) (P.mul_mem_left _ hx)

end WeierstrassCurve.Projective
