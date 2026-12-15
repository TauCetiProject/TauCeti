/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GaugeChart.Basic
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Minors

/-!
# The effective Jacobian bound of the polynomial gauge charts

Let `J` be the ideal of `5 × 5` minors of the Jacobian matrix of the five equations
`G₁, …, G₅` of a polynomial gauge chart (`TauCeti.GaugeChart.equations`) in its eight parameters.
In the chart of shape `t^(2,1)` (respectively `t^(1,2)`) let `B` be the polynomial ring with the
starred coordinate `u = e₁₁*` (respectively `d = e₂₂*`) inverted, and in the chart of shape
`w t^(2,1)` the polynomial ring itself. When `2` is a unit, `p³` lies in `(G₁, …, G₅) + J`
in `B`, and in the two outer charts even `p²` lies in `J` (BHHMS23, Lemma 4.2.3). This is the
input to the effective approximation of solutions of the chart equations by Elkik's method, with
a loss of three powers of `p`.

The first four equations are `X (solved i)` plus a polynomial in `u`, `d`, `x`, `y`, and `G₅`
involves only `u`, `d`, `x`, `y`; so the minor through the columns `solved 0, …, solved 3, k` is
`∂G₅/∂k`, and every partial derivative of `G₅` lies in `J`. The bounds then come from two
polynomial identities. In the outer chart of shape `t^(2,1)`, `G₅ = u H` with
`H = x (c x y - 2 p)` and `c = (a - 1) (a - 2)`, and `p H_x + c y (x H_x - 2 y H_y) = -2 p²`.
In the middle chart `G₅ = F = (x y + p) (c x y + p)` with `c = middleCoeff a`, and
`(2 c (1 + c) x y + p (1 - c)²) F - (c (1 + c) x y + p (1 + c²)) x F_x = p³ (1 - c)²`.

## Main results

* `TauCeti.GaugeChart.pderiv_mem_jacobianMinorsIdeal`: every partial derivative of `G₅` lies in
  the minor ideal.
* `TauCeti.GaugeChart.C_sq_mul_X_mem_jacobianMinorsIdeal_t21`,
  `TauCeti.GaugeChart.C_sq_mul_X_mem_jacobianMinorsIdeal_t12`: `p² u ∈ J`, respectively
  `p² d ∈ J`, in the outer charts.
* `TauCeti.GaugeChart.C_pow_three_mem_ideal_sup_jacobianMinorsIdeal_wt21`:
  `p³ ∈ (G₁, …, G₅) + J` in the middle chart.
* `TauCeti.GaugeChart.apply_C_pow_three_mem_map_ideal_sup_jacobianMinorsIdeal`: in every chart,
  `p³ ∈ (G₁, …, G₅) + J` after any ring homomorphism inverting the coordinate
  `invertedCoordinate w`.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod `p` cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128; arXiv:2009.03127v7,
  Lemma 4.2.3 (p. 31).
* R. Elkik, *Solutions d'équations à coefficients dans un anneau hensélien*, Ann. Sci. École
  Norm. Sup. (4) 6 (1973), §0.2.
-/

public section

namespace TauCeti.GaugeChart

open MvPolynomial

variable {O : Type*} [CommRing O]

/-- The coordinate inverted in the Jacobian bound: the starred coordinate dividing `G₅`, namely
`u = e₁₁*` for `t^(2,1)` and `d = e₂₂*` for `t^(1,2)`, and `1` for `w t^(2,1)`, where nothing
is inverted. -/
noncomputable def invertedCoordinate : Shape → MvPolynomial Param O
  | .t21 => X .u
  | .wt21 => 1
  | .t12 => X .d

@[simp] theorem invertedCoordinate_t21 : (invertedCoordinate .t21 : MvPolynomial Param O) = X .u :=
  (rfl)

@[simp] theorem invertedCoordinate_wt21 : (invertedCoordinate .wt21 : MvPolynomial Param O) = 1 :=
  (rfl)

@[simp] theorem invertedCoordinate_t12 : (invertedCoordinate .t12 : MvPolynomial Param O) = X .d :=
  (rfl)

/-- The first four chart equations are triangular in the coordinates `solved j`:
`∂G_{i+1}/∂(solved j)` is `1` for `j = i` and `0` otherwise. -/
theorem pderiv_solved_equations_castSucc (w : Shape) (a p : O) (i j : Fin 4) :
    pderiv (.solved j) (equations w a p i.castSucc) = if i = j then 1 else 0 := by
  cases w <;> fin_cases i <;> fin_cases j <;>
    simp [equations_t21, equations_wt21, equations_t12, pderiv_X]

/-- The last chart equation `G₅` does not involve the coordinates `solved j`. -/
theorem pderiv_solved_equations_four (w : Shape) (a p : O) (j : Fin 4) :
    pderiv (.solved j) (equations w a p 4) = 0 := by
  cases w <;> simp [pderiv_X]

/-- Every partial derivative of the last chart equation `G₅` is a `5 × 5` minor of the Jacobian
matrix, the one through the columns `solved 0, …, solved 3` and `k`. -/
theorem pderiv_mem_jacobianMinorsIdeal (w : Shape) (a p : O) (k : Param) :
    pderiv k (equations w a p 4) ∈ jacobianMinorsIdeal (equations w a p) Finset.univ := by
  have h := prod_pderiv_mul_pderiv_mem_jacobianMinorsIdeal (equations w a p) Param.solved k
    (fun i j hji => by simpa [hji.ne'] using pderiv_solved_equations_castSucc w a p i j)
    (pderiv_solved_equations_four w a p)
  simpa [pderiv_solved_equations_castSucc] using h

/-- The identity behind both outer-chart bounds. For distinct variables `v`, `s`, `t` let
`F = v s (c s t - 2 p)`. Then `p F_s + c t (s F_s - 2 t F_t) = -2 p² v`, so when `2` is a unit,
every ideal containing both partial derivatives `F_s` and `F_t` contains `p² v`. -/
private theorem C_sq_mul_X_mem_of_pderiv_mem {σ : Type*} {v s t : σ} (hvs : v ≠ s) (hvt : v ≠ t)
    (hst : s ≠ t) (c : O) {p : O} (h2 : IsUnit (2 : O)) {I : Ideal (MvPolynomial σ O)}
    (hs : pderiv s (X v * X s * (C c * (X s * X t) - C (2 * p))) ∈ I)
    (ht : pderiv t (X v * X s * (C c * (X s * X t) - C (2 * p))) ∈ I) :
    C (p ^ 2) * X v ∈ I := by
  set Ds := pderiv s (X v * X s * (C c * (X s * X t) - C (2 * p)))
  set Dt := pderiv t (X v * X s * (C c * (X s * X t) - C (2 * p)))
  have e : C 2 * (C (p ^ 2) * X v) = -(C p * Ds + C c * X t * (X s * Ds - 2 * X t * Dt)) := by
    simp only [Ds, Dt, Derivation.leibniz, map_sub, pderiv_X_self, pderiv_X_of_ne hvs,
      pderiv_X_of_ne hvt, pderiv_X_of_ne hst, pderiv_X_of_ne hst.symm, derivation_C, smul_eq_mul]
    simp only [C_mul, C_pow, map_ofNat]
    ring
  rw [← Ideal.unit_mul_mem_iff_mem I (h2.map C), e]
  exact I.neg_mem (I.add_mem (I.mul_mem_left _ hs) (I.mul_mem_left _
    (I.sub_mem (I.mul_mem_left _ hs) (I.mul_mem_left _ ht))))

/-- **Jacobian bound in the chart of shape `t^(2,1)`.** When `2` is a unit, `p² u` lies in the
ideal of `5 × 5` minors of the Jacobian matrix, so `p²` does once `u = e₁₁*` is inverted. -/
theorem C_sq_mul_X_mem_jacobianMinorsIdeal_t21 (a : O) {p : O} (h2 : IsUnit (2 : O)) :
    C (p ^ 2) * X .u ∈ jacobianMinorsIdeal (equations .t21 a p) Finset.univ := by
  have hx := pderiv_mem_jacobianMinorsIdeal .t21 a p .x
  have hy := pderiv_mem_jacobianMinorsIdeal .t21 a p .y
  -- `G₅ = u x (c x y - 2 p)` with `c = (a - 1) (a - 2)`.
  rw [equations_four, factor21_t21, factor30_t21] at hx hy
  exact C_sq_mul_X_mem_of_pderiv_mem (by simp) (by simp) (by simp) _ h2 hx hy

/-- **Jacobian bound in the chart of shape `t^(1,2)`.** When `2` is a unit, `p² d` lies in the
ideal of `5 × 5` minors of the Jacobian matrix, so `p²` does once `d = e₂₂*` is inverted. -/
theorem C_sq_mul_X_mem_jacobianMinorsIdeal_t12 (a : O) {p : O} (h2 : IsUnit (2 : O)) :
    C (p ^ 2) * X .d ∈ jacobianMinorsIdeal (equations .t12 a p) Finset.univ := by
  have hx := pderiv_mem_jacobianMinorsIdeal .t12 a p .x
  have hy := pderiv_mem_jacobianMinorsIdeal .t12 a p .y
  -- `G₅ = d y (c y x - 2 p)` with `c = a (a + 1)`.
  rw [equations_four, factor21_t12, factor30_t12, mul_comm (X Param.x) (X Param.y)] at hx hy
  exact C_sq_mul_X_mem_of_pderiv_mem (by simp) (by simp) (by simp) _ h2 hy hx

/-- **Jacobian bound in the chart of shape `w t^(2,1)`.** When `2` is a unit, `p³` lies in the
sum of the chart ideal and the ideal of `5 × 5` minors of the Jacobian matrix. -/
theorem C_pow_three_mem_ideal_sup_jacobianMinorsIdeal_wt21 (a : O) {p : O} (h2 : IsUnit (2 : O)) :
    C (p ^ 3) ∈ ideal .wt21 a p ⊔ jacobianMinorsIdeal (equations .wt21 a p) Finset.univ := by
  set I := ideal .wt21 a p ⊔ jacobianMinorsIdeal (equations .wt21 a p) Finset.univ
  set c := middleCoeff a
  have hF : equations .wt21 a p 4 ∈ I := Ideal.mem_sup_left (equations_mem_ideal _ _ _ 4)
  have hx : pderiv .x (equations .wt21 a p 4) ∈ I :=
    Ideal.mem_sup_right (pderiv_mem_jacobianMinorsIdeal .wt21 a p .x)
  -- With `F = (x y + p) (c x y + p)`:
  -- `(2 c (1 + c) x y + p (1 - c)²) F - (c (1 + c) x y + p (1 + c²)) x F_x = p³ (1 - c)²`.
  have e : C ((1 - c) ^ 2) * C (p ^ 3) =
      (C (2 * c * (1 + c)) * (X .x * X .y) + C (p * (1 - c) ^ 2)) * equations .wt21 a p 4 -
        (C (c * (1 + c)) * (X .x * X .y) + C (p * (1 + c ^ 2))) *
          (X .x * pderiv .x (equations .wt21 a p 4)) := by
    simp only [c, equations_four, factor21_wt21, factor30_wt21, Derivation.leibniz, map_add,
      pderiv_X_self, pderiv_X_of_ne (show Param.y ≠ Param.x by simp), derivation_C, smul_eq_mul]
    simp only [C_mul, C_add, C_sub, C_1, C_pow, map_ofNat]
    ring
  have hu : IsUnit (C ((1 - c) ^ 2) : MvPolynomial Param O) :=
    (isUnit_one_sub_middleCoeff a h2).pow 2 |>.map C
  rw [← Ideal.unit_mul_mem_iff_mem I hu, e]
  exact I.sub_mem (I.mul_mem_left _ hF) (I.mul_mem_left _ (I.mul_mem_left _ hx))

/-- **Effective Jacobian bound** (BHHMS23, Lemma 4.2.3). When `2` is a unit, `p³` lies in the
sum of the chart ideal and the ideal of `5 × 5` minors of the Jacobian matrix after any ring
homomorphism `φ` inverting `invertedCoordinate w`, for instance the localization of the
polynomial ring at that coordinate. -/
theorem apply_C_pow_three_mem_map_ideal_sup_jacobianMinorsIdeal {B : Type*} [CommRing B]
    (w : Shape) (a : O) {p : O} (h2 : IsUnit (2 : O)) (φ : MvPolynomial Param O →+* B)
    (hφ : IsUnit (φ (invertedCoordinate w))) :
    φ (C (p ^ 3)) ∈ (ideal w a p ⊔ jacobianMinorsIdeal (equations w a p) Finset.univ).map φ := by
  set I := ideal w a p ⊔ jacobianMinorsIdeal (equations w a p) Finset.univ
  -- In the outer charts, `p² · (inverted coordinate)` already lies in the minor ideal.
  have outer (h : C (p ^ 2) * invertedCoordinate w ∈ I) : φ (C (p ^ 3)) ∈ I.map φ := by
    have h' := Ideal.mem_map_of_mem φ h
    rw [map_mul, Ideal.mul_unit_mem_iff_mem _ hφ] at h'
    simpa [pow_succ', ← mul_assoc] using (I.map φ).mul_mem_left (φ (C p)) h'
  cases w with
  | t21 => exact outer (Ideal.mem_sup_right (C_sq_mul_X_mem_jacobianMinorsIdeal_t21 a h2))
  | wt21 => exact Ideal.mem_map_of_mem φ (C_pow_three_mem_ideal_sup_jacobianMinorsIdeal_wt21 a h2)
  | t12 => exact outer (Ideal.mem_sup_right (C_sq_mul_X_mem_jacobianMinorsIdeal_t12 a h2))

end TauCeti.GaugeChart
