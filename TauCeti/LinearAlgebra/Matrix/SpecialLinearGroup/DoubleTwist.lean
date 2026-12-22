/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Chebyshev
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo

/-!
# Double-twist identities in `SL(2, R)`

Let `u, v ∈ SL(2, R)` over a commutative ring `R`, with `tr u = tr v = c`, and put
`t = tr (u v⁻¹)`. For `k : ℤ` and `m = ⌊k / 2⌋`, the **double-twist element** is
`W_k = (v u⁻¹) ^ m (v⁻¹ u) ^ m` for even `k` and `W_k = (v u⁻¹) ^ m (v u) (v⁻¹ u) ^ m` for odd `k`
(`Matrix.SpecialLinearGroup.doubleTwistElem`). With `v = ρ(a)` and `u = ρ(b)` for a representation
`ρ` of the free group on `a, b`, it is the image of the word `w_k` for which `a w_k ^ n = w_k ^ n b`
is the relation of the two-bridge presentation of the group of the double twist knot `J(k, 2n)`.

With the polynomials `Φ_k` of Macasieb–Petersen–van Luijk in Mathlib's normalization,
`Φ_{2j} = S_{j - 1}` and `Φ_{2j - 1} = S_{j - 1} - S_{j - 2}` (`TauCeti.doubleTwistPhi`), we prove,
over every commutative ring:

* `tr W_k = 2 + Φ_{-k}(t) (Φ_{k + 1}(t) - Φ_{k - 1}(t)) (c ^ 2 - 2 - t)`;
* `W_k u - v W_k = q_k • (u - v)` with `q_k = 1 - Φ_{-k}(t) Φ_{k - 1}(t) (c ^ 2 - 2 - t)`;
* `W_k ^ n u - v W_k ^ n = (S_{n - 1}(tr W_k) q_k - S_{n - 2}(tr W_k)) • (u - v)` for `n : ℤ`.

The last identity is the coordinate-free form of the Chebyshev recursion behind Riley's polynomial
of `J(k, 2n)`: it says that `v W_k ^ n = W_k ^ n u` exactly when the scalar multiple of `u - v` on
the right vanishes. At `k = 4` the first two identities read
`tr W_4 = 2 + t ^ 2 (t - 2) (t + 2 - c ^ 2)` and `q_4 = 1 - t (t - 1) (t + 2 - c ^ 2)`.

## Main definitions

* `TauCeti.doubleTwistPhi`: the polynomials `Φ_k`.
* `Matrix.SpecialLinearGroup.doubleTwistElem`: the double-twist element `W_k`.

## Main results

* `Matrix.mul_sub_mul_eq_smul_sub_of_trace_eq_of_det_eq_fin_two`: for `2 × 2` matrices `A`, `B`
  of equal trace and determinant, `M A - B M = (α + β tr A + δ det A) • (A - B)` for
  `M = α • 1 + β • (A + B) + δ • (B A)`.
* `Matrix.SpecialLinearGroup.coe_zpow_mul_sub_mul_eq_smul_fin_two`: if `w A - B w = q • (A - B)`
  for `w ∈ SL(2, R)`, then `w ^ n A - B w ^ n = (S_{n - 1}(tr w) q - S_{n - 2}(tr w)) • (A - B)`.
* `Matrix.SpecialLinearGroup.trace_doubleTwistElem`,
  `Matrix.SpecialLinearGroup.doubleTwistElem_mul_sub_mul` and
  `Matrix.SpecialLinearGroup.doubleTwistElem_zpow_mul_sub_mul`: the three identities above.
* `Matrix.SpecialLinearGroup.trace_doubleTwistElem_four`,
  `Matrix.SpecialLinearGroup.doubleTwistElem_four_mul_sub_mul`: the case `k = 4`.

## Implementation notes

The matrices `1`, `u + v` and `v u` span a module on which `M ↦ M u - v M` takes values in
`R • (u - v)` (`Matrix.mul_sub_mul_eq_smul_sub_of_trace_eq_of_det_eq_fin_two`). Writing the powers
of `v u⁻¹` and `v⁻¹ u` through Chebyshev polynomials
(`Matrix.SpecialLinearGroup.coe_zpow_eq_chebyshevS_fin_two`) puts `W_k` in that module, and its
coordinates give both the trace and the scalar `q_k`. This replaces the induction on `k` of the
reference.

## References

* M. L. Macasieb, K. L. Petersen, R. M. van Luijk, *On character varieties of two-bridge knot
  groups*, Proc. Lond. Math. Soc. (3) 103 (2011), Definition 3.2 (the polynomials `Φ_k`),
  equation (5) (the words `w_k`), Lemma 3.6 (the trace of `W_k`) and Proposition 3.7 (the
  scalars `q_k` and the recursion in `n`).
-/

public section

open Polynomial
open scoped MatrixGroups

namespace TauCeti

/-- The polynomials `Φ_k` of Macasieb–Petersen–van Luijk (Definition 3.2) in Mathlib's
normalization of the Chebyshev polynomials: `Φ_{2j} = S_{j - 1}` and
`Φ_{2j + 1} = S_j - S_{j - 1}`, with `S` the rescaled Chebyshev polynomials of the second kind
`Polynomial.Chebyshev.S`. -/
noncomputable def doubleTwistPhi (R : Type*) [CommRing R] (k : ℤ) : R[X] :=
  if k % 2 = 0 then Chebyshev.S R (k / 2 - 1)
  else Chebyshev.S R (k / 2) - Chebyshev.S R (k / 2 - 1)

variable {R : Type*} [CommRing R]

/-- `Φ_{2j} = S_{j - 1}`. -/
@[simp]
theorem doubleTwistPhi_two_mul (j : ℤ) : doubleTwistPhi R (2 * j) = Chebyshev.S R (j - 1) := by
  simp [doubleTwistPhi]

/-- `Φ_{2j + 1} = S_j - S_{j - 1}`. -/
@[simp]
theorem doubleTwistPhi_two_mul_add_one (j : ℤ) :
    doubleTwistPhi R (2 * j + 1) = Chebyshev.S R j - Chebyshev.S R (j - 1) := by
  have h : (2 * j + 1) / 2 = j := by omega
  simp [doubleTwistPhi, h]

end TauCeti

namespace Matrix

variable {R : Type*} [CommRing R]

/-- Let `A`, `B` be `2 × 2` matrices of equal trace and determinant. On the matrices
`M = α • 1 + β • (A + B) + δ • (B A)`, the map `M ↦ M A - B M` takes the value
`(α + β tr A + δ det A) • (A - B)`. -/
theorem mul_sub_mul_eq_smul_sub_of_trace_eq_of_det_eq_fin_two {A B : Matrix (Fin 2) (Fin 2) R}
    (htr : B.trace = A.trace) (hdet : B.det = A.det) (α β δ : R) :
    (α • 1 + β • (A + B) + δ • (B * A)) * A - B * (α • 1 + β • (A + B) + δ • (B * A)) =
      (α + β * A.trace + δ * A.det) • (A - B) := by
  -- Cayley–Hamilton: `A * A = tr A • A - det A • 1`, and the same for `B`.
  have hA := sq_eq_trace_smul_sub_det_smul_one_fin_two A
  have hB := sq_eq_trace_smul_sub_det_smul_one_fin_two B
  rw [sq] at hA hB
  rw [htr, hdet] at hB
  have hBAA : B * (A * A) = A.trace • (B * A) - A.det • B := by
    rw [hA, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  have hBBA : B * (B * A) = A.trace • (B * A) - A.det • A := by
    rw [← Matrix.mul_assoc, hB, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  linear_combination (norm := module) β • hA - β • hB + δ • hBAA - δ • hBBA

end Matrix

namespace Matrix.SpecialLinearGroup

open TauCeti

variable {R : Type*} [CommRing R]

/-- The double-twist element `W_k` of `u, v ∈ SL(2, R)`: with `m = k / 2 = ⌊k / 2⌋`, it is
`(v u⁻¹) ^ m (v⁻¹ u) ^ m` for even `k` and `(v u⁻¹) ^ m (v u) (v⁻¹ u) ^ m` for odd `k`. It is the
image of the word `w_k` of Macasieb–Petersen–van Luijk (equation (5)) under `a ↦ v`, `b ↦ u`. -/
def doubleTwistElem (u v : SL(2, R)) (k : ℤ) : SL(2, R) :=
  if k % 2 = 0 then (v * u⁻¹) ^ (k / 2) * (v⁻¹ * u) ^ (k / 2)
  else (v * u⁻¹) ^ (k / 2) * (v * u) * (v⁻¹ * u) ^ (k / 2)

/-- For even `k = 2 m`, `W_k = (v u⁻¹) ^ m (v⁻¹ u) ^ m`. -/
@[simp]
theorem doubleTwistElem_two_mul (u v : SL(2, R)) (m : ℤ) :
    doubleTwistElem u v (2 * m) = (v * u⁻¹) ^ m * (v⁻¹ * u) ^ m := by
  simp [doubleTwistElem]

/-- For odd `k = 2 m + 1`, `W_k = (v u⁻¹) ^ m (v u) (v⁻¹ u) ^ m`. -/
@[simp]
theorem doubleTwistElem_two_mul_add_one (u v : SL(2, R)) (m : ℤ) :
    doubleTwistElem u v (2 * m + 1) = (v * u⁻¹) ^ m * (v * u) * (v⁻¹ * u) ^ m := by
  have h : (2 * m + 1) / 2 = m := by omega
  simp [doubleTwistElem, h]

/-- If `w ∈ SL(2, R)` satisfies `w A - B w = q • (A - B)`, then for every `n : ℤ`,
`w ^ n A - B w ^ n = (S_{n - 1}(tr w) q - S_{n - 2}(tr w)) • (A - B)`, with Mathlib's rescaled
Chebyshev polynomials of the second kind `Polynomial.Chebyshev.S`. -/
theorem coe_zpow_mul_sub_mul_eq_smul_fin_two (w : SL(2, R)) {A B : Matrix (Fin 2) (Fin 2) R}
    {q : R} (h : (w : Matrix (Fin 2) (Fin 2) R) * A - B * w = q • (A - B)) (n : ℤ) :
    ((w ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * A -
        B * ((w ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      ((Chebyshev.S R (n - 1)).eval (w : Matrix (Fin 2) (Fin 2) R).trace * q -
          (Chebyshev.S R (n - 2)).eval (w : Matrix (Fin 2) (Fin 2) R).trace) • (A - B) := by
  rw [coe_zpow_eq_chebyshevS_fin_two]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  linear_combination (norm := module)
    (Chebyshev.S R (n - 1)).eval (w : Matrix (Fin 2) (Fin 2) R).trace • h

/-! ### Products of `v u⁻¹`, `v u` and `v⁻¹ u` -/

/-- With `X = B adj A` and `Y = adj B A`: the product `X Y` in terms of `1`, `A`, `B` and `B A`. -/
private theorem mul_adjugate_mul_adjugate_mul_fin_two (A B : Matrix (Fin 2) (Fin 2) R) :
    B * adjugate A * (adjugate B * A) =
      ((B * A).trace - A.trace * B.trace) • (B * A) + (A.trace * B.det) • A +
        (B.trace * A.det) • B - (A.det * B.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  simp only [adjugate_fin_two_eq_trace_smul_one_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

/-- With `X = B adj A`, `P = B A` and `Y = adj B A`: the sum `X P + P Y` in terms of `1`, `A`,
`B` and `B A`. -/
private theorem mul_adjugate_mul_mul_add_mul_mul_adjugate_mul_fin_two
    (A B : Matrix (Fin 2) (Fin 2) R) :
    B * adjugate A * (B * A) + B * A * (adjugate B * A) =
      (2 * (A.trace * B.trace - (B * A).trace)) • (B * A) - (A.trace * B.det) • A -
        (B.trace * A.det) • B + (2 * A.det * B.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  simp only [adjugate_fin_two_eq_trace_smul_one_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

/-- With `X = B adj A`, `P = B A` and `Y = adj B A`: the product `X P Y` in terms of `1`, `A`,
`B` and `B A`. -/
private theorem mul_adjugate_mul_mul_mul_adjugate_mul_fin_two (A B : Matrix (Fin 2) (Fin 2) R) :
    B * adjugate A * (B * A) * (adjugate B * A) =
      ((A.trace * B.trace - (B * A).trace) ^ 2 - A.det * B.det) • (B * A) +
        (A.trace * B.det * A.det - (A.trace * B.trace - (B * A).trace) * B.trace * A.det) • B +
        (A.trace * (B * A).trace * B.det - A.trace ^ 2 * B.trace * B.det +
          A.det * B.det * B.trace) • A +
        ((A.trace * B.trace - (B * A).trace) * A.det * B.det) •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
  simp only [adjugate_fin_two_eq_trace_smul_one_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

/-- `a = S_{m - 1}(t)` and `b = S_{m - 2}(t)` satisfy `b ^ 2 + a ^ 2 - t b a = 1`. -/
private theorem eval_chebyshevS_sq_add_sq (t : R) (m : ℤ) :
    (Chebyshev.S R (m - 2)).eval t ^ 2 + (Chebyshev.S R (m - 1)).eval t ^ 2 -
      t * (Chebyshev.S R (m - 2)).eval t * (Chebyshev.S R (m - 1)).eval t = 1 := by
  have h := congrArg (eval t) (Chebyshev.S_sq_add_S_sq R (m - 2))
  rw [show m - 2 + 1 = m - 1 by ring] at h
  simpa using h

/-- The recurrence `S_m(t) = t S_{m - 1}(t) - S_{m - 2}(t)`. -/
private theorem eval_chebyshevS_eq (t : R) (m : ℤ) :
    (Chebyshev.S R m).eval t =
      t * (Chebyshev.S R (m - 1)).eval t - (Chebyshev.S R (m - 2)).eval t := by
  simpa using congrArg (eval t) (Chebyshev.S_eq R m)

section

variable (u v : SL(2, R)) {c t : R}
  (hu : (u : Matrix (Fin 2) (Fin 2) R).trace = c) (hv : (v : Matrix (Fin 2) (Fin 2) R).trace = c)
  (ht : ((u * v⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = t)

include hu hv ht in
/-- If `tr u = tr v = c` and `tr (u v⁻¹) = t`, then `tr (v u) = c ^ 2 - t`. -/
private theorem trace_coe_mul_coe_eq :
    ((v : Matrix (Fin 2) (Fin 2) R) * u).trace = c ^ 2 - t := by
  have h := trace_mul_inv_fin_two u v
  rw [ht, coe_mul, hu, hv, trace_mul_comm] at h
  linear_combination h

include ht in
/-- The powers of `v u⁻¹`, whose trace is `t`. -/
private theorem coe_mul_inv_zpow (m : ℤ) :
    (((v * u⁻¹) ^ m : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (Chebyshev.S R (m - 1)).eval t • ((v : Matrix (Fin 2) (Fin 2) R) * adjugate u) -
        (Chebyshev.S R (m - 2)).eval t • 1 := by
  rw [coe_zpow_eq_chebyshevS_fin_two, ← ht, ← trace_inv_fin_two (u * v⁻¹), _root_.mul_inv_rev,
    inv_inv, coe_mul, coe_inv]

include ht in
/-- The powers of `v⁻¹ u`, whose trace is `t`. -/
private theorem coe_inv_mul_zpow (m : ℤ) :
    (((v⁻¹ * u) ^ m : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (Chebyshev.S R (m - 1)).eval t •
          (adjugate (v : Matrix (Fin 2) (Fin 2) R) * (u : Matrix (Fin 2) (Fin 2) R)) -
        (Chebyshev.S R (m - 2)).eval t • 1 := by
  have htY : ((v⁻¹ * u : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = t := by
    rw [← ht, coe_mul, coe_mul, trace_mul_comm]
  rw [coe_zpow_eq_chebyshevS_fin_two, htY, coe_mul, coe_inv]

include hu hv ht in
/-- For even `k = 2 m`, `W_k = (a X - b) (a Y - b) = a ^ 2 X Y - a b (X + Y) + b ^ 2` with
`X = v u⁻¹`, `Y = v⁻¹ u`, `a = S_{m - 1}(t)` and `b = S_{m - 2}(t)` lies in the span of `1`,
`u + v` and `v u`, with the two combinations of its coordinates that give `q_k` and `tr W_k`. -/
private theorem exists_coe_doubleTwistElem_two_mul_eq (m : ℤ) :
    ∃ α β δ : R, ((doubleTwistElem u v (2 * m) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
        α • 1 + β • ((u : Matrix (Fin 2) (Fin 2) R) + v) +
          δ • ((v : Matrix (Fin 2) (Fin 2) R) * u) ∧
      α + β * c + δ = 1 - (doubleTwistPhi R (-(2 * m))).eval t *
        (doubleTwistPhi R (2 * m - 1)).eval t * (c ^ 2 - 2 - t) ∧
      2 * α + 2 * β * c + δ * (c ^ 2 - t) = 2 + (doubleTwistPhi R (-(2 * m))).eval t *
        ((doubleTwistPhi R (2 * m + 1)).eval t - (doubleTwistPhi R (2 * m - 1)).eval t) *
          (c ^ 2 - 2 - t) := by
  have g := mul_adjugate_mul_adjugate_mul_fin_two (u : Matrix (Fin 2) (Fin 2) R) v
  rw [u.det_coe, v.det_coe, hu, hv, trace_coe_mul_coe_eq u v hu hv ht] at g
  have g' : (v : Matrix (Fin 2) (Fin 2) R) * adjugate (u : Matrix (Fin 2) (Fin 2) R) +
      adjugate (v : Matrix (Fin 2) (Fin 2) R) * (u : Matrix (Fin 2) (Fin 2) R) =
        c • (u : Matrix (Fin 2) (Fin 2) R) + c • (v : Matrix (Fin 2) (Fin 2) R) -
          (2 : R) • ((v : Matrix (Fin 2) (Fin 2) R) * (u : Matrix (Fin 2) (Fin 2) R)) := by
    rw [adjugate_fin_two_eq_trace_smul_one_sub, adjugate_fin_two_eq_trace_smul_one_sub, hu, hv,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
    module
  obtain ⟨a, ha⟩ : ∃ a, (Chebyshev.S R (m - 1)).eval t = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (Chebyshev.S R (m - 2)).eval t = b := ⟨_, rfl⟩
  have hab := eval_chebyshevS_sq_add_sq t m
  rw [ha, hb] at hab
  refine ⟨b ^ 2 - a ^ 2, a ^ 2 * c - a * b * c, 2 * a * b - a ^ 2 * t, ?_, ?_, ?_⟩
  · rw [doubleTwistElem_two_mul, coe_mul, coe_mul_inv_zpow u v ht, coe_inv_mul_zpow u v ht, ha, hb]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    linear_combination (norm := module) (a * a) • g - (a * b) • g'
  all_goals
    rw [show -(2 * m) = 2 * (-m) by ring, show 2 * m - 1 = 2 * (m - 1) + 1 by ring]
    simp only [doubleTwistPhi_two_mul, doubleTwistPhi_two_mul_add_one, Chebyshev.S_neg_sub_one,
      show m - 1 - 1 = m - 2 by ring, eval_sub, eval_neg, eval_chebyshevS_eq t m, ha, hb]
  · linear_combination hab
  · linear_combination 2 * hab

include hu hv ht in
/-- For odd `k = 2 m + 1`,
`W_k = (a X - b) P (a Y - b) = a ^ 2 X P Y - a b (X P + P Y) + b ^ 2 P` with `X = v u⁻¹`,
`P = v u`, `Y = v⁻¹ u`, `a = S_{m - 1}(t)` and `b = S_{m - 2}(t)` lies in the span of `1`,
`u + v` and `v u`, with the two combinations of its coordinates that give `q_k` and `tr W_k`. -/
private theorem exists_coe_doubleTwistElem_two_mul_add_one_eq (m : ℤ) :
    ∃ α β δ : R, ((doubleTwistElem u v (2 * m + 1) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
        α • 1 + β • ((u : Matrix (Fin 2) (Fin 2) R) + v) +
          δ • ((v : Matrix (Fin 2) (Fin 2) R) * u) ∧
      α + β * c + δ = 1 - (doubleTwistPhi R (-(2 * m + 1))).eval t *
        (doubleTwistPhi R (2 * m + 1 - 1)).eval t * (c ^ 2 - 2 - t) ∧
      2 * α + 2 * β * c + δ * (c ^ 2 - t) = 2 + (doubleTwistPhi R (-(2 * m + 1))).eval t *
        ((doubleTwistPhi R (2 * m + 1 + 1)).eval t - (doubleTwistPhi R (2 * m + 1 - 1)).eval t) *
          (c ^ 2 - 2 - t) := by
  have g := mul_adjugate_mul_mul_mul_adjugate_mul_fin_two (u : Matrix (Fin 2) (Fin 2) R) v
  have g' := mul_adjugate_mul_mul_add_mul_mul_adjugate_mul_fin_two (u : Matrix (Fin 2) (Fin 2) R) v
  rw [u.det_coe, v.det_coe, hu, hv, trace_coe_mul_coe_eq u v hu hv ht] at g g'
  obtain ⟨a, ha⟩ : ∃ a, (Chebyshev.S R (m - 1)).eval t = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (Chebyshev.S R (m - 2)).eval t = b := ⟨_, rfl⟩
  have hab := eval_chebyshevS_sq_add_sq t m
  rw [ha, hb] at hab
  refine ⟨a ^ 2 * t - 2 * a * b, a ^ 2 * c * (1 - t) + a * b * c,
    a ^ 2 * (t ^ 2 - 1) - 2 * a * b * t + b ^ 2, ?_, ?_, ?_⟩
  · rw [doubleTwistElem_two_mul_add_one, coe_mul, coe_mul, coe_mul_inv_zpow u v ht,
      coe_inv_mul_zpow u v ht, coe_mul, ha, hb]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    linear_combination (norm := module) (a * a) • g - (a * b) • g'
  all_goals
    simp only [show -(2 * m + 1) = 2 * (-m - 1) + 1 by ring, show 2 * m + 1 - 1 = 2 * m by ring,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, doubleTwistPhi_two_mul,
      doubleTwistPhi_two_mul_add_one, Chebyshev.S_neg_sub_one,
      show -m - 1 - 1 = -m - 2 by ring, Chebyshev.S_neg_sub_two, show m + 1 - 1 = m by ring,
      eval_sub, eval_neg, eval_chebyshevS_eq t m, ha, hb]
  · linear_combination hab
  · linear_combination 2 * hab

include hu hv ht in
/-- The double-twist element in the span of `1`, `u + v` and `v u`, with the two combinations of
its coordinates that give `q_k` and `tr W_k`. -/
private theorem exists_coe_doubleTwistElem_eq (k : ℤ) :
    ∃ α β δ : R, ((doubleTwistElem u v k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
        α • 1 + β • ((u : Matrix (Fin 2) (Fin 2) R) + v) +
          δ • ((v : Matrix (Fin 2) (Fin 2) R) * u) ∧
      α + β * c + δ = 1 - (doubleTwistPhi R (-k)).eval t * (doubleTwistPhi R (k - 1)).eval t *
        (c ^ 2 - 2 - t) ∧
      2 * α + 2 * β * c + δ * (c ^ 2 - t) = 2 + (doubleTwistPhi R (-k)).eval t *
        ((doubleTwistPhi R (k + 1)).eval t - (doubleTwistPhi R (k - 1)).eval t) *
          (c ^ 2 - 2 - t) := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact exists_coe_doubleTwistElem_two_mul_eq u v hu hv ht m
  · exact exists_coe_doubleTwistElem_two_mul_add_one_eq u v hu hv ht m

end

/-! ### The double-twist identities -/

/-- **The double-twist trace identity**: for `u, v ∈ SL(2, R)` with `tr u = tr v = c`,
`t = tr (u v⁻¹)` and every `k : ℤ`,
`tr W_k = 2 + Φ_{-k}(t) (Φ_{k + 1}(t) - Φ_{k - 1}(t)) (c ^ 2 - 2 - t)`
(Macasieb–Petersen–van Luijk, Lemma 3.6). -/
theorem trace_doubleTwistElem (u v : SL(2, R)) {c t : R}
    (hu : (u : Matrix (Fin 2) (Fin 2) R).trace = c) (hv : (v : Matrix (Fin 2) (Fin 2) R).trace = c)
    (ht : ((u * v⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = t) (k : ℤ) :
    ((doubleTwistElem u v k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      2 + (doubleTwistPhi R (-k)).eval t *
        ((doubleTwistPhi R (k + 1)).eval t - (doubleTwistPhi R (k - 1)).eval t) *
          (c ^ 2 - 2 - t) := by
  obtain ⟨α, β, δ, hW, -, hs⟩ := exists_coe_doubleTwistElem_eq u v hu hv ht k
  rw [hW, ← hs]
  simp only [trace_add, trace_smul, trace_one, hu, hv, trace_coe_mul_coe_eq u v hu hv ht,
    Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- **The double-twist commutation identity**: for `u, v ∈ SL(2, R)` with `tr u = tr v = c`,
`t = tr (u v⁻¹)` and every `k : ℤ`, `W_k u - v W_k = q_k • (u - v)` with
`q_k = 1 - Φ_{-k}(t) Φ_{k - 1}(t) (c ^ 2 - 2 - t)` (Macasieb–Petersen–van Luijk,
Proposition 3.7, where `q_k` is the generator `F_{k, 1}` in Riley's normal form). -/
theorem doubleTwistElem_mul_sub_mul (u v : SL(2, R)) {c t : R}
    (hu : (u : Matrix (Fin 2) (Fin 2) R).trace = c) (hv : (v : Matrix (Fin 2) (Fin 2) R).trace = c)
    (ht : ((u * v⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = t) (k : ℤ) :
    ((doubleTwistElem u v k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * u -
        v * ((doubleTwistElem u v k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (1 - (doubleTwistPhi R (-k)).eval t * (doubleTwistPhi R (k - 1)).eval t *
          (c ^ 2 - 2 - t)) • ((u : Matrix (Fin 2) (Fin 2) R) - v) := by
  obtain ⟨α, β, δ, hW, hq, -⟩ := exists_coe_doubleTwistElem_eq u v hu hv ht k
  rw [hW, mul_sub_mul_eq_smul_sub_of_trace_eq_of_det_eq_fin_two (hv.trans hu.symm)
    (by rw [u.det_coe, v.det_coe]), ← hq, hu, u.det_coe, mul_one]

/-- **The double-twist identity for powers**: for `u, v ∈ SL(2, R)` with `tr u = tr v = c`,
`t = tr (u v⁻¹)` and all `k n : ℤ`,
`W_k ^ n u - v W_k ^ n = (S_{n - 1}(s_k) q_k - S_{n - 2}(s_k)) • (u - v)`, where `s_k = tr W_k`
and `q_k` is the scalar of `Matrix.SpecialLinearGroup.doubleTwistElem_mul_sub_mul`. This is the
coordinate-free form of the recursion for Riley's polynomial of the double twist knot `J(k, 2n)`
(Macasieb–Petersen–van Luijk, Proposition 3.7). -/
theorem doubleTwistElem_zpow_mul_sub_mul (u v : SL(2, R)) {c t : R}
    (hu : (u : Matrix (Fin 2) (Fin 2) R).trace = c) (hv : (v : Matrix (Fin 2) (Fin 2) R).trace = c)
    (ht : ((u * v⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = t) (k n : ℤ) :
    ((doubleTwistElem u v k ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * u -
        v * ((doubleTwistElem u v k ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      ((Chebyshev.S R (n - 1)).eval
            ((doubleTwistElem u v k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace *
          (1 - (doubleTwistPhi R (-k)).eval t * (doubleTwistPhi R (k - 1)).eval t *
            (c ^ 2 - 2 - t)) -
        (Chebyshev.S R (n - 2)).eval
          ((doubleTwistElem u v k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace) •
        ((u : Matrix (Fin 2) (Fin 2) R) - v) :=
  coe_zpow_mul_sub_mul_eq_smul_fin_two _ (doubleTwistElem_mul_sub_mul u v hu hv ht k) n

/-- The double-twist trace identity at `k = 4`, where `W_4 = (v u⁻¹) ^ 2 (v⁻¹ u) ^ 2`:
`tr W_4 = 2 + t ^ 2 (t - 2) (t + 2 - c ^ 2)`. -/
theorem trace_doubleTwistElem_four (u v : SL(2, R)) {c t : R}
    (hu : (u : Matrix (Fin 2) (Fin 2) R).trace = c) (hv : (v : Matrix (Fin 2) (Fin 2) R).trace = c)
    (ht : ((u * v⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = t) :
    ((doubleTwistElem u v 4 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      2 + t ^ 2 * (t - 2) * (t + 2 - c ^ 2) := by
  rw [trace_doubleTwistElem u v hu hv ht, show (-4 : ℤ) = 2 * (-2) by norm_num,
    show (4 : ℤ) + 1 = 2 * 2 + 1 by norm_num, show (4 : ℤ) - 1 = 2 * 1 + 1 by norm_num,
    doubleTwistPhi_two_mul, doubleTwistPhi_two_mul_add_one, doubleTwistPhi_two_mul_add_one,
    Chebyshev.S_neg_sub_one]
  norm_num [Chebyshev.S_two]
  ring

/-- The double-twist commutation identity at `k = 4`, where `W_4 = (v u⁻¹) ^ 2 (v⁻¹ u) ^ 2`:
`W_4 u - v W_4 = (1 - t (t - 1) (t + 2 - c ^ 2)) • (u - v)`. -/
theorem doubleTwistElem_four_mul_sub_mul (u v : SL(2, R)) {c t : R}
    (hu : (u : Matrix (Fin 2) (Fin 2) R).trace = c) (hv : (v : Matrix (Fin 2) (Fin 2) R).trace = c)
    (ht : ((u * v⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace = t) :
    ((doubleTwistElem u v 4 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * u -
        v * ((doubleTwistElem u v 4 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (1 - t * (t - 1) * (t + 2 - c ^ 2)) • ((u : Matrix (Fin 2) (Fin 2) R) - v) := by
  rw [doubleTwistElem_mul_sub_mul u v hu hv ht, show (-4 : ℤ) = 2 * (-2) by norm_num,
    show (4 : ℤ) - 1 = 2 * 1 + 1 by norm_num, doubleTwistPhi_two_mul,
    doubleTwistPhi_two_mul_add_one, Chebyshev.S_neg_sub_one]
  norm_num
  congr 1
  ring

end Matrix.SpecialLinearGroup
