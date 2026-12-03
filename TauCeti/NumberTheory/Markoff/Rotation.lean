/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.NumberTheory.Markoff.Hurwitz

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Conic sections and rotations of the Markoff surface

Let `X` be the coefficient-one Markoff surface `x₀² + x₁² + x₂² = x₀ x₁ x₂`
(`markoffHurwitzSet 3 1 0`). Fixing the coordinate `x i = a` of a nonzero point cuts out the conic
section `C_i(a)`. The *rotation* `ρ_i` is the transposition of the two other coordinates followed
by the Vieta move at `i + 2`; for `i = 0` it is `(a, b, c) ↦ (a, c, a c - b)`. It preserves every
level set of the Markoff form and every conic section `C_i(a)`, and on the two moving coordinates
it acts linearly, by the matrix `!![0, 1; -1, a]` of determinant one, trace `a` and characteristic
polynomial `T² - a T + 1`.

The *trace order* `traceOrder a` is the multiplicative order of this matrix. When `a² ≠ 4` the
characteristic polynomial has two distinct roots `λ`, `λ⁻¹` in an extension field, with
eigenvectors `(1, λ)` and `(1, λ⁻¹)`, and the trace order is the order of either root. Over a
finite field with `q` elements it therefore divides `q - 1` (if the roots lie in the field) or
`q + 1`. In the repeated-root cases `a = ±2` the trace order is instead governed by the
characteristic, not by the eigenvalue `±1`: it is `ringChar R` for `a = 2` and
`lcm 2 (ringChar R)` for `a = -2`. Finally `traceOrder 0 = 4` when `2 ≠ 0`.

Every point of a conic section `C_i(a)` with `a² ≠ 4` has period exactly `traceOrder a` under
`ρ_i`; this is the starting point for counting rotation orbits on `X(𝔽_p)`.

## Main definitions

* `TauCeti.markoffRotation i`: the rotation `ρ_i` of ordered triples.
* `TauCeti.markoffConic i a`: the conic section `C_i(a)` of nonzero points of `X` with `x i = a`.
* `TauCeti.markoffRotationMatrix a`: the matrix `!![0, 1; -1, a]`.
* `TauCeti.traceOrder a`: the order of `markoffRotationMatrix a`.

## Main results

* `TauCeti.bijOn_markoffRotation_markoffConic`: `ρ_i` permutes `C_i(a)`.
* `TauCeti.isPeriodicPt_markoffRotation_iff`: periodicity of `ρ_i` is periodicity of the matrix
  action on the two moving coordinates.
* `TauCeti.traceOrder_eq_orderOf`: for `a² ≠ 4`, the trace order is the order of a root of
  `T² - a T + 1` in any extension field.
* `TauCeti.traceOrder_dvd_card_sub_one_or_dvd_card_add_one`: over `𝔽_q`, for `a² ≠ 4`, the trace
  order divides `q - 1` or `q + 1`.
* `TauCeti.traceOrder_two`, `TauCeti.traceOrder_neg_two`, `TauCeti.traceOrder_zero`: the
  repeated-root and zero traces.
* `TauCeti.minimalPeriod_markoffRotation_of_mem_markoffConic`: every point of `C_i(a)` with
  `a² ≠ 4` has `ρ_i`-period `traceOrder a`.

## References

* J. Bourgain, A. Gamburd and P. Sarnak, *Markoff surfaces and strong approximation: 1*,
  arXiv:1607.01530, §2, equations (6)–(15).
* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. 199 (2024), 301–443, Definition 5.1.4 and Proposition 5.1.5.
-/

public section

namespace TauCeti

open Function Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### The rotation -/

/-- The rotation `ρ_i` about the `i`-th coordinate of the coefficient-one Markoff surface: the
transposition of the coordinates `i + 1` and `i + 2` followed by the coefficient-one Vieta move at
`i + 2`. It fixes `x i`, moves `x (i + 2)` to position `i + 1`, and puts
`x i * x (i + 2) - x (i + 1)` in position `i + 2`. -/
def markoffRotation (i : Fin 3) (x : Fin 3 → R) : Fin 3 → R :=
  markoffHurwitzMove 1 (i + 2) (x ∘ Equiv.swap (i + 1) (i + 2))

/-- The rotation is a transposition followed by a coefficient-one Vieta move. -/
theorem markoffRotation_def (i : Fin 3) (x : Fin 3 → R) :
    markoffRotation i x = markoffHurwitzMove 1 (i + 2) (x ∘ Equiv.swap (i + 1) (i + 2)) := (rfl)

/-- The rotation fixes the coordinate it rotates about. -/
@[simp]
theorem markoffRotation_apply_self (i : Fin 3) (x : Fin 3 → R) :
    markoffRotation i x i = x i := by
  fin_cases i <;> simp [markoffRotation, Equiv.swap_apply_def]

/-- The rotation moves the coordinate `i + 2` to position `i + 1`. -/
@[simp]
theorem markoffRotation_apply_add_one (i : Fin 3) (x : Fin 3 → R) :
    markoffRotation i x (i + 1) = x (i + 2) := by
  fin_cases i <;> simp [markoffRotation]

/-- The new coordinate `i + 2` of the rotation is the other root of the quadratic equation. -/
@[simp]
theorem markoffRotation_apply_add_two (i : Fin 3) (x : Fin 3 → R) :
    markoffRotation i x (i + 2) = x i * x (i + 2) - x (i + 1) := by
  rw [markoffRotation_def, markoffHurwitzMove_apply_self_fin_three, one_mul]
  fin_cases i <;> simp [Equiv.swap_apply_def]

/-- The first rotation `ρ₀(a, b, c) = (a, c, a c - b)`. -/
theorem markoffRotation_zero_vecCons (a b c : R) :
    markoffRotation 0 ![a, b, c] = ![a, c, a * c - b] := by
  ext j
  fin_cases j
  · exact markoffRotation_apply_self 0 ![a, b, c]
  · exact markoffRotation_apply_add_one 0 ![a, b, c]
  · exact markoffRotation_apply_add_two 0 ![a, b, c]

/-- The rotation commutes with ring homomorphisms. -/
theorem comp_markoffRotation (f : R →+* S) (i : Fin 3) (x : Fin 3 → R) :
    f ∘ markoffRotation i x = markoffRotation i (f ∘ x) := by
  rw [markoffRotation_def, comp_markoffHurwitzMove, map_one, markoffRotation_def, comp_assoc]

/-- The rotation is a bijection of ordered triples. -/
theorem markoffRotation_bijective (i : Fin 3) : Bijective (markoffRotation (R := R) i) := by
  have hswap : Involutive fun x : Fin 3 → R ↦ x ∘ Equiv.swap (i + 1) (i + 2) := fun x ↦ by
    ext j
    simp
  have hmove : Involutive (markoffHurwitzMove (1 : R) (i + 2)) :=
    markoffHurwitzMove_markoffHurwitzMove 1 (i + 2)
  exact hmove.bijective.comp hswap.bijective

/-- The rotation preserves the coefficient-one Markoff form. -/
@[simp]
theorem markoffHurwitzForm_markoffRotation (i : Fin 3) (x : Fin 3 → R) :
    markoffHurwitzForm 1 (markoffRotation i x) = markoffHurwitzForm 1 x := by
  rw [markoffRotation_def, markoffHurwitzForm_markoffHurwitzMove, markoffHurwitzForm_comp_perm]

/-- The rotation preserves each level set of the coefficient-one Markoff form. -/
@[simp]
theorem markoffRotation_mem_markoffHurwitzSet_iff {i : Fin 3} {k : R} {x : Fin 3 → R} :
    markoffRotation i x ∈ markoffHurwitzSet 3 1 k ↔ x ∈ markoffHurwitzSet 3 1 k := by
  simp only [mem_markoffHurwitzSet_iff_markoffHurwitzForm_eq, markoffHurwitzForm_markoffRotation]

/-- The rotation sends exactly the origin to the origin. -/
@[simp]
theorem markoffRotation_eq_zero_iff {i : Fin 3} {x : Fin 3 → R} :
    markoffRotation i x = 0 ↔ x = 0 := by
  have h0 : markoffRotation i (0 : Fin 3 → R) = 0 := by
    rw [markoffRotation_def, Pi.zero_comp]
    exact markoffHurwitzMove_zero 1 (i + 2)
  exact ⟨fun h ↦ (markoffRotation_bijective i).injective (h.trans h0.symm), fun h ↦ h ▸ h0⟩

/-! ### Conic sections -/

/-- The conic section `C_i(a)`: the nonzero points of the coefficient-one Markoff surface
`x₀² + x₁² + x₂² = x₀ x₁ x₂` whose `i`-th coordinate is `a`. -/
def markoffConic (i : Fin 3) (a : R) : Set (Fin 3 → R) :=
  {x | x ∈ markoffHurwitzSet 3 1 0 ∧ x ≠ 0 ∧ x i = a}

/-- Membership in the conic section `C_i(a)`. -/
theorem mem_markoffConic {i : Fin 3} {a : R} {x : Fin 3 → R} :
    x ∈ markoffConic i a ↔ x ∈ markoffHurwitzSet 3 1 0 ∧ x ≠ 0 ∧ x i = a :=
  Iff.rfl

/-- The rotation `ρ_i` preserves the conic section `C_i(a)` in both directions. -/
@[simp]
theorem markoffRotation_mem_markoffConic_iff {i : Fin 3} {a : R} {x : Fin 3 → R} :
    markoffRotation i x ∈ markoffConic i a ↔ x ∈ markoffConic i a := by
  simp only [mem_markoffConic, markoffRotation_mem_markoffHurwitzSet_iff, ne_eq,
    markoffRotation_eq_zero_iff, markoffRotation_apply_self]

/-- The rotation `ρ_i` permutes the conic section `C_i(a)`. -/
theorem bijOn_markoffRotation_markoffConic (i : Fin 3) (a : R) :
    Set.BijOn (markoffRotation i) (markoffConic i a) (markoffConic i a) := by
  refine ⟨fun x hx ↦ markoffRotation_mem_markoffConic_iff.2 hx,
    (markoffRotation_bijective i).injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (markoffRotation_bijective i).surjective y
  exact ⟨x, markoffRotation_mem_markoffConic_iff.1 hy, rfl⟩

/-! ### The rotation matrix -/

/-- The matrix `!![0, 1; -1, a]` by which the rotation about a coordinate equal to `a` acts on
the two other coordinates. It has determinant one, trace `a` and characteristic polynomial
`X² - a X + 1`. -/
def markoffRotationMatrix (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, a]

/-- The rotation matrix in coordinates. -/
theorem markoffRotationMatrix_def (a : R) : markoffRotationMatrix a = !![0, 1; -1, a] := (rfl)

/-- The rotation matrix has determinant one. -/
@[simp]
theorem det_markoffRotationMatrix (a : R) : (markoffRotationMatrix a).det = 1 := by
  simp [markoffRotationMatrix_def, det_fin_two_of]

/-- The rotation matrix has trace `a`. -/
@[simp]
theorem trace_markoffRotationMatrix (a : R) : (markoffRotationMatrix a).trace = a := by
  simp [markoffRotationMatrix_def, trace_fin_two_of]

/-- The characteristic polynomial of the rotation matrix is `X² - a X + 1`. -/
@[simp]
theorem charpoly_markoffRotationMatrix (a : R) :
    (markoffRotationMatrix a).charpoly = X ^ 2 - C a * X + 1 := by
  nontriviality R
  rw [charpoly_fin_two, trace_markoffRotationMatrix, det_markoffRotationMatrix, map_one]

/-- The rotation matrix sends `(b, c)` to `(c, a c - b)`. -/
@[simp]
theorem markoffRotationMatrix_mulVec (a b c : R) :
    markoffRotationMatrix a *ᵥ ![b, c] = ![c, a * c - b] := by
  ext j
  fin_cases j <;> simp [markoffRotationMatrix_def, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The rotation matrix commutes with ring homomorphisms. -/
theorem markoffRotationMatrix_map (f : R →+* S) (a : R) :
    (markoffRotationMatrix a).map f = markoffRotationMatrix (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [markoffRotationMatrix_def]

/-- The iterated rotation fixes the coordinate it rotates about. -/
@[simp]
theorem markoffRotation_iterate_apply_self (i : Fin 3) (n : ℕ) (x : Fin 3 → R) :
    (markoffRotation i)^[n] x i = x i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', markoffRotation_apply_self, ih]

/-- The iterated rotation about `i` acts on the coordinates `i + 1`, `i + 2` through the powers
of the rotation matrix of `x i`. -/
theorem markoffRotationMatrix_pow_mulVec (i : Fin 3) (n : ℕ) (x : Fin 3 → R) :
    markoffRotationMatrix (x i) ^ n *ᵥ ![x (i + 1), x (i + 2)] =
      ![(markoffRotation i)^[n] x (i + 1), (markoffRotation i)^[n] x (i + 2)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, markoffRotationMatrix_mulVec, iterate_succ_apply',
      markoffRotation_apply_add_one, markoffRotation_apply_add_two,
      markoffRotation_iterate_apply_self]

/-- A triple is `n`-periodic under the rotation about `i` exactly when the `n`-th power of the
rotation matrix of `x i` fixes the two other coordinates. -/
theorem isPeriodicPt_markoffRotation_iff {i : Fin 3} {n : ℕ} {x : Fin 3 → R} :
    IsPeriodicPt (markoffRotation i) n x ↔
      markoffRotationMatrix (x i) ^ n *ᵥ ![x (i + 1), x (i + 2)] = ![x (i + 1), x (i + 2)] := by
  rw [markoffRotationMatrix_pow_mulVec, IsPeriodicPt, IsFixedPt]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have h₁ := congrFun h 0
  have h₂ := congrFun h 1
  simp only [Fin.isValue, cons_val_zero, cons_val_one] at h₁ h₂
  funext j
  obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> decide
  · exact markoffRotation_iterate_apply_self _ n x
  · exact h₁
  · exact h₂

/-- If `μ` is a root of `X² - a X + 1`, then `(1, μ)` is an eigenvector of the rotation matrix
with eigenvalue `μ`. -/
theorem markoffRotationMatrix_mulVec_eigenvector {a μ : R} (hμ : μ ^ 2 - a * μ + 1 = 0) :
    markoffRotationMatrix a *ᵥ ![1, μ] = μ • ![1, μ] := by
  rw [markoffRotationMatrix_mulVec]
  ext j
  fin_cases j
  · simp
  · simp only [Fin.mk_one, cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul]
    linear_combination -hμ

/-- If `μ` is a root of `X² - a X + 1`, then the powers of the rotation matrix act on the
eigenvector `(1, μ)` through the powers of `μ`. -/
theorem markoffRotationMatrix_pow_mulVec_eigenvector {a μ : R} (hμ : μ ^ 2 - a * μ + 1 = 0)
    (n : ℕ) : markoffRotationMatrix a ^ n *ᵥ ![1, μ] = μ ^ n • ![1, μ] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, markoffRotationMatrix_mulVec_eigenvector hμ,
      smul_smul, pow_succ]

/-! ### The trace order -/

/-- The *trace order* of `a`: the multiplicative order of the rotation matrix `!![0, 1; -1, a]`,
a determinant-one matrix of trace `a` (with the convention `orderOf` gives value `0` if no
positive power is the identity). -/
noncomputable def traceOrder (a : R) : ℕ :=
  orderOf (markoffRotationMatrix a)

/-- The trace order is the order of the rotation matrix. -/
theorem traceOrder_def (a : R) : traceOrder a = orderOf (markoffRotationMatrix a) := (rfl)

/-- The powers of the rotation matrix of trace `2`: `!![1 - n, n; -n, 1 + n]`. -/
private theorem markoffRotationMatrix_two_pow (n : ℕ) :
    markoffRotationMatrix (2 : R) ^ n = !![1 - (n : R), n; -n, 1 + n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, markoffRotationMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The powers of the rotation matrix of trace `-2`: `(-1)ⁿ • !![1 - n, -n; n, 1 + n]`. -/
private theorem markoffRotationMatrix_neg_two_pow (n : ℕ) :
    markoffRotationMatrix (-2 : R) ^ n = (-1 : R) ^ n • !![1 - (n : R), -n; n, 1 + n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, markoffRotationMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

/-- The trace order of `2` is the characteristic: the rotation matrix `!![0, 1; -1, 2]` is
unipotent, with `n`-th power `!![1 - n, n; -n, 1 + n]`. -/
theorem traceOrder_two : traceOrder (2 : R) = ringChar R := by
  have key (n : ℕ) : markoffRotationMatrix (2 : R) ^ n = 1 ↔ ringChar R ∣ n := by
    rw [← ringChar.spec, markoffRotationMatrix_two_pow]
    refine ⟨fun h ↦ by simpa using congrFun (congrFun h 0) 1, fun h ↦ ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key _).2 dvd_rfl))
    ((key _).1 (pow_orderOf_eq_one _))

/-- The trace order of `-2` is `lcm 2 (ringChar R)`; in odd characteristic `p` it is `2 p`. -/
theorem traceOrder_neg_two [Nontrivial R] : traceOrder (-2 : R) = Nat.lcm 2 (ringChar R) := by
  have key (n : ℕ) : markoffRotationMatrix (-2 : R) ^ n = 1 ↔ Nat.lcm 2 (ringChar R) ∣ n := by
    rw [markoffRotationMatrix_neg_two_pow, Nat.lcm_dvd_iff, ← ringChar.spec]
    -- The power is the identity exactly when `n = 0` in `R` and `(-1) ^ n = 1`.
    have hpow : (-1 : R) ^ n • !![1 - (n : R), -n; n, 1 + n] = 1 ↔
        (n : R) = 0 ∧ (-1 : R) ^ n = 1 := by
      refine ⟨fun h ↦ ?_, fun ⟨hn, h1⟩ ↦ ?_⟩
      · have h01 := congrFun (congrFun h 0) 1
        have h00 := congrFun (congrFun h 0) 0
        simp only [Fin.isValue, Matrix.smul_apply, of_apply, cons_val', cons_val_one,
          cons_val_fin_one, cons_val_zero, smul_eq_mul, mul_neg, ne_eq, zero_ne_one,
          not_false_eq_true, one_apply_ne, neg_eq_zero, neg_one_pow_mul_eq_zero_iff,
          one_apply_eq] at h01 h00
        exact ⟨h01, by simpa [h01] using h00⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [hn, h1]
    rw [hpow]
    by_cases h : (-1 : R) = 1
    · -- In characteristic `2` the sign condition is automatic and `ringChar R = 2`.
      have h2 : ringChar R = 2 := by
        have : ((2 : ℕ) : R) = 0 := by
          rw [Nat.cast_two, ← one_add_one_eq_two]
          nth_rw 1 [← h]
          exact neg_add_cancel 1
        exact ((Nat.dvd_prime Nat.prime_two).1 ((ringChar.spec R 2).1 this)).resolve_left
          CharP.ringChar_ne_one
      simp only [h, one_pow, and_true]
      rw [ringChar.spec, h2, and_self]
    · rw [neg_one_pow_eq_one_iff_even h, even_iff_two_dvd, and_comm]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key _).2 dvd_rfl))
    ((key _).1 (pow_orderOf_eq_one _))

/-- The trace order of `0` is `4` when `2 ≠ 0`: the rotation matrix `!![0, 1; -1, 0]` squares to
`-1`. -/
theorem traceOrder_zero (h2 : (2 : R) ≠ 0) : traceOrder (0 : R) = 4 := by
  have hsq : markoffRotationMatrix (0 : R) ^ 2 = -1 := by
    rw [sq, markoffRotationMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hne : (-1 : Matrix (Fin 2) (Fin 2) R) ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp only [Fin.isValue, one_apply_eq] at this
    exact h2 (by rw [← one_add_one_eq_two]; nth_rw 1 [← this]; exact neg_add_cancel 1)
  rw [traceOrder_def]
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rwa [pow_one, hsq])
    (by rw [show 2 ^ (1 + 1) = 2 * 2 by rfl, pow_mul, hsq, neg_one_sq])

section IsDomain

variable [IsDomain R]

/-- A `2 × 2` matrix over a domain fixing two linearly independent vectors is the identity. -/
private theorem eq_one_of_mulVec_eq_self {N : Matrix (Fin 2) (Fin 2) R} {b c d e : R}
    (h₁ : N *ᵥ ![b, c] = ![b, c]) (h₂ : N *ᵥ ![d, e] = ![d, e]) (hdet : b * e - c * d ≠ 0) :
    N = 1 := by
  have e₁ := congrFun h₁ 0
  have e₂ := congrFun h₁ 1
  have e₃ := congrFun h₂ 0
  have e₄ := congrFun h₂ 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one]
    at e₁ e₂ e₃ e₄
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, one_apply_eq, one_apply_ne] <;>
    refine mul_right_cancel₀ hdet ?_
  · linear_combination e * e₁ - c * e₃
  · linear_combination b * e₃ - d * e₁
  · linear_combination e * e₂ - c * e₄
  · linear_combination b * e₄ - d * e₂

/-- For `a² ≠ 4` and a root `μ` of `X² - a X + 1`, the `n`-th power of the rotation matrix is
the identity exactly when `μ ^ n = 1`: the matrix diagonalizes with eigenvalues `μ` and
`a - μ = μ⁻¹`. -/
theorem markoffRotationMatrix_pow_eq_one_iff {a μ : R} (hμ : μ ^ 2 - a * μ + 1 = 0)
    (ha : a ^ 2 ≠ 4) {n : ℕ} : markoffRotationMatrix a ^ n = 1 ↔ μ ^ n = 1 := by
  have hv := markoffRotationMatrix_pow_mulVec_eigenvector hμ n
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, one_mulVec] at hv
    simpa using (congrFun hv 0).symm
  · -- The other root `a - μ` is `μ⁻¹`, so it is also an `n`-th root of unity.
    have hν : (a - μ) ^ 2 - a * (a - μ) + 1 = 0 := by linear_combination hμ
    have hνn : (a - μ) ^ n = 1 := by
      have hinv : ((a - μ) * μ) ^ n = 1 := by
        rw [show (a - μ) * μ = 1 by linear_combination -hμ, one_pow]
      rwa [mul_pow, h, mul_one] at hinv
    have hw := markoffRotationMatrix_pow_mulVec_eigenvector hν n
    rw [h, one_smul] at hv
    rw [hνn, one_smul] at hw
    refine eq_one_of_mulVec_eq_self hv hw fun h0 ↦ ha ?_
    linear_combination (a - 2 * μ) * h0 - 4 * hμ

end IsDomain

section Field

variable {K L : Type*} [Field K] [Field L]

/-- For `a² ≠ 4`, the trace order of `a` is the multiplicative order of either root of
`X² - a X + 1` in any extension field. -/
theorem traceOrder_eq_orderOf [Algebra K L] {a : K} {μ : L}
    (hμ : μ ^ 2 - algebraMap K L a * μ + 1 = 0) (ha : a ^ 2 ≠ 4) : traceOrder a = orderOf μ := by
  have ha' : algebraMap K L a ^ 2 ≠ 4 := by
    rw [← map_pow, ← map_ofNat (algebraMap K L) 4]
    exact (algebraMap K L).injective.ne ha
  have hinj : Injective ((algebraMap K L).mapMatrix : Matrix (Fin 2) (Fin 2) K →+* _) :=
    Matrix.map_injective (algebraMap K L).injective
  rw [traceOrder_def, ← orderOf_injective (algebraMap K L).mapMatrix.toMonoidHom hinj,
    orderOf_eq_orderOf_iff]
  intro n
  rw [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply,
    markoffRotationMatrix_map]
  exact markoffRotationMatrix_pow_eq_one_iff hμ ha'

/-- Over a finite field with `q` elements, if `X² - a X + 1` has a root in the field and
`a² ≠ 4`, the trace order of `a` divides `q - 1`. -/
theorem traceOrder_dvd_card_sub_one [Fintype K] {a μ : K} (hμ : μ ^ 2 - a * μ + 1 = 0)
    (ha : a ^ 2 ≠ 4) : traceOrder a ∣ Fintype.card K - 1 := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  rw [traceOrder_eq_orderOf (L := K) (by simpa using hμ) ha]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one μ hμ0)

/-- Over a finite field with `q` elements, for `a² ≠ 4` the trace order of `a` divides `q - 1`
or `q + 1`: a root `μ` of `X² - a X + 1` is sent by the Frobenius `x ↦ x ^ q` to a root, either
`μ` itself or `μ⁻¹`. -/
theorem traceOrder_dvd_card_sub_one_or_dvd_card_add_one [Fintype K] {a : K} (ha : a ^ 2 ≠ 4) :
    traceOrder a ∣ Fintype.card K - 1 ∨ traceOrder a ∣ Fintype.card K + 1 := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root
    (C (1 : AlgebraicClosure K) * X ^ 2 + C (-algebraMap K (AlgebraicClosure K) a) * X + C 1)
    (by rw [degree_quadratic one_ne_zero]; decide)
  replace hμ : μ ^ 2 - algebraMap K (AlgebraicClosure K) a * μ + 1 = 0 := by
    simpa [sub_eq_add_neg] using hμ
  rw [traceOrder_eq_orderOf hμ ha]
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  have hq : (μ ^ Fintype.card K) ^ 2 - algebraMap K (AlgebraicClosure K) a * μ ^ Fintype.card K +
      1 = 0 := by
    have h := congrArg (FiniteField.frobeniusAlgHom K (AlgebraicClosure K)) hμ
    rwa [map_add, map_sub, map_mul, AlgHom.commutes, map_pow, map_one, map_zero,
      FiniteField.frobeniusAlgHom_apply] at h
  have hroot : (μ ^ Fintype.card K - μ) *
      (μ ^ Fintype.card K - (algebraMap K (AlgebraicClosure K) a - μ)) = 0 := by
    linear_combination hq - hμ
  rcases mul_eq_zero.1 hroot with h | h
  · refine .inl (orderOf_dvd_of_pow_eq_one (mul_right_cancel₀ hμ0 ?_))
    rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos, one_mul]
    exact sub_eq_zero.1 h
  · refine .inr (orderOf_dvd_of_pow_eq_one ?_)
    rw [pow_succ, sub_eq_zero.1 h]
    linear_combination -hμ

/-- For `a² ≠ 4`, a nonzero vector is fixed by a power of the rotation matrix only if that power
is the identity. -/
theorem markoffRotationMatrix_pow_mulVec_eq_self_iff {a : K} (ha : a ^ 2 ≠ 4) {v : Fin 2 → K}
    (hv : v ≠ 0) {n : ℕ} :
    markoffRotationMatrix a ^ n *ᵥ v = v ↔ markoffRotationMatrix a ^ n = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_mulVec]⟩
  obtain ⟨b, c, rfl⟩ : ∃ b c, v = ![b, c] := ⟨v 0, v 1, by ext j; fin_cases j <;> rfl⟩
  -- The power also fixes the image of `v` under the rotation matrix.
  have hM : markoffRotationMatrix a ^ n *ᵥ ![c, a * c - b] = ![c, a * c - b] := by
    rw [← markoffRotationMatrix_mulVec, mulVec_mulVec, ← pow_succ, pow_succ', ← mulVec_mulVec, h]
  by_cases hdet : b * (a * c - b) - c * c = 0
  · -- Otherwise `v` is an eigenvector `b • (1, μ)` for a root `μ = c / b` in `K`.
    have hb : b ≠ 0 := by
      rintro rfl
      exact hv (by simp_all)
    have hμ : (c / b) ^ 2 - a * (c / b) + 1 = 0 := by
      field_simp
      linear_combination -hdet
    rw [markoffRotationMatrix_pow_eq_one_iff hμ ha]
    have hvμ : ![b, c] = b • ![1, c / b] := by
      ext j
      fin_cases j <;> simp
      field_simp
    rw [hvμ, mulVec_smul, markoffRotationMatrix_pow_mulVec_eigenvector hμ, smul_smul] at h
    simpa [hb] using congrFun h 0
  · exact eq_one_of_mulVec_eq_self h hM hdet

/-- A triple whose coordinate `x i = a` satisfies `a² ≠ 4`, and whose two other coordinates are
not both zero, has period exactly `traceOrder a` under the rotation about `i`. -/
theorem minimalPeriod_markoffRotation {i : Fin 3} {x : Fin 3 → K} (ha : x i ^ 2 ≠ 4)
    (hx : x (i + 1) ≠ 0 ∨ x (i + 2) ≠ 0) :
    minimalPeriod (markoffRotation i) x = traceOrder (x i) := by
  have hv : ![x (i + 1), x (i + 2)] ≠ 0 := by
    intro h
    have h₁ := congrFun h 0
    have h₂ := congrFun h 1
    simp only [Fin.isValue, cons_val_zero, cons_val_one, Pi.zero_apply] at h₁ h₂
    tauto
  have key (n : ℕ) : IsPeriodicPt (markoffRotation i) n x ↔ markoffRotationMatrix (x i) ^ n = 1 :=
    isPeriodicPt_markoffRotation_iff.trans (markoffRotationMatrix_pow_mulVec_eq_self_iff ha hv)
  rw [traceOrder_def]
  exact Nat.dvd_antisymm ((key _).2 (pow_orderOf_eq_one _)).minimalPeriod_dvd
    (orderOf_dvd_of_pow_eq_one ((key _).1 (isPeriodicPt_minimalPeriod _ x)))

/-- Every point of the conic section `C_i(a)` with `a² ≠ 4` has period exactly `traceOrder a`
under the rotation about `i`. -/
theorem minimalPeriod_markoffRotation_of_mem_markoffConic {i : Fin 3} {a : K} {x : Fin 3 → K}
    (hx : x ∈ markoffConic i a) (ha : a ^ 2 ≠ 4) :
    minimalPeriod (markoffRotation i) x = traceOrder a := by
  obtain ⟨hX, hx0, rfl⟩ := hx
  refine minimalPeriod_markoffRotation ha ?_
  by_contra! h
  apply hx0
  rw [mem_markoffHurwitzSet, Fin.sum_univ_three, Fin.prod_univ_three] at hX
  ext j
  fin_cases i <;> fin_cases j <;> simp_all

end Field

end TauCeti
