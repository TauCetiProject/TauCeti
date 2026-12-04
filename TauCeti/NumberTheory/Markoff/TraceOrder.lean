/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.NumberTheory.Markoff.Rotation

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Trace orders of Markoff–Hurwitz rotations

The rotation `markoffHurwitzRotation c i` about the `i`-th coordinate acts on the two other
coordinates by the matrix `markoffHurwitzRotationMatrix (c * x i) = !![0, 1; -1, a]`, of
determinant one, trace `a = c * x i` and characteristic polynomial `T² - a T + 1`.

The *trace order* `traceOrder a` is the multiplicative order of this matrix. When `a² ≠ 4` the
characteristic polynomial has two distinct roots `λ`, `λ⁻¹` in an extension field, with
eigenvectors `(1, λ)` and `(1, λ⁻¹)`, and the trace order is the order of either root. Over a
finite field with `q` elements it therefore divides `q - 1` (if the roots lie in the field) or
`q + 1`. In the repeated-root cases `a = ±2` the trace order is instead governed by the
characteristic, not by the eigenvalue `±1`: it is `ringChar R` for `a = 2` and
`lcm 2 (ringChar R)` for `a = -2`. Finally `traceOrder 0 = 4` when `2 ≠ 0`.

Every point of a level-zero conic section `markoffHurwitzConic c 0 i a` with `(c a)² ≠ 4` has
period exactly `traceOrder (c * a)` under the rotation about `i`; this is the starting point for
counting rotation orbits on `X(𝔽_p)`.

## Main definitions

* `TauCeti.traceOrder a`: the order of `markoffHurwitzRotationMatrix a`.

## Main results

* `TauCeti.isPeriodicPt_markoffHurwitzRotation_iff`: periodicity of a rotation is periodicity of
  the matrix action on the two moving coordinates.
* `TauCeti.traceOrder_eq_orderOf`: for `a² ≠ 4`, the trace order is the order of a root of
  `T² - a T + 1` in any extension field.
* `TauCeti.traceOrder_dvd_card_sub_one_or_dvd_card_add_one`: over `𝔽_q`, for `a² ≠ 4`, the trace
  order divides `q - 1` or `q + 1`.
* `TauCeti.traceOrder_two`, `TauCeti.traceOrder_neg_two`, `TauCeti.traceOrder_zero`: the
  repeated-root and zero traces.
* `TauCeti.minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzConic`: every point of a
  level-zero conic section with `(c a)² ≠ 4` has rotation period `traceOrder (c * a)`.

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

/-! ### The rotation and its matrix -/

/-- The rotation commutes with ring homomorphisms, with the coefficient mapped. -/
theorem comp_markoffHurwitzRotation (f : R →+* S) (c : R) (i : Fin 3) (x : Fin 3 → R) :
    f ∘ markoffHurwitzRotation c i x = markoffHurwitzRotation (f c) i (f ∘ x) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp

/-- The rotation matrix in coordinates. -/
theorem markoffHurwitzRotationMatrix_def (a : R) :
    markoffHurwitzRotationMatrix a = !![0, 1; -1, a] :=
  Matrix.ext (markoffHurwitzRotationMatrix_apply a)

/-- The rotation matrix has determinant one. -/
@[simp]
theorem det_markoffHurwitzRotationMatrix (a : R) : (markoffHurwitzRotationMatrix a).det = 1 := by
  simp [markoffHurwitzRotationMatrix_def, det_fin_two_of]

/-- The rotation matrix has trace `a`. -/
@[simp]
theorem trace_markoffHurwitzRotationMatrix (a : R) :
    (markoffHurwitzRotationMatrix a).trace = a := by
  simp [markoffHurwitzRotationMatrix_def, trace_fin_two_of]

/-- The rotation matrix sends `(b, c)` to `(c, a c - b)`. -/
@[simp]
theorem markoffHurwitzRotationMatrix_mulVec_vecCons (a b c : R) :
    markoffHurwitzRotationMatrix a *ᵥ ![b, c] = ![c, a * c - b] := by
  ext j
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The rotation matrix commutes with ring homomorphisms. -/
theorem markoffHurwitzRotationMatrix_map (f : R →+* S) (a : R) :
    (markoffHurwitzRotationMatrix a).map f = markoffHurwitzRotationMatrix (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- A triple is `n`-periodic under the rotation about `i` exactly when the `n`-th power of the
rotation matrix of `c * x i` fixes the two other coordinates. -/
theorem isPeriodicPt_markoffHurwitzRotation_iff {c : R} {i : Fin 3} {n : ℕ} {x : Fin 3 → R} :
    IsPeriodicPt (markoffHurwitzRotation c i) n x ↔
      markoffHurwitzRotationMatrix (c * x i) ^ n *ᵥ ![x (i + 1), x (i + 2)] =
        ![x (i + 1), x (i + 2)] := by
  rw [markoffHurwitzRotationMatrix_pow_mulVec, IsPeriodicPt, IsFixedPt,
    Equiv.Perm.iterate_eq_pow]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have h₁ := congrFun h 0
  have h₂ := congrFun h 1
  simp only [Fin.isValue, cons_val_zero, cons_val_one] at h₁ h₂
  funext j
  obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> decide
  · exact markoffHurwitzRotation_pow_apply_self c j x n
  · exact h₁
  · exact h₂

/-- If `μ` is a root of `X² - a X + 1`, then `(1, μ)` is an eigenvector of the rotation matrix
with eigenvalue `μ`. -/
theorem markoffHurwitzRotationMatrix_mulVec_eigenvector {a μ : R}
    (hμ : μ ^ 2 - a * μ + 1 = 0) :
    markoffHurwitzRotationMatrix a *ᵥ ![1, μ] = μ • ![1, μ] := by
  rw [markoffHurwitzRotationMatrix_mulVec_vecCons]
  ext j
  fin_cases j
  · simp
  · simp only [Fin.mk_one, cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul]
    linear_combination -hμ

/-- If `μ` is a root of `X² - a X + 1`, then the powers of the rotation matrix act on the
eigenvector `(1, μ)` through the powers of `μ`. -/
theorem markoffHurwitzRotationMatrix_pow_mulVec_eigenvector {a μ : R}
    (hμ : μ ^ 2 - a * μ + 1 = 0) (n : ℕ) :
    markoffHurwitzRotationMatrix a ^ n *ᵥ ![1, μ] = μ ^ n • ![1, μ] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul,
      markoffHurwitzRotationMatrix_mulVec_eigenvector hμ, smul_smul, pow_succ]

/-! ### The trace order -/

/-- The *trace order* of `a`: the multiplicative order of the rotation matrix `!![0, 1; -1, a]`,
a determinant-one matrix of trace `a` (with the convention `orderOf` gives value `0` if no
positive power is the identity). -/
noncomputable def traceOrder (a : R) : ℕ :=
  orderOf (markoffHurwitzRotationMatrix a)

/-- The trace order is the order of the rotation matrix. -/
theorem traceOrder_def (a : R) : traceOrder a = orderOf (markoffHurwitzRotationMatrix a) := (rfl)

/-- The powers of the rotation matrix of trace `2`: `!![1 - n, n; -n, 1 + n]`. -/
private theorem markoffHurwitzRotationMatrix_two_pow (n : ℕ) :
    markoffHurwitzRotationMatrix (2 : R) ^ n = !![1 - (n : R), n; -n, 1 + n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, markoffHurwitzRotationMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The powers of the rotation matrix of trace `-2`: `(-1)ⁿ • !![1 - n, -n; n, 1 + n]`. -/
private theorem markoffHurwitzRotationMatrix_neg_two_pow (n : ℕ) :
    markoffHurwitzRotationMatrix (-2 : R) ^ n = (-1 : R) ^ n • !![1 - (n : R), -n; n, 1 + n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, markoffHurwitzRotationMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

/-- The trace order of `2` is the characteristic: the rotation matrix `!![0, 1; -1, 2]` is
unipotent, with `n`-th power `!![1 - n, n; -n, 1 + n]`. -/
theorem traceOrder_two : traceOrder (2 : R) = ringChar R := by
  have key (n : ℕ) : markoffHurwitzRotationMatrix (2 : R) ^ n = 1 ↔ ringChar R ∣ n := by
    rw [← ringChar.spec, markoffHurwitzRotationMatrix_two_pow]
    refine ⟨fun h ↦ by simpa using congrFun (congrFun h 0) 1, fun h ↦ ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key _).2 dvd_rfl))
    ((key _).1 (pow_orderOf_eq_one _))

/-- The trace order of `-2` is `lcm 2 (ringChar R)`; in odd characteristic `p` it is `2 p`. -/
theorem traceOrder_neg_two [Nontrivial R] : traceOrder (-2 : R) = Nat.lcm 2 (ringChar R) := by
  have key (n : ℕ) :
      markoffHurwitzRotationMatrix (-2 : R) ^ n = 1 ↔ Nat.lcm 2 (ringChar R) ∣ n := by
    rw [markoffHurwitzRotationMatrix_neg_two_pow, Nat.lcm_dvd_iff, ← ringChar.spec]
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
  have hsq : markoffHurwitzRotationMatrix (0 : R) ^ 2 = -1 := by
    rw [sq, markoffHurwitzRotationMatrix_def]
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
theorem markoffHurwitzRotationMatrix_pow_eq_one_iff {a μ : R} (hμ : μ ^ 2 - a * μ + 1 = 0)
    (ha : a ^ 2 ≠ 4) {n : ℕ} : markoffHurwitzRotationMatrix a ^ n = 1 ↔ μ ^ n = 1 := by
  have hv := markoffHurwitzRotationMatrix_pow_mulVec_eigenvector hμ n
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, one_mulVec] at hv
    simpa using (congrFun hv 0).symm
  · -- The other root `a - μ` is `μ⁻¹`, so it is also an `n`-th root of unity.
    have hν : (a - μ) ^ 2 - a * (a - μ) + 1 = 0 := by linear_combination hμ
    have hνn : (a - μ) ^ n = 1 := by
      have hinv : ((a - μ) * μ) ^ n = 1 := by
        rw [show (a - μ) * μ = 1 by linear_combination -hμ, one_pow]
      rwa [mul_pow, h, mul_one] at hinv
    have hw := markoffHurwitzRotationMatrix_pow_mulVec_eigenvector hν n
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
    markoffHurwitzRotationMatrix_map]
  exact markoffHurwitzRotationMatrix_pow_eq_one_iff hμ ha'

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
theorem markoffHurwitzRotationMatrix_pow_mulVec_eq_self_iff {a : K} (ha : a ^ 2 ≠ 4)
    {v : Fin 2 → K} (hv : v ≠ 0) {n : ℕ} :
    markoffHurwitzRotationMatrix a ^ n *ᵥ v = v ↔ markoffHurwitzRotationMatrix a ^ n = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_mulVec]⟩
  obtain ⟨b, c, rfl⟩ : ∃ b c, v = ![b, c] := ⟨v 0, v 1, by ext j; fin_cases j <;> rfl⟩
  -- The power also fixes the image of `v` under the rotation matrix.
  have hM : markoffHurwitzRotationMatrix a ^ n *ᵥ ![c, a * c - b] = ![c, a * c - b] := by
    rw [← markoffHurwitzRotationMatrix_mulVec_vecCons, mulVec_mulVec, ← pow_succ, pow_succ',
      ← mulVec_mulVec, h]
  by_cases hdet : b * (a * c - b) - c * c = 0
  · -- Otherwise `v` is an eigenvector `b • (1, μ)` for a root `μ = c / b` in `K`.
    have hb : b ≠ 0 := by
      rintro rfl
      exact hv (by simp_all)
    have hμ : (c / b) ^ 2 - a * (c / b) + 1 = 0 := by
      field_simp
      linear_combination -hdet
    rw [markoffHurwitzRotationMatrix_pow_eq_one_iff hμ ha]
    have hvμ : ![b, c] = b • ![1, c / b] := by
      ext j
      fin_cases j <;> simp
      field_simp
    rw [hvμ, mulVec_smul, markoffHurwitzRotationMatrix_pow_mulVec_eigenvector hμ, smul_smul] at h
    simpa [hb] using congrFun h 0
  · exact eq_one_of_mulVec_eq_self h hM hdet

/-- A triple with `(c x i)² ≠ 4`, whose two other coordinates are not both zero, has period
exactly `traceOrder (c * x i)` under the rotation about `i`. -/
theorem minimalPeriod_markoffHurwitzRotation {c : K} {i : Fin 3} {x : Fin 3 → K}
    (ha : (c * x i) ^ 2 ≠ 4) (hx : x (i + 1) ≠ 0 ∨ x (i + 2) ≠ 0) :
    minimalPeriod (markoffHurwitzRotation c i) x = traceOrder (c * x i) := by
  have hv : ![x (i + 1), x (i + 2)] ≠ 0 := by
    intro h
    have h₁ := congrFun h 0
    have h₂ := congrFun h 1
    simp only [Fin.isValue, cons_val_zero, cons_val_one, Pi.zero_apply] at h₁ h₂
    tauto
  have key (n : ℕ) : IsPeriodicPt (markoffHurwitzRotation c i) n x ↔
      markoffHurwitzRotationMatrix (c * x i) ^ n = 1 :=
    isPeriodicPt_markoffHurwitzRotation_iff.trans
      (markoffHurwitzRotationMatrix_pow_mulVec_eq_self_iff ha hv)
  rw [traceOrder_def]
  exact Nat.dvd_antisymm ((key _).2 (pow_orderOf_eq_one _)).minimalPeriod_dvd
    (orderOf_dvd_of_pow_eq_one ((key _).1 (isPeriodicPt_minimalPeriod _ x)))

/-- Every point of the level-zero conic section with `x i = a` and `(c a)² ≠ 4` has period
exactly `traceOrder (c * a)` under the rotation about `i`. -/
theorem minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzConic {c : K} {i : Fin 3}
    {a : K} {x : Fin 3 → K} (hx : x ∈ markoffHurwitzConic c 0 i a) (ha : (c * a) ^ 2 ≠ 4) :
    minimalPeriod (markoffHurwitzRotation c i) x = traceOrder (c * a) := by
  obtain ⟨hX, hx0, rfl⟩ := mem_markoffHurwitzConic_iff.1 hx
  refine minimalPeriod_markoffHurwitzRotation ha ?_
  by_contra! h
  apply hx0
  rw [mem_markoffHurwitzSet, Fin.sum_univ_three, Fin.prod_univ_three] at hX
  ext j
  fin_cases i <;> fin_cases j <;> simp_all

end Field

end TauCeti
