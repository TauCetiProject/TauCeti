/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.NumberTheory.Markoff.Rotation

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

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
counting rotation orbits on `X(𝔽_p)`. At an arbitrary level `k` the same holds for every triple
whose two moving coordinates are not both zero, provided `c² k ≠ 4`, including the
repeated-root traces `c * x i = ±2`: there the rotation matrix is a nontrivial Jordan block, and
`c² k ≠ 4` keeps the moving coordinates off its eigenline, since `x i ^ 2 - k` is the determinant
of those coordinates and their image.

The trace order is also the order of every noncentral element of `SL(2, K)` of the given trace,
over a field `K`, because such an element is similar to the companion matrix of `T² - a T + 1`,
the transpose of the rotation matrix. With the Fricke identity this reads the rotation period in
trace coordinates: for `A, B ∈ SL(2, K)` with `tr ⁅A, B⁆ ≠ 2`, the trace triple
`(tr A, tr B, tr (A B))` lies on the surface of coefficient `1` and level `tr ⁅A, B⁆ + 2`, the
rotation about its first coordinate is the trace transformation of `(A, B) ↦ (A, A B)`, and
unless `tr B = tr (A B) = 0` its period is `orderOf A`.

## Main definitions

* `TauCeti.traceOrder a`: the order of `markoffHurwitzRotationMatrix a`.

## Main results

* `TauCeti.traceOrder_pos`: over a finite ring the trace order is positive.
* `TauCeti.markoffHurwitzRotationMatrix_two_pow` and
  `TauCeti.markoffHurwitzRotationMatrix_neg_two_pow`: the closed-form powers of the rotation
  matrix at the repeated-root traces `±2`.
* `TauCeti.traceOrder_dvd_iff_pow_eq_one`: the trace order divides `n` exactly when the `n`-th
  power of the rotation matrix is the identity.
* `TauCeti.traceOrder_eq_orderOf`: for `a² ≠ 4`, the trace order is the order of a root of
  `T² - a T + 1` in any extension field.
* `TauCeti.traceOrder_dvd_card_sub_one_or_dvd_card_add_one`: over `𝔽_q`, for `a² ≠ 4`, the trace
  order divides `q - 1` or `q + 1`.
* `TauCeti.traceOrder_two`, `TauCeti.traceOrder_neg_two`, `TauCeti.traceOrder_zero`: the
  repeated-root and zero traces.
* `TauCeti.minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzConic`: every point of a
  level-zero conic section with `(c a)² ≠ 4` has rotation period `traceOrder (c * a)`.
* `TauCeti.minimalPeriod_markoffHurwitzRotation_of_sq_ne`: a triple of level `k` with
  `x i ^ 2 ≠ k` has rotation period `traceOrder (c * x i)`, whatever the trace.
* `TauCeti.minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzSet`: **the exact rotation
  order** at every level `k` with `c² k ≠ 4`.
* `TauCeti.orderOf_eq_traceOrder_trace` and `TauCeti.orderOf_eq_traceOrder_trace_of_notMem_center`:
  over a field, a non-scalar matrix of determinant one, and a noncentral element of `SL(2, K)`,
  has order `traceOrder` of its trace.
* `Matrix.SpecialLinearGroup.traceTriple_mem_markoffHurwitzSet` and
  `Matrix.SpecialLinearGroup.markoffHurwitzRotation_traceTriple`: trace triples lie on the
  Markoff–Hurwitz surface of level `tr ⁅A, B⁆ + 2`, and the rotation is the transvection
  `(A, B) ↦ (A, A B)`.
* `TauCeti.minimalPeriod_markoffHurwitzRotation_traceTriple`: for `tr ⁅A, B⁆ ≠ 2` and
  `(tr B, tr (A B)) ≠ (0, 0)`, the trace triple has rotation period `orderOf A`.

## References

* J. Bourgain, A. Gamburd and P. Sarnak, *Markoff surfaces and strong approximation: 1*,
  arXiv:1607.01530, §2, equations (6)–(15).
* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. 199 (2024), 301–443, Definition 5.1.4, Proposition 5.1.5 and Lemma 5.3.1.
-/

public section

namespace TauCeti

open Function Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### The trace order -/

/-- The *trace order* of `a`: the multiplicative order of the rotation matrix `!![0, 1; -1, a]`,
a determinant-one matrix of trace `a` (with the convention `orderOf` gives value `0` if no
positive power is the identity). -/
noncomputable def traceOrder (a : R) : ℕ :=
  orderOf (markoffHurwitzRotationMatrix a)

/-- The trace order is the order of the rotation matrix. -/
theorem traceOrder_def (a : R) : traceOrder a = orderOf (markoffHurwitzRotationMatrix a) := (rfl)

/-- The trace order of `a` divides `n` exactly when the `n`-th power of the rotation matrix is the
identity. -/
theorem traceOrder_dvd_iff_pow_eq_one {a : R} {n : ℕ} :
    traceOrder a ∣ n ↔ markoffHurwitzRotationMatrix a ^ n = 1 :=
  orderOf_dvd_iff_pow_eq_one

/-- The rotation matrix raised to the trace order is the identity. -/
@[simp]
theorem markoffHurwitzRotationMatrix_pow_traceOrder (a : R) :
    markoffHurwitzRotationMatrix a ^ traceOrder a = 1 :=
  pow_orderOf_eq_one _

/-- Over a finite ring the trace order is positive: the rotation matrix has determinant one, so it
is a unit of the finite matrix monoid. -/
theorem traceOrder_pos [Finite R] (a : R) : 0 < traceOrder a :=
  ((Matrix.isUnit_iff_isUnit_det _).2
    (by rw [det_markoffHurwitzRotationMatrix]; exact isUnit_one)).isOfFinOrder.orderOf_pos

/-- The trace order is unchanged under an injective ring homomorphism. -/
theorem traceOrder_map (f : R →+* S) (hf : Injective f) (a : R) :
    traceOrder (f a) = traceOrder a := by
  rw [traceOrder_def, traceOrder_def, ← markoffHurwitzRotationMatrix_map]
  exact orderOf_injective (f.mapMatrix : Matrix (Fin 2) (Fin 2) R →+* _).toMonoidHom
    (Matrix.map_injective hf) _

/-- The powers of the rotation matrix of trace `2`: `!![1 - n, n; -n, 1 + n]`. -/
theorem markoffHurwitzRotationMatrix_two_pow (n : ℕ) :
    markoffHurwitzRotationMatrix (2 : R) ^ n = !![1 - (n : R), n; -n, 1 + n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, markoffHurwitzRotationMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The powers of the rotation matrix of trace `-2`: `(-1)ⁿ • !![1 - n, -n; n, 1 + n]`. -/
theorem markoffHurwitzRotationMatrix_neg_two_pow (n : ℕ) :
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
  refine eq_of_forall_dvd fun n ↦ ?_
  rw [traceOrder_dvd_iff_pow_eq_one, ← ringChar.spec, markoffHurwitzRotationMatrix_two_pow]
  refine ⟨fun h ↦ by simpa using congrFun (congrFun h 0) 1, fun h ↦ ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]

/-- The trace order of `-2` is `lcm 2 (ringChar R)`; in odd characteristic `p` it is `2 p`. -/
theorem traceOrder_neg_two [Nontrivial R] : traceOrder (-2 : R) = Nat.lcm 2 (ringChar R) := by
  refine eq_of_forall_dvd fun n ↦ ?_
  rw [traceOrder_dvd_iff_pow_eq_one, markoffHurwitzRotationMatrix_neg_two_pow, Nat.lcm_dvd_iff,
    ← ringChar.spec]
  -- The power is the identity exactly when `n = 0` in `R` and `(-1) ^ n = 1`.
  have hpow : (-1 : R) ^ n • !![1 - (n : R), -n; n, 1 + n] = 1 ↔
      (n : R) = 0 ∧ (-1 : R) ^ n = 1 := by
    refine ⟨fun h ↦ ?_, fun ⟨hn, h1⟩ ↦ ?_⟩
    · have h01 : (n : R) = 0 := by simpa [Matrix.smul_apply] using congrFun (congrFun h 0) 1
      exact ⟨h01, by simpa [Matrix.smul_apply, h01] using congrFun (congrFun h 0) 0⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hn, h1]
  rw [hpow]
  by_cases h : (-1 : R) = 1
  · -- In characteristic `2` the sign condition is automatic and `ringChar R = 2`.
    simp only [h, one_pow, and_true]
    rw [ringChar.spec, neg_one_eq_one_iff.1 h, and_self]
  · rw [neg_one_pow_eq_one_iff_even h, even_iff_two_dvd, and_comm]

/-- The trace order of `0` is `4` when `2 ≠ 0`: the rotation matrix `!![0, 1; -1, 0]` squares to
`-1`. -/
theorem traceOrder_zero (h2 : (2 : R) ≠ 0) : traceOrder (0 : R) = 4 := by
  have hsq : markoffHurwitzRotationMatrix (0 : R) ^ 2 = -1 := by
    rw [sq, markoffHurwitzRotationMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hne : (-1 : Matrix (Fin 2) (Fin 2) R) ≠ 1 := by
    intro h
    have : (-1 : R) = 1 := by simpa using congrFun (congrFun h 0) 0
    exact h2 (by linear_combination -this)
  rw [traceOrder_def]
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rwa [pow_one, hsq])
    (by rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hsq, neg_one_sq])

section NoZeroDivisors

variable [NoZeroDivisors R]

/-- A vector `(b, c)` that is not an eigenvector of the rotation matrix, in the sense that the
determinant `b (a c - b) - c²` of the matrix with rows `(b, c)` and its image `(c, a c - b)` is
nonzero, is fixed by a power of the rotation matrix only if that power is the identity. -/
theorem markoffHurwitzRotationMatrix_pow_mulVec_eq_self_iff_of_det_ne_zero {a b c : R}
    (h : b * (a * c - b) - c * c ≠ 0) {n : ℕ} :
    markoffHurwitzRotationMatrix a ^ n *ᵥ ![b, c] = ![b, c] ↔
      markoffHurwitzRotationMatrix a ^ n = 1 := by
  refine ⟨fun hv ↦ ?_, fun h1 ↦ by rw [h1, one_mulVec]⟩
  -- The power also fixes the image `(c, a c - b)` of `(b, c)` under the rotation matrix.
  have hM : markoffHurwitzRotationMatrix a ^ n *ᵥ ![c, a * c - b] = ![c, a * c - b] := by
    rw [← markoffHurwitzRotationMatrix_mulVec_vecCons, mulVec_mulVec, ← pow_succ, pow_succ',
      ← mulVec_mulVec, hv]
  exact eq_one_of_mulVec_eq_self_fin_two hv hM h

/-- On the Markoff–Hurwitz surface of coefficient `c` and level `k`, a triple with `x i ^ 2 ≠ k`
has period exactly `traceOrder (c * x i)` under the rotation about `i`. The quantity `x i ^ 2 - k`
is the determinant of the two other coordinates and their image under the rotation matrix, so its
nonvanishing says that they are not an eigenvector. No condition on the trace `c * x i` is needed;
in particular this covers the repeated-root traces `c * x i = ±2`, where the rotation matrix is a
nontrivial Jordan block. -/
theorem minimalPeriod_markoffHurwitzRotation_of_sq_ne {c k : R} {i : Fin 3} {x : Fin 3 → R}
    (hx : x ∈ markoffHurwitzSet 3 c k) (hk : x i ^ 2 ≠ k) :
    minimalPeriod (markoffHurwitzRotation c i) x = traceOrder (c * x i) := by
  have hX : x i ^ 2 + x (i + 1) ^ 2 + x (i + 2) ^ 2 = c * x i * x (i + 1) * x (i + 2) + k := by
    rw [mem_markoffHurwitzSet, ← Equiv.sum_comp (Equiv.addLeft i),
      ← Equiv.prod_comp (Equiv.addLeft i)] at hx
    simpa [Fin.sum_univ_three, Fin.prod_univ_three, mul_assoc] using hx
  have hdet : x (i + 1) * (c * x i * x (i + 2) - x (i + 1)) - x (i + 2) * x (i + 2) ≠ 0 :=
    fun h ↦ hk (by linear_combination hX + h)
  refine eq_of_forall_dvd fun n ↦ ?_
  rw [← isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_markoffHurwitzRotation_iff,
    markoffHurwitzRotationMatrix_pow_mulVec_eq_self_iff_of_det_ne_zero hdet,
    traceOrder_dvd_iff_pow_eq_one]

end NoZeroDivisors

section IsDomain

variable [IsDomain R]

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
    refine eq_one_of_mulVec_eq_self_fin_two hv hw fun h0 ↦ ha ?_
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
  rw [← traceOrder_map (algebraMap K L) (algebraMap K L).injective, traceOrder_def,
    orderOf_eq_orderOf_iff]
  exact fun n ↦ markoffHurwitzRotationMatrix_pow_eq_one_iff hμ ha'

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
    -- The Frobenius `x ↦ x ^ q` is a `K`-algebra map, so it sends roots to roots.
    have h : FiniteField.frobeniusAlgHom K (AlgebraicClosure K) μ ^ 2 -
        algebraMap K (AlgebraicClosure K) a * FiniteField.frobeniusAlgHom K (AlgebraicClosure K) μ +
          1 = 0 := by
      simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, AlgHom.commutes] using
        congrArg (FiniteField.frobeniusAlgHom K (AlgebraicClosure K)) hμ
    rwa [FiniteField.frobeniusAlgHom_apply] at h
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
  obtain ⟨b, c, rfl⟩ : ∃ b c, v = ![b, c] := ⟨v 0, v 1, (FinVec.etaExpand_eq v).symm⟩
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
      fin_cases j <;> simp [mul_div_cancel₀ _ hb]
    rw [hvμ, mulVec_smul, markoffHurwitzRotationMatrix_pow_mulVec_eigenvector hμ, smul_smul] at h
    simpa [hb] using congrFun h 0
  · exact (markoffHurwitzRotationMatrix_pow_mulVec_eq_self_iff_of_det_ne_zero hdet).1 h

/-- A triple with `(c x i)² ≠ 4`, whose two other coordinates are not both zero, has period
exactly `traceOrder (c * x i)` under the rotation about `i`. -/
theorem minimalPeriod_markoffHurwitzRotation {c : K} {i : Fin 3} {x : Fin 3 → K}
    (ha : (c * x i) ^ 2 ≠ 4) (hx : x (i + 1) ≠ 0 ∨ x (i + 2) ≠ 0) :
    minimalPeriod (markoffHurwitzRotation c i) x = traceOrder (c * x i) := by
  have hv : ![x (i + 1), x (i + 2)] ≠ 0 := by simpa [or_iff_not_imp_left] using hx
  refine eq_of_forall_dvd fun n ↦ ?_
  rw [← isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_markoffHurwitzRotation_iff,
    markoffHurwitzRotationMatrix_pow_mulVec_eq_self_iff ha hv, traceOrder_dvd_iff_pow_eq_one]

/-- Every point of the level-zero conic section with `x i = a` and `(c a)² ≠ 4` has period
exactly `traceOrder (c * a)` under the rotation about `i`. -/
theorem minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzConic {c : K} {i : Fin 3}
    {a : K} {x : Fin 3 → K} (hx : x ∈ markoffHurwitzConic c 0 i a) (ha : (c * a) ^ 2 ≠ 4) :
    minimalPeriod (markoffHurwitzRotation c i) x = traceOrder (c * a) := by
  obtain ⟨hX, hx0, rfl⟩ := mem_markoffHurwitzConic_iff.1 hx
  refine minimalPeriod_markoffHurwitzRotation ha ?_
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  -- At level zero, the Markoff equation with the two other coordinates zero forces `x i ^ 2 = 0`.
  have hi : x i = 0 := by
    rw [mem_markoffHurwitzSet, Finset.prod_eq_zero (Finset.mem_univ (i + 1)) h₁,
      ← Equiv.sum_comp (Equiv.addLeft i)] at hX
    simpa [Fin.sum_univ_three, h₁, h₂] using hX
  exact hx0 (funext_fin_three i hi h₁ h₂)

/-- **The exact rotation order at every level.** On the Markoff–Hurwitz surface of coefficient
`c` and level `k` with `c ^ 2 * k ≠ 4`, a triple whose two coordinates other than the `i`-th are not
both zero has period exactly `traceOrder (c * x i)` under the rotation about `i`. For `c = 1` and
`k = t + 2` this is the trace-coordinate surface of commutator trace `t`, and the hypothesis is
`t ≠ 2`; the trace `x i` may be `±2`. -/
theorem minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzSet {c k : K} {i : Fin 3}
    {x : Fin 3 → K} (hx : x ∈ markoffHurwitzSet 3 c k) (hk : c ^ 2 * k ≠ 4)
    (hyz : x (i + 1) ≠ 0 ∨ x (i + 2) ≠ 0) :
    minimalPeriod (markoffHurwitzRotation c i) x = traceOrder (c * x i) := by
  by_cases h : x i ^ 2 = k
  · -- Then `(c * x i) ^ 2 = c ^ 2 * k ≠ 4`, the case of distinct eigenvalues.
    exact minimalPeriod_markoffHurwitzRotation (by rwa [mul_pow, h]) hyz
  · exact minimalPeriod_markoffHurwitzRotation_of_sq_ne hx h

/-! ### Orders of elements of `SL(2, K)` -/

/-- **The trace order is the order of every non-scalar matrix of determinant one.** Over a field,
a non-scalar `2 × 2` matrix `M` of determinant one is similar to the companion matrix
`!![0, -1; 1, trace M]` of `X² - (trace M) X + 1`, the transpose of the rotation matrix of
`trace M`, so its order is `traceOrder (trace M)`. -/
theorem orderOf_eq_traceOrder_trace {M : Matrix (Fin 2) (Fin 2) K} (hdet : M.det = 1)
    (hM : M ∉ Set.range (Matrix.scalar (Fin 2))) : orderOf M = traceOrder M.trace := by
  obtain ⟨P, hP, hMP⟩ := exists_det_ne_zero_mul_eq_mul_companionFinTwo hM
  have hPu : IsUnit P := (isUnit_iff_isUnit_det P).2 hP.isUnit
  have hC : companionFinTwo M.trace M.det = (markoffHurwitzRotationMatrix M.trace)ᵀ := by
    rw [hdet, companionFinTwo_def, markoffHurwitzRotationMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hC] at hMP
  rw [traceOrder_def, orderOf_eq_orderOf_iff]
  intro n
  -- `P` intertwines the powers: `P * (L ^ n)ᵀ = M ^ n * P`.
  have hn : P * (markoffHurwitzRotationMatrix M.trace ^ n)ᵀ = M ^ n * P := by
    rw [transpose_pow]
    exact SemiconjBy.pow_right hMP.symm n
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact transpose_eq_one.1 (hPu.mul_left_cancel (by rw [hn, h, one_mul, mul_one]))
  · exact hPu.mul_right_cancel (by rw [← hn, h, transpose_one, mul_one, one_mul])

open scoped MatrixGroups in
/-- **The trace order is the order of every noncentral element of `SL(2, K)`** over a field: such
an element is not a scalar matrix, so `TauCeti.orderOf_eq_traceOrder_trace` applies. -/
theorem orderOf_eq_traceOrder_trace_of_notMem_center {A : SL(2, K)}
    (hA : A ∉ Subgroup.center SL(2, K)) :
    orderOf A = traceOrder (A : Matrix (Fin 2) (Fin 2) K).trace := by
  have hM : (A : Matrix (Fin 2) (Fin 2) K) ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨r, hr⟩
    refine hA (Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨r, ?_, hr⟩)
    simpa [← hr] using A.det_coe
  rw [← orderOf_eq_traceOrder_trace A.det_coe hM, ← Matrix.SpecialLinearGroup.coeMonoidHom_apply,
    orderOf_injective _ Matrix.SpecialLinearGroup.coeMonoidHom_injective]

end Field

end TauCeti

/-! ### Trace triples of pairs in `SL(2, R)` -/

namespace Matrix.SpecialLinearGroup

open TauCeti
open scoped commutatorElement MatrixGroups

variable {R : Type*} [CommRing R]

/-- **The Fricke identity on the Markoff–Hurwitz surface.** The trace triple
`(tr A, tr B, tr (A B))` of a pair in `SL(2, R)` lies on the Markoff–Hurwitz surface
`x² + y² + z² = x y z + k` of coefficient `1` and level `k = tr ⁅A, B⁆ + 2`. -/
theorem traceTriple_mem_markoffHurwitzSet (A B : SL(2, R)) :
    ![(A : Matrix (Fin 2) (Fin 2) R).trace, (B : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace] ∈
      markoffHurwitzSet 3 1 (((⁅A, B⁆ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace + 2) := by
  rw [mem_markoffHurwitzSet, Matrix.SpecialLinearGroup.trace_commutatorElement_fin_two]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, cons_val]
  ring

/-- The rotation `(x, y, z) ↦ (x, z, x z - y)` about the first coordinate sends the trace triple of
`(A, B)` to the trace triple of `(A, A B)`: it is the trace transformation of the transvection
`(a, b) ↦ (a, a b)` of the free group on `a, b`. -/
theorem markoffHurwitzRotation_traceTriple (A B : SL(2, R)) :
    markoffHurwitzRotation 1 0 ![(A : Matrix (Fin 2) (Fin 2) R).trace,
        (B : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace] =
      ![(A : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace,
        ((A * (A * B) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace] := by
  rw [markoffHurwitzRotation_zero_apply, ← mul_assoc, ← sq,
    Matrix.SpecialLinearGroup.trace_sq_mul_fin_two]
  simp

end Matrix.SpecialLinearGroup

namespace TauCeti

open Function

open scoped commutatorElement MatrixGroups in
/-- **The rotation order of a trace triple is the order of the first matrix.** For `A, B` in
`SL(2, K)` with `tr ⁅A, B⁆ ≠ 2` and `(tr B, tr (A B)) ≠ (0, 0)`, the trace triple
`(tr A, tr B, tr (A B))` has period exactly `orderOf A` under the rotation
`(x, y, z) ↦ (x, z, x z - y)` of `Matrix.SpecialLinearGroup.markoffHurwitzRotation_traceTriple`.
The condition on the commutator makes `A` noncentral. -/
theorem minimalPeriod_markoffHurwitzRotation_traceTriple {K : Type*} [Field K] {A B : SL(2, K)}
    (ht : ((⁅A, B⁆ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K).trace ≠ 2)
    (hB : (B : Matrix (Fin 2) (Fin 2) K).trace ≠ 0 ∨
      ((A * B : SL(2, K)) : Matrix (Fin 2) (Fin 2) K).trace ≠ 0) :
    minimalPeriod (markoffHurwitzRotation 1 0) ![(A : Matrix (Fin 2) (Fin 2) K).trace,
        (B : Matrix (Fin 2) (Fin 2) K).trace,
        ((A * B : SL(2, K)) : Matrix (Fin 2) (Fin 2) K).trace] = orderOf A := by
  -- A central `A` commutes with `B`, so its commutator with `B` would have trace `2`.
  have hA : A ∉ Subgroup.center SL(2, K) := fun hA ↦ ht <| by
    rw [commutatorElement_eq_one_iff_commute.2 (Subgroup.mem_center_iff.1 hA B).symm]
    simp [Matrix.trace_one]
  rw [minimalPeriod_markoffHurwitzRotation_of_mem_markoffHurwitzSet
      (A.traceTriple_mem_markoffHurwitzSet B) (fun h ↦ ht (by linear_combination h))
      (by simpa using hB), one_mul, orderOf_eq_traceOrder_trace_of_notMem_center hA]
  simp

end TauCeti
