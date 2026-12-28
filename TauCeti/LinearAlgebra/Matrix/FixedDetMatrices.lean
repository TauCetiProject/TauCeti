/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.Algebra.Module.Primitive.Basic
import TauCeti.Algebra.Module.Primitive.Matrix

/-!
# Upper-triangular representatives of integral matrices of fixed determinant

Mathlib's `FixedDetMatrices.reps n` is the set of integral matrices `(a b; 0 d)` with `ad = n`,
`0 < a` and `0 ≤ b < |d|`, and Mathlib proves (`FixedDetMatrices.reduce_mem_reps`) that, for
`n ≠ 0`, the reduction algorithm carries every determinant-`n` matrix into it. This file completes
that to the statement that `FixedDetMatrices.reps n` is a set of representatives for the action of
`SL(2, ℤ)` by left multiplication on the determinant-`n` matrices, `n ≠ 0`, and counts it.
Since the adjugate reverses products and inverts `SL(2, ℤ)`, the adjugates `(d -b; 0 a)` of the
representatives are a set of representatives for the action by right multiplication.
It also records that only finitely many integral matrices of a given determinant have entries
bounded by a given constant. Restricted to the primitive matrices, those whose entries have greatest
common divisor one, the representatives `FixedDetMatrices.primitiveReps n` are the
`(a b; 0 d)` with `gcd(a, b, d) = 1`; among them are the diagonal matrices `(a 0; 0 d)` with
coprime `a > 0` and `d ≠ 0` (`FixedDetMatrices.diagonal_mem_primitiveReps`). At a squarefree
determinant every representative is primitive, since a common factor of the entries would
contribute its square to the determinant. At the square `p²` of a prime the only imprimitive one
is the scalar matrix `p`: the diagonal of `(a b; 0 d)` is `(1, p²)`, `(p, p)` or `(p², 1)`, only
`(p, p)` leaves room for a common factor, and then `p ∣ b` with `0 ≤ b < p` forces `b = 0`.

## Main results

* `FixedDetMatrices.exists_smul_mem_reps`: for `n ≠ 0`, every determinant-`n` matrix can be moved
  into `FixedDetMatrices.reps n` by `SL(2, ℤ)`.
* `FixedDetMatrices.eq_one_of_smul_mem_reps`: the only `g ∈ SL(2, ℤ)` moving a matrix of
  `FixedDetMatrices.reps n` into `FixedDetMatrices.reps n` is `g = 1`; hence
  (`FixedDetMatrices.eq_of_smul_eq_of_mem_reps`) two matrices of `FixedDetMatrices.reps n` in the
  same `SL(2, ℤ)`-orbit are equal.
* `FixedDetMatrices.exists_smul_eq_of_map_mk_eq`: over a commutative ring `R`, two matrices of
  determinant `m`, a nonzerodivisor, that are congruent modulo `m` are in the same `SL(ι, R)`-orbit;
  hence (`FixedDetMatrices.finite_orbitRel_quotient`) there are finitely many orbits if `R ⧸ m` is
  finite.
* `FixedDetMatrices.adjugate_mul_eq_adjugate_iff_inv_smul_eq`: over a commutative ring,
  `adjugate A * g = adjugate B` exactly when `g⁻¹ • A = B`, for `g ∈ SL(2, R)`.
* `FixedDetMatrices.exists_mem_reps_eq_adjugate_mul`,
  `FixedDetMatrices.eq_of_adjugate_mul_eq_of_mem_reps` and
  `FixedDetMatrices.eq_one_of_adjugate_mul_eq_of_mem_reps`: for `n ≠ 0`, every determinant-`n`
  matrix is `adjugate B * g` for exactly one `B ∈ FixedDetMatrices.reps n` and one
  `g ∈ SL(2, ℤ)`.
* `FixedDetMatrices.pos_val_one_one_of_mem_reps`: a representative `(a b; 0 d)` of positive
  determinant has `0 < d`.
* `FixedDetMatrices.repsEquiv`: the representatives are parametrized by positive factor pairs
  `(a, d)` of `|n|` and residues `0 ≤ b < d`; `FixedDetMatrices.prod_toFinset_reps` and
  `FixedDetMatrices.sum_toFinset_reps` reindex products and sums over the representatives by it.
* `FixedDetMatrices.ncard_reps`: `FixedDetMatrices.reps n` has `σ₁(|n|)` elements.
* `FixedDetMatrices.sum_reps_pow`: for even `w`, the sum of `dʷ` over the representatives
  `(a b; 0 d)` is `σ_{w+1}(|n|)`.
* `FixedDetMatrices.finite_setOf_abs_le`: there are only finitely many integral matrices of
  determinant `n` whose entries are at most `B` in absolute value.
* `FixedDetMatrices.toGL`: for `n ≠ 0`, an integral matrix of determinant `n` as an element of
  `GL(m, ℚ)`, on which left multiplication by `SL(m, ℤ)` is multiplication by its image
  (`FixedDetMatrices.toGL_smul`), and `FixedDetMatrices.toGLReal`, its image in `GL(m, ℝ)`.
* `FixedDetMatrices.isPrimitive_smul_iff`: left multiplication by `SL(m, ℤ)` preserves
  primitivity.
* `FixedDetMatrices.primitiveReps`: the primitive matrices of `FixedDetMatrices.reps n`, and
  `FixedDetMatrices.exists_smul_mem_primitiveReps`: for `n ≠ 0` every primitive matrix of
  determinant `n` can be moved into them by `SL(2, ℤ)`.
* `FixedDetMatrices.primitiveReps_eq_toFinset_reps_of_squarefree`: at a squarefree determinant
  every representative is primitive.
* `FixedDetMatrices.scalarRep p`: the scalar matrix `p`, of determinant `p²`, and
  `FixedDetMatrices.toFinset_reps_eq_insert_scalarRep_primitiveReps`: for prime `p` the
  representatives of determinant `p²` are the primitive ones and `scalarRep p`.
* `FixedDetMatrices.scaleRep`: multiplication of the upper-right residue by a unit modulo the
  determinant. It permutes `primitiveReps` and preserves both diagonal entries.

## Provenance

Chris Birkbeck formalized the upper-triangular representatives. Xiangmiao Yin contributed the
squarefree-determinant and coprime-entry criteria for primitivity in
[Tau Ceti #52289](https://github.com/TauCetiProject/TauCeti/pull/52289) and
[Tau Ceti #52293](https://github.com/TauCetiProject/TauCeti/pull/52293), respectively.
The action `FixedDetMatrices.scaleRep` and its permutation lemmas are adapted from
[mo271’s Tau Ceti #41736](https://github.com/TauCetiProject/TauCeti/pull/41736).

## References

* A. Popa and D. Zagier, *An elementary proof of the Eichler--Selberg trace formula*,
  J. Reine Angew. Math. 762 (2020), 105--122, arXiv:1711.00327, Sections 1–2: these are the
  representatives `ℳₙ^∞` of `Γ \ ℳₙ` fixing `∞`.
-/

public section

open Matrix
open scoped MatrixGroups nonZeroDivisors

/-- The diagonal matrix with entries `a` and `b` in the determinant fibre over `a * b`. -/
def FixedDetMatrix.diagonal {R : Type*} [CommRing R] {n : R} (a b : R) (h : a * b = n) :
    FixedDetMatrix (Fin 2) R n :=
  ⟨!![a, 0; 0, b], by simp [Matrix.det_fin_two_of, h]⟩

/-- The underlying matrix of a diagonal element of a determinant fibre. -/
@[simp]
theorem FixedDetMatrix.val_diagonal {R : Type*} [CommRing R] {n : R} (a b : R) (h : a * b = n) :
    (FixedDetMatrix.diagonal a b h).val = !![a, 0; 0, b] := (rfl)

namespace FixedDetMatrices

variable {n : ℤ}

/-- Every determinant-`n` matrix can be moved into `reps n` by left
multiplication by `SL(2, ℤ)`, when `n ≠ 0`. -/
theorem exists_smul_mem_reps (hn : n ≠ 0) (A : FixedDetMatrix (Fin 2) ℤ n) :
    ∃ g : SL(2, ℤ), g • A ∈ reps n := by
  induction A using induction_on hn with
  | h0 A h₁₀ h₀₀ h₀₁ h₁₁ => exact ⟨1, by simpa using ⟨h₁₀, h₀₀, h₀₁, h₁₁⟩⟩
  | hS B hB | hT B hB =>
    obtain ⟨g, hg⟩ := hB
    exact ⟨g * _⁻¹, by rwa [mul_smul, inv_smul_smul]⟩

/-- Two matrices of the same determinant `m`, a nonzerodivisor, that are congruent modulo `m` differ
by left multiplication by a matrix of determinant one. -/
theorem exists_smul_eq_of_map_mk_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {m : R}
    (hm : m ∈ R⁰) {A B : FixedDetMatrix ι R m}
    (h : A.val.map (Ideal.Quotient.mk (Ideal.span {m})) =
      B.val.map (Ideal.Quotient.mk (Ideal.span {m}))) :
    ∃ g : SpecialLinearGroup ι R, g • A = B := by
  -- `(B - A) * adjugate A` is divisible by `m`; write it as `m • C` and take `g = 1 + C`.
  have hdvd (i j : ι) : ∃ c, B.val i j - A.val i j = m * c := by
    have := congrFun₂ h i j
    rw [map_apply, map_apply, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
      Ideal.mem_span_singleton] at this
    exact this
  choose C hC using hdvd
  have hBA : B.val = A.val + m • of C := by ext i j; simp [← hC]
  have hg : (1 + of C * A.val.adjugate) * A.val = B.val := by
    rw [add_mul, one_mul, Matrix.mul_assoc, adjugate_mul, A.property, hBA, Matrix.mul_smul,
      Matrix.mul_one]
  have hdet : (1 + of C * A.val.adjugate).det = 1 := by
    refine (mul_cancel_right_mem_nonZeroDivisors hm).1 ?_
    have := congrArg det hg
    rw [det_mul, A.property, B.property] at this
    rwa [one_mul]
  exact ⟨⟨_, hdet⟩, ext' _ _ ((smul_coe _ _ _ _ _).trans hg)⟩

/-- **Finitely many orbits of matrices of fixed determinant.** If `m` is a nonzerodivisor of `R` and
`R ⧸ m` is finite, then `SL(ι, R)` has finitely many orbits on the matrices of determinant `m`. -/
theorem finite_orbitRel_quotient {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {m : R}
    (hm : m ∈ R⁰) [Finite (R ⧸ Ideal.span {m})] :
    Finite (MulAction.orbitRel.Quotient (SpecialLinearGroup ι R) (FixedDetMatrix ι R m)) := by
  let f (A : FixedDetMatrix ι R m) : Matrix ι ι (R ⧸ Ideal.span {m}) :=
    A.val.map (Ideal.Quotient.mk (Ideal.span {m}))
  have : Finite (Matrix ι ι (R ⧸ Ideal.span {m})) := inferInstanceAs (Finite (ι → ι → _))
  have : Finite (Quotient (Setoid.ker f)) := .of_equiv _ (Setoid.quotientKerEquivRange f).symm
  have hle : Setoid.ker f ≤ MulAction.orbitRel (SpecialLinearGroup ι R) (FixedDetMatrix ι R m) :=
    fun _ _ h ↦ MulAction.orbitRel_apply.2 <|
      exists_smul_eq_of_map_mk_eq hm (Setoid.ker_def.1 h).symm
  exact .of_surjective (Quotient.map' id hle) (Quotient.ind fun A ↦ ⟨Quotient.mk _ A, rfl⟩)

/-- The entries of `g • A` for `g ∈ SL(2, R)` and a `2 × 2` matrix `A` of fixed determinant. -/
theorem smul_coe_apply {R : Type*} [CommRing R] {m : R} (g : SpecialLinearGroup (Fin 2) R)
    (A : FixedDetMatrix (Fin 2) R m) (i j : Fin 2) :
    (g • A).val i j = g i 0 * A.val 0 j + g i 1 * A.val 1 j := by
  rw [smul_coe, Matrix.mul_apply, Fin.sum_univ_two]

/-- No nontrivial element of `SL(2, ℤ)` moves a representative to a representative: if `A` and
`g • A` both lie in `reps n`, then `g = 1`. -/
theorem eq_one_of_smul_mem_reps {A : FixedDetMatrix (Fin 2) ℤ n} {g : SL(2, ℤ)}
    (hA : A ∈ reps n) (hgA : g • A ∈ reps n) : g = 1 := by
  obtain ⟨hA₁₀, hA₀₀, hA₀₁, hA₁₁⟩ := hA
  obtain ⟨hg₁₀, h₀₀, h₀₁, h₁₁⟩ := hgA
  simp only [smul_coe_apply, hA₁₀, mul_zero, add_zero, mul_eq_zero, hA₀₀.ne', or_false]
    at hg₁₀ h₀₀
  have hdet : g 0 0 * g 1 1 = 1 := by
    simpa only [det_fin_two, hg₁₀, mul_zero, sub_zero] using g.det_coe
  have hg₀₀ := Int.eq_one_of_mul_eq_one_right (nonneg_of_mul_nonneg_left h₀₀.le hA₀₀) hdet
  rw [hg₀₀, one_mul] at hdet
  simp only [smul_coe_apply, hg₀₀, hg₁₀, hdet, one_mul, zero_mul, zero_add] at h₀₁ h₁₁
  -- `g 0 1 * A 1 1` is a multiple of `|A 1 1|` of absolute value less than `|A 1 1|`
  have hg₀₁ : g 0 1 * A.val 1 1 = 0 :=
    Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).2 (dvd_mul_left _ _)) <| by
      simpa only [add_sub_cancel_left] using abs_sub_lt_of_nonneg_of_lt h₀₁
        ((le_abs_self _).trans_lt h₁₁) hA₀₁ ((le_abs_self _).trans_lt hA₁₁)
  rw [mul_eq_zero, or_iff_left (abs_pos.mp ((abs_nonneg _).trans_lt hA₁₁))] at hg₀₁
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hg₀₀, hg₀₁, hg₁₀, hdet]

/-- Two matrices of `reps n` in the same `SL(2, ℤ)`-orbit are equal. -/
theorem eq_of_smul_eq_of_mem_reps {A B : FixedDetMatrix (Fin 2) ℤ n} {g : SL(2, ℤ)}
    (hA : A ∈ reps n) (hB : B ∈ reps n) (h : g • A = B) : A = B := by
  subst h
  rw [eq_one_of_smul_mem_reps hA hB, one_smul]

/-- **The orbits of right multiplication by `SL(2, ℤ)`**: for `n ≠ 0`, every orbit of right
multiplication by `SL(2, ℤ)` on the determinant-`n` matrices contains the adjugate `(d -b; 0 a)` of
a representative `(a b; 0 d) ∈ reps n`: every such matrix is `adjugate B * g` with `B ∈ reps n` and
`g ∈ SL(2, ℤ)`. Both `B` and `g` are unique (`eq_of_adjugate_mul_eq_of_mem_reps`,
`eq_one_of_adjugate_mul_eq_of_mem_reps`). -/
theorem exists_mem_reps_eq_adjugate_mul (hn : n ≠ 0) (A : FixedDetMatrix (Fin 2) ℤ n) :
    ∃ B ∈ reps n, ∃ g : SL(2, ℤ), A.val = adjugate B.val * g := by
  have hA : (adjugate A.val).det = n := by simpa [det_adjugate] using A.property
  obtain ⟨g, hg⟩ := exists_smul_mem_reps hn ⟨_, hA⟩
  refine ⟨_, hg, g, ?_⟩
  simp [smul_coe _ _ _ g ⟨_, hA⟩, adjugate_mul_distrib, adjugate_adjugate', Matrix.mul_assoc,
    adjugate_mul]

/-- **Right multiplication on adjugates is left multiplication by the inverse**: for `2 × 2`
matrices `A`, `B` of determinant `m` over a commutative ring and `g ∈ SL(2, R)`,
`adjugate A * g = adjugate B` exactly when `g⁻¹ • A = B`, since the adjugate reverses products
and sends `g` to `g⁻¹`. -/
theorem adjugate_mul_eq_adjugate_iff_inv_smul_eq {R : Type*} [CommRing R] {m : R}
    {A B : FixedDetMatrix (Fin 2) R m} {g : SpecialLinearGroup (Fin 2) R} :
    adjugate A.val * g = adjugate B.val ↔ g⁻¹ • A = B := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · simpa [smul_coe, adjugate_mul_distrib, adjugate_adjugate'] using congrArg adjugate h
  · simp [← h, smul_coe, adjugate_mul_distrib, adjugate_adjugate']

/-- No nontrivial element of `SL(2, ℤ)` moves the adjugate of a representative to the adjugate of
a representative by right multiplication: if `A, B ∈ reps n` and `adjugate A * g = adjugate B`,
then `g = 1`. -/
theorem eq_one_of_adjugate_mul_eq_of_mem_reps {A B : FixedDetMatrix (Fin 2) ℤ n} {g : SL(2, ℤ)}
    (hA : A ∈ reps n) (hB : B ∈ reps n) (h : adjugate A.val * g = adjugate B.val) : g = 1 :=
  inv_eq_one.mp <| eq_one_of_smul_mem_reps hA <|
    (adjugate_mul_eq_adjugate_iff_inv_smul_eq.mp h).symm ▸ hB

/-- Two matrices of `reps n` whose adjugates differ by right multiplication by `SL(2, ℤ)` are
equal: the adjugates of the representatives lie in distinct orbits. -/
theorem eq_of_adjugate_mul_eq_of_mem_reps {A B : FixedDetMatrix (Fin 2) ℤ n} {g : SL(2, ℤ)}
    (hA : A ∈ reps n) (hB : B ∈ reps n) (h : adjugate A.val * g = adjugate B.val) : A = B :=
  eq_of_smul_eq_of_mem_reps hA hB (adjugate_mul_eq_adjugate_iff_inv_smul_eq.mp h)

/-- The diagonal entries of an upper-triangular `2 × 2` matrix of determinant `m` multiply to
`m`. -/
lemma apply_zero_zero_mul_apply_one_one {R : Type*} [CommRing R] {m : R}
    {A : FixedDetMatrix (Fin 2) R m} (h : A.val 1 0 = 0) : A.val 0 0 * A.val 1 1 = m := by
  simpa only [det_fin_two, h, mul_zero, sub_zero] using A.property

/-- The lower-right entry of an upper-triangular `2 × 2` matrix divides its determinant. -/
theorem apply_one_one_dvd_of_apply_one_zero_eq_zero {R : Type*} [CommRing R] {m : R}
    {A : FixedDetMatrix (Fin 2) R m} (h : A.val 1 0 = 0) : A.val 1 1 ∣ m :=
  ⟨A.val 0 0, by rw [mul_comm, apply_zero_zero_mul_apply_one_one h]⟩

/-- A representative `(a b; 0 d)` of positive determinant has `0 < d`. -/
theorem pos_val_one_one_of_mem_reps (hn : 0 < n) {A : FixedDetMatrix (Fin 2) ℤ n}
    (hA : A ∈ reps n) : 0 < A.val 1 1 :=
  pos_of_mul_pos_right ((apply_zero_zero_mul_apply_one_one hA.1).symm ▸ hn) hA.2.1.le

/-- For an upper-triangular representative of positive determinant, the ratio of the
upper-right entry to the lower-right entry lies in the half-open unit interval. -/
theorem div_mem_Ico_of_mem_reps {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hn : 0 < n) {A : FixedDetMatrix (Fin 2) ℤ n} (hA : A ∈ reps n) :
    (A.val 0 1 / A.val 1 1 : K) ∈ Set.Ico 0 1 := by
  have hd := pos_val_one_one_of_mem_reps hn hA
  have hb : A.val 0 1 < A.val 1 1 := by
    simpa only [abs_of_nonneg hA.2.2.1, abs_of_pos hd] using hA.2.2.2
  exact ⟨div_nonneg (by exact_mod_cast hA.2.2.1) (by exact_mod_cast hd.le),
    (div_lt_one (by exact_mod_cast hd)).2 (by exact_mod_cast hb)⟩

/-- A representative `(a b; 0 d) ∈ reps n` has nonzero lower-right entry `d ≠ 0`. -/
theorem apply_one_one_ne_zero_of_mem_reps {A : FixedDetMatrix (Fin 2) ℤ n} (hA : A ∈ reps n) :
    A.val 1 1 ≠ 0 :=
  abs_pos.mp ((abs_nonneg _).trans_lt hA.2.2.2)

/-- For an upper-triangular `2 × 2` integral matrix of determinant `n`, the absolute values of the
diagonal entries multiply to `|n|`. -/
theorem natAbs_apply_zero_zero_mul_natAbs_apply_one_one {A : FixedDetMatrix (Fin 2) ℤ n}
    (h : A.val 1 0 = 0) : (A.val 0 0).natAbs * (A.val 1 1).natAbs = n.natAbs := by
  rw [← Int.natAbs_mul, apply_zero_zero_mul_apply_one_one h]

/-- **The upper-triangular representatives, explicitly parametrized.** For `n ≠ 0`, a
representative `(a b; 0 d)` is recorded by the positive factor pair `(|a|, |d|)` of `|n|`
and the residue `b ∈ Fin |d|`. The inverse gives `d` the sign of `n`.

This is the summation interface for the representatives: an invariant may be summed first over
factor pairs and then over the upper-right entry. -/
def repsEquiv (hn : n ≠ 0) :
    reps n ≃ Σ p : ↥n.natAbs.divisorsAntidiagonal, Fin p.val.2 where
  toFun A :=
    ⟨⟨((A.val.val 0 0).natAbs, (A.val.val 1 1).natAbs), by
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨natAbs_apply_zero_zero_mul_natAbs_apply_one_one A.property.1,
        Int.natAbs_ne_zero.mpr hn⟩⟩,
      ⟨(A.val.val 0 1).natAbs, by
        zify
        exact A.property.2.2.2⟩⟩
  invFun x :=
    ⟨⟨!![(x.1.val.1 : ℤ), (x.2 : ℕ); 0, n.sign * x.1.val.2], by
        calc _ = n.sign * ((x.1.val.1 * x.1.val.2 : ℕ) : ℤ) := by simp [mul_left_comm]
          _ = n := by
            rw [(Nat.mem_divisorsAntidiagonal.mp x.1.property).1, Int.sign_mul_natAbs]⟩,
      by
        refine ⟨rfl, Nat.cast_pos.mpr (Nat.pos_of_ne_zero
          (Nat.left_ne_zero_of_mem_divisorsAntidiagonal x.1.property)), Int.natCast_nonneg _, ?_⟩
        simp [abs_mul, Int.abs_sign_of_ne_zero hn, x.2.isLt]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    -- the lower-right entry has the sign of `n`, since `n = a * d` with `0 < a`
    exacts [Int.natAbs_of_nonneg A.property.2.1.le, Int.natAbs_of_nonneg A.property.2.2.1,
      A.property.1.symm, by
        simp [← apply_zero_zero_mul_apply_one_one A.property.1,
          Int.sign_eq_one_of_pos A.property.2.1, Int.sign_mul_abs]]
  right_inv x := by
    refine Sigma.ext ?_ ?_
    · apply Subtype.ext
      simp [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn]
    · rw [Fin.heq_ext_iff (by simp [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hn])]
      simp

/-- The factor pair recording a representative `(a b; 0 d)` is `(|a|, |d|)`. -/
@[simp]
theorem coe_repsEquiv_apply_fst (hn : n ≠ 0) (A : reps n) :
    ((repsEquiv hn A).1 : ℕ × ℕ) = ((A.val.val 0 0).natAbs, (A.val.val 1 1).natAbs) := (rfl)

/-- The residue recording a representative `(a b; 0 d)` is `|b|`. -/
@[simp]
theorem coe_repsEquiv_apply_snd (hn : n ≠ 0) (A : reps n) :
    ((repsEquiv hn A).2 : ℕ) = (A.val.val 0 1).natAbs := (rfl)

/-- The matrix represented by a factor pair `(a, d)` and a residue `b` is
`(a b; 0, sign(n)d)`. -/
@[simp]
theorem coe_repsEquiv_symm_apply (hn : n ≠ 0)
    (x : Σ p : ↥n.natAbs.divisorsAntidiagonal, Fin p.val.2) :
    ((repsEquiv hn).symm x : FixedDetMatrix (Fin 2) ℤ n).val =
      !![(x.1.val.1 : ℤ), (x.2 : ℕ); 0, n.sign * x.1.val.2] := (rfl)

/-- The upper-left entry of the representative of a factor pair `(a, d)` and a residue `b` is
`a`. -/
theorem coe_repsEquiv_symm_apply_zero_zero (hn : n ≠ 0)
    (x : Σ p : ↥n.natAbs.divisorsAntidiagonal, Fin p.val.2) :
    ((repsEquiv hn).symm x : FixedDetMatrix (Fin 2) ℤ n).val 0 0 = x.1.val.1 := (rfl)

/-- The upper-right entry of the representative of a factor pair `(a, d)` and a residue `b` is
`b`. -/
theorem coe_repsEquiv_symm_apply_zero_one (hn : n ≠ 0)
    (x : Σ p : ↥n.natAbs.divisorsAntidiagonal, Fin p.val.2) :
    ((repsEquiv hn).symm x : FixedDetMatrix (Fin 2) ℤ n).val 0 1 = (x.2 : ℕ) := (rfl)

/-- The lower-right entry of the representative of a factor pair `(a, d)` and a residue `b` is
`sign(n) d`. -/
theorem coe_repsEquiv_symm_apply_one_one (hn : n ≠ 0)
    (x : Σ p : ↥n.natAbs.divisorsAntidiagonal, Fin p.val.2) :
    ((repsEquiv hn).symm x : FixedDetMatrix (Fin 2) ℤ n).val 1 1 = n.sign * x.1.val.2 := (rfl)

/-- **A product over the representatives**, as a product over the factor pairs `(a, d)` of `|n|`
and the residues `0 ≤ b < d`, through `FixedDetMatrices.repsEquiv`. -/
@[to_additive /-- **A sum over the representatives**, as a sum over the factor pairs `(a, d)` of
`|n|` and the residues `0 ≤ b < d`, through `FixedDetMatrices.repsEquiv`. -/]
theorem prod_toFinset_reps {M : Type*} [CommMonoid M] (hn : n ≠ 0)
    (f : FixedDetMatrix (Fin 2) ℤ n → M) :
    ∏ A ∈ (reps n).toFinset, f A =
      ∏ x : Σ p : ↥n.natAbs.divisorsAntidiagonal, Fin p.val.2, f ((repsEquiv hn).symm x) := by
  rw [Finset.prod_subtype (reps n).toFinset (fun _ ↦ Set.mem_toFinset) f]
  exact ((repsEquiv hn).symm.prod_comp (fun A : reps n ↦ f A)).symm

/-- **The number of upper-triangular representatives**: the set `reps n` has `σ₁(|n|)`
elements, one for each divisor `d` of `|n|` and each `0 ≤ b < d`. -/
@[simp]
theorem ncard_reps (n : ℤ) : (reps n).ncard = ArithmeticFunction.sigma 1 n.natAbs := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← Nat.card_coe_set_eq, Nat.card_congr (repsEquiv hn), Nat.card_sigma,
    ArithmeticFunction.sigma_one_apply,
    ← Nat.sum_divisorsAntidiagonal' fun _ d ↦ d]
  simp only [Nat.card_fin]
  rw [Finset.sum_coe_sort]

/-- **The divisor sum over the upper-triangular representatives**: for even `w`, the
sum of `dʷ` over the representatives `(a b; 0 d)` in `reps n` is `σ_{w+1}(|n|)`, since each factor
pair `(a, d)` of `|n|` carries `|d|` representatives. -/
theorem sum_reps_pow {R : Type*} [CommRing R] {w : ℕ} (hw : Even w) :
    ∑ A : reps n, ((A.val.val 1 1 : ℤ) : R) ^ w =
      (ArithmeticFunction.sigma (w + 1) n.natAbs : R) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsign : (n.sign : R) ^ w = 1 := by
    rw [← Int.cast_pow, ← hw.pow_abs, Int.abs_sign_of_ne_zero hn, one_pow, Int.cast_one]
  rw [← (repsEquiv hn).symm.sum_comp, Fintype.sum_sigma]
  simp only [coe_repsEquiv_symm_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_mul,
    Int.cast_natCast, mul_pow, hsign, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_coe_sort n.natAbs.divisorsAntidiagonal
      (fun p ↦ ((p.2 : ℕ) : R) * ((p.2 : ℕ) : R) ^ w),
    Nat.sum_divisorsAntidiagonal' (fun _ d ↦ ((d : ℕ) : R) * (d : R) ^ w),
    ArithmeticFunction.sigma_apply]
  push_cast
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- **Finiteness of bounded matrices**: there are only finitely many integral matrices of
determinant `n` whose entries are at most `B` in absolute value. -/
theorem finite_setOf_abs_le {m : Type*} [Fintype m] [DecidableEq m] (n B : ℤ) :
    {A : FixedDetMatrix m ℤ n | ∀ i j, |A.val i j| ≤ B}.Finite :=
  ((Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦ Set.finite_Icc (-B) B).preimage
    (f := fun A : FixedDetMatrix m ℤ n ↦ (A.val : m → m → ℤ))
    Subtype.val_injective.injOn).subset fun _ hA i j ↦ abs_le.mp (hA i j)

/-! ### Integral matrices of nonzero determinant as rational invertible matrices -/

section ToGL

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For `n ≠ 0`, an integral matrix of determinant `n` as an invertible rational matrix, the form
in which it acts on the upper half-plane and on the cusps `ℙ¹(ℚ)`. -/
noncomputable def toGL (hn : n ≠ 0) (A : FixedDetMatrix m ℤ n) : GL m ℚ :=
  .mkOfDetNeZero (A.val.map (Int.cast : ℤ → ℚ))
      (by rw [← Int.cast_det, A.property]; exact_mod_cast hn)

/-- The underlying matrix of `toGL hn A` is the entrywise cast of `A`. -/
@[simp]
theorem coe_toGL (hn : n ≠ 0) (A : FixedDetMatrix m ℤ n) :
    (toGL hn A : Matrix m m ℚ) = A.val.map (Int.cast : ℤ → ℚ) := (rfl)

/-- The determinant of `toGL hn A` is `n`. -/
theorem det_toGL (hn : n ≠ 0) (A : FixedDetMatrix m ℤ n) :
    (toGL hn A : Matrix m m ℚ).det = n := by
  rw [coe_toGL, ← Int.cast_det, A.property]

/-- `toGL hn` is injective: the cast `ℤ → ℚ` is. -/
theorem toGL_injective (hn : n ≠ 0) : Function.Injective (toGL (m := m) hn) := fun A B h ↦
  Subtype.ext <| Matrix.map_injective Int.cast_injective <| by
    simpa only [coe_toGL] using congrArg Units.val h

/-- Left multiplication by `g ∈ SL(m, ℤ)` becomes multiplication by its image in `GL(m, ℚ)`. -/
theorem toGL_smul (hn : n ≠ 0) (g : SpecialLinearGroup m ℤ) (A : FixedDetMatrix m ℤ n) :
    toGL hn (g • A) = SpecialLinearGroup.mapGL ℚ g * toGL hn A := by
  ext : 1
  simpa [smul_coe] using
    Matrix.map_mul (f := Int.castRingHom ℚ) (L := (g : Matrix m m ℤ)) (M := A.val)

/-! ### Integral matrices of nonzero determinant as real invertible matrices -/

/-- For `n ≠ 0`, an integral matrix of determinant `n` as an invertible real matrix. For `2 × 2`
matrices and `0 < n` this is the form in which it acts on the upper half-plane, by the Möbius
transformation `τ ↦ (a τ + b) / (c τ + d)`. -/
noncomputable def toGLReal (hn : n ≠ 0) (A : FixedDetMatrix m ℤ n) : GL m ℝ :=
  GeneralLinearGroup.map (algebraMap ℚ ℝ) (toGL hn A)

/-- `toGLReal hn A` is the image of `toGL hn A` under `ℚ → ℝ`. -/
theorem toGLReal_eq_map_toGL (hn : n ≠ 0) (A : FixedDetMatrix m ℤ n) :
    toGLReal hn A = GeneralLinearGroup.map (algebraMap ℚ ℝ) (toGL hn A) := (rfl)

/-- The underlying matrix of `toGLReal hn A` is the entrywise cast of `A`. -/
@[simp]
theorem coe_toGLReal (hn : n ≠ 0) (A : FixedDetMatrix m ℤ n) :
    (toGLReal hn A : Matrix m m ℝ) = A.val.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [toGLReal_eq_map_toGL]

/-- The entries of `toGLReal hn A` are the casts of the entries of `A`. -/
theorem toGLReal_apply (hn : n ≠ 0) (A : FixedDetMatrix m ℤ n) (i j : m) :
    (toGLReal hn A : Matrix m m ℝ) i j = A.val i j := by
  rw [coe_toGLReal, map_apply]

/-- The determinant of `toGLReal hn A` is `n`. -/
theorem det_toGLReal (hn : n ≠ 0) (A : FixedDetMatrix m ℤ n) :
    ((toGLReal hn A).det : ℝ) = n := by
  rw [GeneralLinearGroup.val_det_apply, coe_toGLReal, ← Int.cast_det, A.property]

/-- For `0 < n`, the determinant of `toGLReal hn.ne' A` is positive. -/
theorem det_toGLReal_pos (hn : 0 < n) (A : FixedDetMatrix m ℤ n) :
    0 < ((toGLReal hn.ne' A).det : ℝ) := by
  rw [det_toGLReal]
  exact_mod_cast hn

/-- Left multiplication by `g ∈ SL(m, ℤ)` becomes multiplication by its image in `GL(m, ℝ)`. -/
theorem toGLReal_smul (hn : n ≠ 0) (g : SpecialLinearGroup m ℤ) (A : FixedDetMatrix m ℤ n) :
    toGLReal hn (g • A) = SpecialLinearGroup.mapGL ℝ g * toGLReal hn A := by
  rw [toGLReal_eq_map_toGL, toGL_smul, map_mul, SpecialLinearGroup.map_mapGL,
    toGLReal_eq_map_toGL]

/-- Left multiplication by `SL(m, ℤ)` preserves and reflects primitivity: the greatest common
divisor of the entries is unchanged. -/
@[simp]
theorem isPrimitive_smul_iff (g : SpecialLinearGroup m ℤ) (A : FixedDetMatrix m ℤ n) :
    TauCeti.IsPrimitive (g • A).val ↔ TauCeti.IsPrimitive A.val := by
  rw [smul_coe, ← SpecialLinearGroup.coe_GL_coe_matrix, Units.isPrimitive_units_mul_iff]

end ToGL

/-! ### Primitive representatives -/

/-- Every two by two integral matrix of squarefree determinant is primitive: a common
scalar factor of the entries would contribute its square to the determinant. -/
theorem isPrimitive_of_squarefree (hn : Squarefree n) (A : FixedDetMatrix (Fin 2) ℤ n) :
    TauCeti.IsPrimitive A.val := by
  have hA : A.val ≠ 0 := fun h ↦ hn.ne_zero (by simpa [h] using A.property.symm)
  obtain ⟨d, B, hd, hB, heq⟩ := TauCeti.exists_eq_zsmul_isPrimitive hA
  have hunit : IsUnit d := hn d ⟨B.det, by
    simpa only [heq, Matrix.det_smul, Fintype.card_fin, sq] using A.property.symm⟩
  have hd1 := (Int.isUnit_iff.mp hunit).resolve_right (by omega)
  simpa [heq, hd1] using hB

open scoped Classical in
/-- The primitive matrices among the upper-triangular representatives `reps n`: the matrices
`(a b; 0 d)` with `ad = n`, `0 < a`, `0 ≤ b < |d|` and `gcd(a, b, d) = 1`. For `n ≠ 0` they
represent the orbits of `SL(2, ℤ)` on the primitive integral matrices of determinant `n`. -/
noncomputable def primitiveReps (n : ℤ) : Finset (FixedDetMatrix (Fin 2) ℤ n) :=
  {A ∈ (reps n).toFinset | TauCeti.IsPrimitive A.val}

/-- A matrix lies in `primitiveReps n` exactly when it is a primitive matrix of `reps n`. -/
@[simp]
theorem mem_primitiveReps {A : FixedDetMatrix (Fin 2) ℤ n} :
    A ∈ primitiveReps n ↔ A ∈ reps n ∧ TauCeti.IsPrimitive A.val := by
  simp [primitiveReps]

/-- A diagonal matrix `(a 0; 0 d)` with coprime `a > 0` and `d ≠ 0` is a primitive
upper-triangular representative of determinant `a d`. -/
theorem diagonal_mem_primitiveReps {a d : ℤ} (ha : 0 < a) (hd : d ≠ 0) (hcop : IsCoprime a d)
    (had : a * d = n) : FixedDetMatrix.diagonal a d had ∈ primitiveReps n := by
  obtain ⟨u, v, huv⟩ := hcop
  refine mem_primitiveReps.2 ⟨⟨by simp, by simpa using ha, by simp, by simpa using hd⟩, ?_⟩
  exact TauCeti.isPrimitive_def.2 ⟨u • (Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap +
    v • (Matrix.entryAddMonoidHom ℤ 1 1).toIntLinearMap, by simpa using huv⟩

/-- **At a squarefree determinant every representative is primitive**, so `primitiveReps n` is all
of `reps n`. -/
theorem primitiveReps_eq_toFinset_reps_of_squarefree (hn : Squarefree n) :
    primitiveReps n = (reps n).toFinset :=
  Finset.ext fun A ↦ by simpa [mem_primitiveReps] using fun _ ↦ isPrimitive_of_squarefree hn A

/-- An upper-triangular representative is primitive exactly when its upper-right entry is
coprime to the gcd of its two diagonal entries. -/
theorem isPrimitive_iff_coprime_entries (A : reps n) :
    TauCeti.IsPrimitive A.val.val ↔
      ((A.val.val 0 0).natAbs.gcd (A.val.val 1 1).natAbs).Coprime (A.val.val 0 1).natAbs := by
  let g := ((A.val.val 0 0).natAbs.gcd (A.val.val 1 1).natAbs).gcd (A.val.val 0 1).natAbs
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    have hdiv (i j : Fin 2) : (g : ℤ) ∣ A.val.val i j := by
      rw [Int.natCast_dvd]
      fin_cases i <;> fin_cases j
      exacts [(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _), Nat.gcd_dvd_right _ _,
        by simp [A.property.1], (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)]
    exact h.eq_one_of_natCast_dvd_entries hdiv
  · intro hg
    have hne : A.val.val ≠ 0 := fun h ↦ (ne_of_gt A.property.2.1) (congrFun (congrFun h 0) 0)
    obtain ⟨k, B, hk, hB, he⟩ := TauCeti.exists_eq_zsmul_isPrimitive hne
    have hd (i j : Fin 2) : k.natAbs ∣ (A.val.val i j).natAbs := by
      rw [he, Matrix.smul_apply, zsmul_eq_mul, Int.natAbs_mul]
      exact dvd_mul_right _ _
    have hone : k.natAbs ∣ 1 :=
      hg ▸ (Nat.dvd_gcd (Nat.dvd_gcd (hd 0 0) (hd 1 1)) (hd 0 1) : k.natAbs ∣ g)
    have hk1 : k = 1 := by
      have := Nat.dvd_one.mp hone
      omega
    simpa [he, hk1] using hB

/-- For `n ≠ 0`, every primitive matrix of determinant `n` can be moved into
`primitiveReps n` by left multiplication by `SL(2, ℤ)`. -/
theorem exists_smul_mem_primitiveReps (hn : n ≠ 0) {A : FixedDetMatrix (Fin 2) ℤ n}
    (hA : TauCeti.IsPrimitive A.val) : ∃ g : SL(2, ℤ), g • A ∈ primitiveReps n := by
  obtain ⟨g, hg⟩ := exists_smul_mem_reps hn A
  exact ⟨g, mem_primitiveReps.2 ⟨hg, (isPrimitive_smul_iff g A).2 hA⟩⟩

/-! ### The scalar representative of determinant `p²` -/

section ScalarRep

/-- The scalar matrix `p`, of determinant `p²`. -/
def scalarRep (p : ℕ) : FixedDetMatrix (Fin 2) ℤ ((p ^ 2 : ℕ) : ℤ) :=
  FixedDetMatrix.diagonal p p (by push_cast; ring)

/-- The underlying matrix of `scalarRep p` is `diag(p, p)`. -/
@[simp]
theorem val_scalarRep (p : ℕ) : (scalarRep p).val = !![(p : ℤ), 0; 0, (p : ℤ)] :=
  FixedDetMatrix.val_diagonal _ _ _

variable {p : ℕ}

/-- For `p > 0` the scalar matrix `p` is an upper-triangular representative. -/
theorem scalarRep_mem_reps (hp : 0 < p) : scalarRep p ∈ reps ((p ^ 2 : ℕ) : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hp]

/-- For `p ≠ 1` the scalar matrix `p` is not primitive: `p` divides each of its entries. -/
theorem not_isPrimitive_scalarRep (hp : p ≠ 1) : ¬TauCeti.IsPrimitive (scalarRep p).val :=
  fun h ↦ hp <| h.eq_one_of_natCast_dvd_entries fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp

/-- **For prime `p`, the scalar matrix `p` is the only imprimitive representative of determinant
`p²`.** For `(a b; 0 d) ∈ reps (p²)` the diagonal is `(1, p²)`, `(p, p)` or `(p², 1)`; only
`(p, p)` leaves room for a common factor, and then `p ∣ b` with `0 ≤ b < p` forces `b = 0`. -/
theorem eq_scalarRep_of_not_isPrimitive (hp : p.Prime)
    {A : FixedDetMatrix (Fin 2) ℤ ((p ^ 2 : ℕ) : ℤ)} (hA : A ∈ reps ((p ^ 2 : ℕ) : ℤ))
    (hprim : ¬TauCeti.IsPrimitive A.val) : A = scalarRep p := by
  rw [isPrimitive_iff_coprime_entries ⟨A, hA⟩] at hprim
  obtain ⟨h10, h00, h01, h11⟩ := hA
  have had : A.val 0 0 * A.val 1 1 = p ^ 2 := by
    exact_mod_cast apply_zero_zero_mul_apply_one_one h10
  have hd : 0 < A.val 1 1 :=
    pos_of_mul_pos_right (by rw [had]; exact pow_pos (by exact_mod_cast hp.pos) 2) h00.le
  rw [abs_of_nonneg h01, abs_of_pos hd] at h11
  lift A.val 0 0 to ℕ using h00.le with a ha
  lift A.val 1 1 to ℕ using hd.le with d hd'
  lift A.val 0 1 to ℕ using h01 with b hb
  simp only [Int.natAbs_natCast] at hprim
  have had' : a * d = p ^ 2 := by exact_mod_cast had
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ had')
  interval_cases i
  · simp at hprim
  · have hdp : d = p := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← sq, ← had', pow_one])
    subst d
    rw [pow_one, Nat.gcd_self, Nat.Prime.coprime_iff_not_dvd hp, not_not] at hprim
    have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt hprim (by exact_mod_cast h11)
    subst b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← ha, ← hd', ← hb, h10]
  · have hd1 : d = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (had'.trans (mul_one _).symm)
    subst d
    simp at hprim

/-- **The representatives of determinant `p²`, for prime `p`,** are the primitive ones and the
scalar matrix `p`. -/
theorem toFinset_reps_eq_insert_scalarRep_primitiveReps
    [DecidableEq (FixedDetMatrix (Fin 2) ℤ ((p ^ 2 : ℕ) : ℤ))] (hp : p.Prime) :
    (reps ((p ^ 2 : ℕ) : ℤ)).toFinset =
      insert (scalarRep p) (primitiveReps ((p ^ 2 : ℕ) : ℤ)) := by
  ext A
  rw [Set.mem_toFinset, Finset.mem_insert, mem_primitiveReps]
  refine ⟨fun hA ↦ ?_, ?_⟩
  · by_cases h : TauCeti.IsPrimitive A.val
    · exact Or.inr ⟨hA, h⟩
    · exact Or.inl (eq_scalarRep_of_not_isPrimitive hp hA h)
  · rintro (rfl | ⟨hA, -⟩)
    exacts [scalarRep_mem_reps hp.pos, hA]

end ScalarRep

section ScaleRep

variable {m : ℕ}

open scoped Classical in
/-- A unit `u : (ZMod m)ˣ` acts on `reps m` (and `primitiveReps m`) by multiplying the upper-right
residue `b` of `(a b; 0 d)` by `u.val` modulo `d`, and fixes matrices outside `reps m`. -/
noncomputable def scaleRep (u : (ZMod m)ˣ) (A : FixedDetMatrix (Fin 2) ℤ m) :
    FixedDetMatrix (Fin 2) ℤ m :=
  if hA : A ∈ reps (m : ℤ) then
    (⟨!![A.val 0 0, ((u : ZMod m).val : ℤ) * A.val 0 1 % A.val 1 1; 0, A.val 1 1],
      by simpa [det_fin_two_of] using apply_zero_zero_mul_apply_one_one hA.1⟩ :
      FixedDetMatrix (Fin 2) ℤ m)
  else A

/-- For `A ∈ reps m`, `scaleRep u A` is `(a, (u.val * b) % d; 0, d)`. -/
theorem val_scaleRep_of_mem_reps (u : (ZMod m)ˣ) {A : FixedDetMatrix (Fin 2) ℤ m}
    (hA : A ∈ reps (m : ℤ)) :
    (scaleRep u A).val =
      !![A.val 0 0, ((u : ZMod m).val : ℤ) * A.val 0 1 % A.val 1 1; 0, A.val 1 1] := by
  classical
  exact congrArg Subtype.val (dite_eq_left hA : scaleRep u A = _)

/-- Outside `reps m`, `scaleRep u` acts as the identity. -/
theorem scaleRep_of_notMem_reps (u : (ZMod m)ˣ) {A : FixedDetMatrix (Fin 2) ℤ m}
    (hA : A ∉ reps (m : ℤ)) : scaleRep u A = A := by
  classical
  exact dite_eq_right hA

/-- `scaleRep u` preserves the `(0, 0)`-entry. -/
@[simp]
theorem scaleRep_apply_zero_zero (u : (ZMod m)ˣ) (A : FixedDetMatrix (Fin 2) ℤ m) :
    (scaleRep u A).val 0 0 = A.val 0 0 := by
  by_cases hA : A ∈ reps (m : ℤ)
  · simp [val_scaleRep_of_mem_reps u hA]
  · rw [scaleRep_of_notMem_reps u hA]

/-- `scaleRep u` preserves the `(1, 0)`-entry. -/
@[simp]
theorem scaleRep_apply_one_zero (u : (ZMod m)ˣ) (A : FixedDetMatrix (Fin 2) ℤ m) :
    (scaleRep u A).val 1 0 = A.val 1 0 := by
  by_cases hA : A ∈ reps (m : ℤ)
  · simp [val_scaleRep_of_mem_reps u hA, hA.1]
  · rw [scaleRep_of_notMem_reps u hA]

/-- `scaleRep u` preserves the `(1, 1)`-entry. -/
@[simp]
theorem scaleRep_apply_one_one (u : (ZMod m)ˣ) (A : FixedDetMatrix (Fin 2) ℤ m) :
    (scaleRep u A).val 1 1 = A.val 1 1 := by
  by_cases hA : A ∈ reps (m : ℤ)
  · simp [val_scaleRep_of_mem_reps u hA]
  · rw [scaleRep_of_notMem_reps u hA]

/-- For `A ∈ reps m`, `scaleRep u A` multiplies the upper-right entry `b` by `u.val` modulo `d`. -/
theorem scaleRep_apply_zero_one_of_mem_reps (u : (ZMod m)ˣ) {A : FixedDetMatrix (Fin 2) ℤ m}
    (hA : A ∈ reps (m : ℤ)) :
    (scaleRep u A).val 0 1 = ((u : ZMod m).val : ℤ) * A.val 0 1 % A.val 1 1 := by
  simp [val_scaleRep_of_mem_reps u hA]

/-- Natural-number form of `scaleRep_apply_zero_one_of_mem_reps`. -/
theorem natAbs_scaleRep_apply_zero_one_of_mem_reps (u : (ZMod m)ˣ)
    {A : FixedDetMatrix (Fin 2) ℤ m} (hA : A ∈ reps (m : ℤ)) :
    ((scaleRep u A).val 0 1).natAbs =
      (u : ZMod m).val * (A.val 0 1).natAbs % (A.val 1 1).natAbs := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hA
  have hd : 0 < A.val 1 1 :=
    pos_val_one_one_of_mem_reps (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm0)) hA
  have hcast : ((u : ZMod m).val : ℤ) * A.val 0 1 % A.val 1 1 =
      (((u : ZMod m).val * (A.val 0 1).natAbs % (A.val 1 1).natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_mul, Int.natAbs_of_nonneg hA.2.2.1, Int.natAbs_of_nonneg hd.le]
  rw [scaleRep_apply_zero_one_of_mem_reps u hA, hcast, Int.natAbs_natCast]

/-- `scaleRep u` preserves and reflects membership in `reps m`. -/
@[simp]
theorem scaleRep_mem_reps_iff (u : (ZMod m)ˣ) (A : FixedDetMatrix (Fin 2) ℤ m) :
    scaleRep u A ∈ reps (m : ℤ) ↔ A ∈ reps (m : ℤ) := by
  by_cases hA : A ∈ reps (m : ℤ)
  · refine iff_of_true ⟨?_, ?_, ?_, ?_⟩ hA
    · simp [hA.1]
    · simpa using hA.2.1
    · rw [scaleRep_apply_zero_one_of_mem_reps u hA]
      exact Int.emod_nonneg _ (apply_one_one_ne_zero_of_mem_reps hA)
    · rw [scaleRep_apply_zero_one_of_mem_reps u hA, scaleRep_apply_one_one,
        abs_of_nonneg (Int.emod_nonneg _ (apply_one_one_ne_zero_of_mem_reps hA))]
      exact Int.emod_lt_abs _ (apply_one_one_ne_zero_of_mem_reps hA)
  · rw [scaleRep_of_notMem_reps u hA]

/-- `scaleRep u` preserves and reflects primitivity. -/
@[simp]
theorem isPrimitive_scaleRep_iff (u : (ZMod m)ˣ) (A : FixedDetMatrix (Fin 2) ℤ m) :
    TauCeti.IsPrimitive (scaleRep u A).val ↔ TauCeti.IsPrimitive A.val := by
  by_cases hA : A ∈ reps (m : ℤ)
  · let g := (A.val 0 0).natAbs.gcd (A.val 1 1).natAbs
    have hgd : g ∣ (A.val 1 1).natAbs := Nat.gcd_dvd_right _ _
    have hgm : g ∣ m := by
      rw [← Int.natAbs_natCast m, ← natAbs_apply_zero_zero_mul_natAbs_apply_one_one hA.1]
      exact hgd.trans (dvd_mul_left _ _)
    have hu : g.Coprime (u : ZMod m).val :=
      ((ZMod.val_coe_unit_coprime u).coprime_dvd_right hgm).symm
    have hmod (k : ℕ) : g.Coprime (k % (A.val 1 1).natAbs) ↔ g.Coprime k := by
      simp only [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec g, Nat.mod_mod_of_dvd _ hgd]
    rw [isPrimitive_iff_coprime_entries ⟨_, (scaleRep_mem_reps_iff u A).2 hA⟩,
      isPrimitive_iff_coprime_entries ⟨A, hA⟩]
    simpa only [scaleRep_apply_zero_zero, scaleRep_apply_one_one,
      natAbs_scaleRep_apply_zero_one_of_mem_reps u hA] using
      ((hmod ((u : ZMod m).val * (A.val 0 1).natAbs)).trans
        (Nat.coprime_mul_iff_right.trans (and_iff_right hu)))
  · rw [scaleRep_of_notMem_reps u hA]

/-- `1 : (ZMod m)ˣ` acts trivially under `scaleRep`. -/
@[simp]
theorem scaleRep_one (A : FixedDetMatrix (Fin 2) ℤ m) : scaleRep 1 A = A := by
  by_cases hA : A ∈ reps (m : ℤ)
  · have hdvd := apply_one_one_dvd_of_apply_one_zero_eq_zero hA.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
      scaleRep_apply_zero_zero, scaleRep_apply_one_zero, scaleRep_apply_one_one]
    rw [scaleRep_apply_zero_one_of_mem_reps 1 hA, Units.val_one, ZMod.val_one_eq_one_mod,
      Int.natCast_emod, Nat.cast_one]
    calc (1 % (m : ℤ)) * A.val 0 1 % A.val 1 1
        = 1 * A.val 0 1 % A.val 1 1 :=
          (Int.ModEq.of_dvd hdvd (Int.mod_modEq 1 m)).mul_right _
      _ = A.val 0 1 := by
          rw [one_mul, ← Int.emod_abs]
          exact Int.emod_eq_of_lt hA.2.2.1 ((le_abs_self _).trans_lt hA.2.2.2)
  · exact scaleRep_of_notMem_reps 1 hA

/-- `scaleRep` is compatible with multiplication in `(ZMod m)ˣ`. -/
theorem scaleRep_mul (u v : (ZMod m)ˣ) (A : FixedDetMatrix (Fin 2) ℤ m) :
    scaleRep (u * v) A = scaleRep u (scaleRep v A) := by
  by_cases hA : A ∈ reps (m : ℤ)
  · have hAv : scaleRep v A ∈ reps (m : ℤ) := (scaleRep_mem_reps_iff v A).2 hA
    have hdvd := apply_one_one_dvd_of_apply_one_zero_eq_zero hA.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
      scaleRep_apply_zero_zero, scaleRep_apply_one_zero, scaleRep_apply_one_one]
    rw [scaleRep_apply_zero_one_of_mem_reps (u * v) hA,
      scaleRep_apply_zero_one_of_mem_reps u hAv, scaleRep_apply_one_one,
      scaleRep_apply_zero_one_of_mem_reps v hA, Units.val_mul, ZMod.val_mul,
      Int.natCast_emod, Nat.cast_mul]
    calc (((u : ZMod m).val : ℤ) * (v : ZMod m).val % m) * A.val 0 1 % A.val 1 1
        = (((u : ZMod m).val : ℤ) * (v : ZMod m).val) * A.val 0 1 % A.val 1 1 :=
          (Int.ModEq.of_dvd hdvd (Int.mod_modEq _ m)).mul_right _
      _ = ((u : ZMod m).val : ℤ) * ((v : ZMod m).val * A.val 0 1) % A.val 1 1 := by
          rw [mul_assoc]
      _ = ((u : ZMod m).val : ℤ) *
            (((v : ZMod m).val : ℤ) * A.val 0 1 % A.val 1 1) % A.val 1 1 :=
          (Int.mod_modEq _ _).symm.mul_left _
  · rw [scaleRep_of_notMem_reps (u * v) hA, scaleRep_of_notMem_reps v hA,
      scaleRep_of_notMem_reps u hA]

/-- `scaleRep u⁻¹` is a left inverse to `scaleRep u`. -/
@[simp]
theorem scaleRep_inv_scaleRep (u : (ZMod m)ˣ) (A : FixedDetMatrix (Fin 2) ℤ m) :
    scaleRep u⁻¹ (scaleRep u A) = A := by
  rw [← scaleRep_mul, inv_mul_cancel, scaleRep_one]

/-- `scaleRep u` is injective. -/
theorem scaleRep_injective (u : (ZMod m)ˣ) : Function.Injective (scaleRep u) :=
  Function.LeftInverse.injective (scaleRep_inv_scaleRep u)

/-- `scaleRep u` permutes `primitiveReps m`. -/
@[simp]
theorem image_scaleRep_primitiveReps [DecidableEq (FixedDetMatrix (Fin 2) ℤ m)]
    (u : (ZMod m)ˣ) :
    (primitiveReps (m : ℤ)).image (scaleRep u) = primitiveReps (m : ℤ) := by
  refine Finset.eq_of_subset_of_card_le (fun B hB ↦ ?_)
    (Finset.card_image_of_injOn (scaleRep_injective u).injOn).ge
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
  simpa only [mem_primitiveReps, scaleRep_mem_reps_iff, isPrimitive_scaleRep_iff] using hA

end ScaleRep

end FixedDetMatrices
