/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Recovery of factorial digits from Taylor jets at precision five

At precision five the Taylor matrix `M_5` has ten rows and ten columns. The rows are ordered by the
weight `m (k + 1)`, then by decreasing order `m`. The columns are the digit basis vectors
`q ^ i P_n`, `i ≤ n < 4`, ordered by `n`, then by `i`. Kontsevich's element `F = ∑ P_n`, whose
digits are all one, has the digit vector `[1, 1, 0, 1, 0, 0, 1, 0, 0, 0]`, and `M_5` sends it to the
jet vector `[1, 3, 1, 5, -1, 2, 8, -3, 11, 5]`. Conversely, when `4! = 24` is not a zero divisor of
the coefficient ring, any element with this jet vector has its first four digits equal to one.

Changing the first jet, the value at `1`, from one to two gives a vector which over `ℚ` comes from
the digit vector `[2, 3/4, 1/4, 65/72, -1/72, 17/72, 275/288, -7/144, 1/32, 17/72]`. These digits
are not integral, and the altered vector does not come from the completion over `ℤ`, or over any
ring in which `2` is not a unit.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.3, Example 5.6, (334)–(337), p. 66.
-/

public section

open Polynomial Matrix TauCeti CycloCompletion PolyFamilyLimit TaylorProduct

open scoped Nat

namespace TauCeti.Examples

/-! ### The Taylor matrix at precision five -/

/-- The rows `(m, k, j)` of `M_5`. The weight `m (k + 1)` increases, and the order `m` decreases
within a weight. -/
def rowFive (i : Fin 10) : jetIndex 5 :=
  ⟨![(1, 0, 0), (2, 0, 0), (1, 1, 0), (3, 0, 0), (3, 0, 1), (1, 2, 0), (4, 0, 0), (4, 0, 1),
    (2, 1, 0), (1, 3, 0)] i, mem_jetIndex.2 (by revert i; decide)⟩

/-- The rows `(m, k, j)` of `M_5`, as a list. -/
theorem coe_rowFive (i : Fin 10) : (rowFive i : ℕ+ × ℕ × ℕ) =
    ![(1, 0, 0), (2, 0, 0), (1, 1, 0), (3, 0, 0), (3, 0, 1), (1, 2, 0), (4, 0, 0), (4, 0, 1),
      (2, 1, 0), (1, 3, 0)] i := (rfl)

/-- `rowFive` lists every row of `M_5` once. -/
theorem rowFive_bijective : Function.Bijective rowFive := by
  have h : Function.Injective (Subtype.val ∘ rowFive) := by decide
  exact h.of_comp.bijective_of_nat_card_le
    (by rw [Nat.card_coe_set_eq, ncard_jetIndex, Nat.card_fin])

/-- The columns of `M_5`: the digit basis vectors `q ^ i P_n`, listed as `(n, i)`. -/
def colFive : Fin 10 → Σ n : Fin (5 - 1), Fin (n + 1) :=
  ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩]

/-- The columns `(n, i)` of `M_5`, as a list. -/
theorem colFive_apply (c : Fin 10) : colFive c =
    ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩] c := (rfl)

/-- `colFive` lists every column of `M_5` once. -/
theorem colFive_bijective : Function.Bijective colFive := by
  decide

/-- The Taylor matrix `M_5`, with the rows `rowFive` and the columns `colFive`
(`taylorMatrix_int_five`). -/
def matrixFive : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1,  0,  0,  0,  0,  0, 0,  0,  0,  0;
     1,  2, -2,  0,  0,  0, 0,  0,  0,  0;
     0,  1,  1,  0,  0,  0, 0,  0,  0,  0;
     1,  1,  1,  3,  0, -3, 0,  0,  0,  0;
     0, -1,  2,  0,  3, -3, 0,  0,  0,  0;
     0,  0, -1,  2,  2,  2, 0,  0,  0,  0;
     1,  1,  1,  2,  2, -2, 4,  0, -4,  0;
     0, -1,  1, -2,  2,  2, 0,  4,  0, -4;
     0, -1,  3,  4, -4,  4, 8, -8,  8, -8;
     0,  0,  0, -1, -3, -5, 6,  6,  6,  6]

/-- The entries of `M_5`. -/
theorem matrixFive_eq : matrixFive =
    !![1,  0,  0,  0,  0,  0, 0,  0,  0,  0;
       1,  2, -2,  0,  0,  0, 0,  0,  0,  0;
       0,  1,  1,  0,  0,  0, 0,  0,  0,  0;
       1,  1,  1,  3,  0, -3, 0,  0,  0,  0;
       0, -1,  2,  0,  3, -3, 0,  0,  0,  0;
       0,  0, -1,  2,  2,  2, 0,  0,  0,  0;
       1,  1,  1,  2,  2, -2, 4,  0, -4,  0;
       0, -1,  1, -2,  2,  2, 0,  4,  0, -4;
       0, -1,  3,  4, -4,  4, 8, -8,  8, -8;
       0,  0,  0, -1, -3, -5, 6,  6,  6,  6] := (rfl)

/-- The remainders of `1, q, …, q ^ (m - 1)` modulo `Φ_m`, for `1 ≤ m ≤ 4`, as lists of
coefficients. -/
private def residueTable : ℕ → List (List ℤ)
  | 1 => [[1]]
  | 2 => [[1], [-1]]
  | 3 => [[1, 0], [0, 1], [-1, -1]]
  | 4 => [[1, 0], [0, 1], [-1, 0], [0, -1]]
  | _ => []

/-- The coefficient of `q ^ j` in the remainder of `q ^ d` modulo `Φ_m`, for `m ≤ 4`: the
remainder depends only on `d` modulo `m`. -/
private def residueCoeff (m d j : ℕ) : ℤ :=
  ((residueTable m).getD (d % m) []).getD j 0

/-- A congruence `X ^ (d % m) = r + Φ_m c` with `r` of smaller degree than `Φ_m` computes the
remainder of `X ^ d` modulo `Φ_m`. -/
private theorem X_pow_modByMonic_eq {m d : ℕ} (c : ℤ[X]) {r : ℤ[X]} (hr : r.natDegree < φ m)
    (h : r + cyclotomic m ℤ * c = X ^ (d % m)) : X ^ d %ₘ cyclotomic m ℤ = r := by
  rw [X_pow_modByMonic_cyclotomic]
  refine (div_modByMonic_unique c r (cyclotomic.monic m ℤ) ⟨h, ?_⟩).2
  rw [degree_cyclotomic]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hr)

private theorem X_pow_modByMonic_eq_residueCoeff {m : ℕ} (hm4 : m ≤ 4) (d : ℕ) :
    X ^ d %ₘ cyclotomic m ℤ = C (residueCoeff m d 1) * X + C (residueCoeff m d 0) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [residueCoeff, residueTable]
  have hd := Nat.mod_lt d hm
  have hle (a b : ℤ) : (C a * X + C b).natDegree < 2 := Nat.lt_succ_of_le natDegree_linear_le
  interval_cases m
  · refine X_pow_modByMonic_eq 0 ?_ ?_ <;> simp [residueCoeff, residueTable, Nat.mod_one]
  · interval_cases h : d % 2
    · refine X_pow_modByMonic_eq 0 ?_ ?_ <;> simp [residueCoeff, residueTable, h]
    · refine X_pow_modByMonic_eq 1 ?_ ?_ <;> simp [residueCoeff, residueTable, h]
  · interval_cases h : d % 3
    · exact X_pow_modByMonic_eq 0 (hle _ _) (by simp [residueCoeff, residueTable, h])
    · exact X_pow_modByMonic_eq 0 (hle _ _) (by simp [residueCoeff, residueTable, h])
    · exact X_pow_modByMonic_eq 1 (hle _ _)
        (by simp [residueCoeff, residueTable, h, cyclotomic_three]; ring)
  · interval_cases h : d % 4
    · exact X_pow_modByMonic_eq 0 (hle _ _) (by simp [residueCoeff, residueTable, h])
    · exact X_pow_modByMonic_eq 0 (hle _ _) (by simp [residueCoeff, residueTable, h])
    · exact X_pow_modByMonic_eq 1 (hle _ _)
        (by simp [residueCoeff, residueTable, h, cyclotomic_four])
    · exact X_pow_modByMonic_eq X (hle _ _)
        (by simp [residueCoeff, residueTable, h, cyclotomic_four]; ring)

/-- The coefficients of `P_0, …, P_3`. -/
private def factorialCoeffs : Fin 4 → List ℤ :=
  ![[1], [1, -1], [1, -1, -1, 1], [1, -1, -1, 0, 1, 1, -1]]

private theorem factorialPoly_eq_sum (n : Fin 4) :
    factorialPoly ℤ n = ∑ e : Fin 7, C ((factorialCoeffs n).getD e 0) * X ^ (e : ℕ) := by
  fin_cases n <;>
    simp [factorialCoeffs, Fin.sum_univ_succ, factorialPoly_succ] <;> ring

/-- The jet coordinate `(m, k, j)` of `q ^ d`, for `m ≤ 4`. -/
private def monomialJet (r : ℕ+ × ℕ × ℕ) (d : ℕ) : ℤ :=
  (-1) ^ r.2.1 * d.choose r.2.1 * residueCoeff r.1 d r.2.2

private theorem coord_iota_X_pow (i : Fin 10) (d : ℕ) :
    coord (rowFive i).val.1 (rowFive i).val.2.1 (rowFive i).val.2.2
      (iota ℤ (fromPoly ℤ _ (X ^ d))) = monomialJet (rowFive i).val d := by
  have hm : ((rowFive i).val.1 : ℕ) ≤ 4 := by revert i; decide
  have hj : (rowFive i).val.2.2 = 0 ∨ (rowFive i).val.2.2 = 1 := by revert i; decide
  rw [coord_iota_fromPoly_X_pow, X_pow_modByMonic_eq_residueCoeff hm, monomialJet]
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  rcases hj with h | h <;> simp [h]

/-- **The Taylor matrix at precision five.** -/
theorem taylorMatrix_int_five : (taylorMatrix ℤ 5).submatrix rowFive colFive = matrixFive := by
  have h : matrixFive = .of fun i c ↦ ∑ e : Fin 7, (factorialCoeffs (colFive c).1).getD e 0 *
      monomialJet (rowFive i).val ((colFive c).2 + e) := by
    decide +kernel
  rw [h]
  ext i c
  rw [submatrix_apply, taylorMatrix_apply, factorialPoly_eq_sum, Finset.mul_sum, map_sum, map_sum,
    map_sum, of_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mul_left_comm, ← pow_add, ← smul_eq_C_mul, map_smul, map_smul, map_smul, coord_iota_X_pow,
    smul_eq_mul]

/-! ### Jets and digits -/

variable {R : Type*} [CommRing R]

/-- The matrix equation at precision five, for the listed rows and columns: `M_5` sends the vector
of the coefficients of the first four digits of `x` to the jet vector of `x`. -/
theorem matrixFive_mulVec_factorialDigit (x : CycloCompletion R {n | 0 < n}) :
    matrixFive.map (Int.cast : ℤ → R) *ᵥ
        (fun c ↦ (x.factorialDigit (colFive c).1).coeff (colFive c).2) =
      jet 5 (iota R x) ∘ rowFive := by
  let e := Equiv.ofBijective _ colFive_bijective
  have h := submatrix_mulVec_equiv (taylorMatrix R 5)
    ((fun c ↦ (x.factorialDigit c.1).coeff c.2) ∘ e) rowFive e
  rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id,
    taylorMatrix_mulVec_factorialDigit] at h
  rwa [← taylorMatrix_int_five, ← submatrix_map, map_intCast_taylorMatrix]

/-- If `4!` is not a zero divisor, the matrix equation at precision five determines the digits. -/
theorem matrixFive_mulVec_eq_jet_iota_iff (hR : IsLeftRegular (4! : R)) {a : Fin 10 → R}
    {x : CycloCompletion R {n | 0 < n}} :
    matrixFive.map (Int.cast : ℤ → R) *ᵥ a = jet 5 (iota R x) ∘ rowFive ↔
      ∀ c, (x.factorialDigit (colFive c).1).coeff (colFive c).2 = a c := by
  let e := Equiv.ofBijective _ colFive_bijective
  have h := submatrix_mulVec_equiv (taylorMatrix R 5) a rowFive e
  rw [← taylorMatrix_int_five, ← submatrix_map, map_intCast_taylorMatrix]
  refine (Eq.congr_left h).trans <|
    rowFive_bijective.surjective.right_cancellable.trans <|
      (taylorMatrix_mulVec_eq_jet_iota_iff hR).trans <| (e.forall_congr fun c ↦ ?_).symm
  simp [e]

/-- **The jets of Kontsevich's element.** The matrix `M_5` sends the digit vector
`[1, 1, 0, 1, 0, 0, 1, 0, 0, 0]` of `F` to `[1, 3, 1, 5, -1, 2, 8, -3, 11, 5]`. -/
theorem jet_five_iota_kontsevich : jet 5 (iota R (kontsevich R)) ∘ rowFive =
    ![1, 3, 1, 5, -1, 2, 8, -3, 11, 5] := by
  have h : matrixFive *ᵥ ![1, 1, 0, 1, 0, 0, 1, 0, 0, 0] = ![1, 3, 1, 5, -1, 2, 8, -3, 11, 5] := by
    decide +kernel
  have hd : (fun c ↦ ((kontsevich R).factorialDigit (colFive c).1).coeff (colFive c).2) =
      Int.castRingHom R ∘ ![1, 1, 0, 1, 0, 0, 1, 0, 0, 0] := by
    funext c
    rw [colFive_apply]
    fin_cases c <;> simp [coeff_one]
  rw [← matrixFive_mulVec_factorialDigit, hd]
  funext i
  refine (RingHom.map_mulVec (Int.castRingHom R) _ _ i).symm.trans ?_
  rw [h]
  fin_cases i <;> simp

/-- **Recovery of the digits of Kontsevich's element.** If `4!` is not a zero divisor of `R`, an
element with the jet vector of `F` at precision five has its first four digits equal to one. -/
theorem factorialDigit_eq_one_of_jet_five (hR : IsLeftRegular (4! : R))
    {x : CycloCompletion R {n | 0 < n}}
    (hx : jet 5 (iota R x) ∘ rowFive = ![1, 3, 1, 5, -1, 2, 8, -3, 11, 5]) {n : ℕ} (hn : n < 4) :
    x.factorialDigit n = 1 := by
  rw [← jet_five_iota_kontsevich, rowFive_bijective.surjective.right_cancellable] at hx
  rw [(jet_iota_eq_jet_iota_iff hR).1 hx n hn, factorialDigit_kontsevich]

/-! ### An altered jet vector -/

/-- **Rational inversion of an altered jet vector.** Over `ℚ`, the elements whose jet vector is that
of `F` with the first jet changed from one to two are those with the digit vector
`[2, 3/4, 1/4, 65/72, -1/72, 17/72, 275/288, -7/144, 1/32, 17/72]`. -/
theorem jet_five_iota_eq_altered_iff {x : CycloCompletion ℚ {n | 0 < n}} :
    jet 5 (iota ℚ x) ∘ rowFive = ![2, 3, 1, 5, -1, 2, 8, -3, 11, 5] ↔
      ∀ c, (x.factorialDigit (colFive c).1).coeff (colFive c).2 =
        ![2, 3 / 4, 1 / 4, 65 / 72, -1 / 72, 17 / 72, 275 / 288, -7 / 144, 1 / 32, 17 / 72] c := by
  have h : matrixFive.map (Int.cast : ℤ → ℚ) *ᵥ
      ![2, 3 / 4, 1 / 4, 65 / 72, -1 / 72, 17 / 72, 275 / 288, -7 / 144, 1 / 32, 17 / 72] =
        ![2, 3, 1, 5, -1, 2, 8, -3, 11, 5] := by
    decide +kernel
  rw [← matrixFive_mulVec_eq_jet_iota_iff
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero 4))).left, h, eq_comm]

/-- Over `ℚ` the altered jet vector is the jet vector of an element of the completion. -/
example : ∃ x, jet 5 (iota ℚ x) ∘ rowFive = ![2, 3, 1, 5, -1, 2, 8, -3, 11, 5] := by
  let e := Equiv.ofBijective _ rowFive_bijective
  obtain ⟨f, hf⟩ := jet_surjective (R := ℚ) 5 (![2, 3, 1, 5, -1, 2, 8, -3, 11, 5] ∘ e.symm)
  have hQ (N : ℕ) : IsUnit (N ! : ℚ) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 N.factorial_ne_zero)
  refine ⟨(iotaEquiv ℚ hQ).symm f, ?_⟩
  rw [iota_iotaEquiv_symm_apply, hf, Function.comp_assoc]
  exact congrArg _ e.symm_comp_self

/-- **The altered jet vector is not integral.** If `2` is not a unit of `R`, for instance over `ℤ`,
no Taylor collection with the altered jet vector comes from the completion of `R[q]`. -/
theorem notMem_range_iota_of_jet_five (hR : ¬IsUnit (2 : R)) {f : TaylorProduct R}
    (hf : jet 5 f ∘ rowFive = ![2, 3, 1, 5, -1, 2, 8, -3, 11, 5]) : f ∉ Set.range (iota R) := by
  rintro ⟨x, rfl⟩
  -- The first two rows of `M_5` read `a₀ = 2` and `a₀ + 2 a₁ - 2 a₂ = 3`, so `2 (a₁ - a₂) = 1`.
  rw [← matrixFive_mulVec_factorialDigit] at hf
  generalize (fun c ↦ (x.factorialDigit (colFive c).1).coeff (colFive c).2) = a at hf
  have h0 : a 0 = 2 := by
    have := congrFun hf 0
    simp [matrixFive_eq, mulVec, dotProduct, Fin.sum_univ_succ] at this
    linear_combination this
  have h1 : a 0 + 2 * a 1 - 2 * a 2 = 3 := by
    have := congrFun hf 1
    simp [matrixFive_eq, mulVec, dotProduct, Fin.sum_univ_succ] at this
    linear_combination this
  exact hR (.of_mul_eq_one (a 1 - a 2) (by linear_combination h1 - h0))

end TauCeti.Examples
