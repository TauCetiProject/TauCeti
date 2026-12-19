/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
This contribution was aided by Muse Spark and Codex.
-/
module
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
/-!
# Checked finite integer matrix certificates

Supplied finite integer data are checked exactly. No normal-form existence or
algorithm is assumed. Includes signed, zero, rectangular and empty cases.
-/
@[expose] public section
open Function
namespace TauCeti.IntegerFibre

variable {ι : Type*} [Fintype ι]
variable {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]

/-- Supplied integer matrices with both inverse identities and the exact transformed matrix. -/
structure IntegerMatrixChange (M : Matrix ρ κ ℤ) where
  /-- Supplied invertible integer row transformation. -/
  U : Matrix.GeneralLinearGroup ρ ℤ
  /-- Supplied invertible integer column transformation. -/
  V : Matrix.GeneralLinearGroup κ ℤ
  /-- Supplied exact transformed rectangular integer matrix. -/
  D : Matrix ρ κ ℤ
  factorization : D = (U : Matrix ρ ρ ℤ) * M * (V : Matrix κ κ ℤ)

/-- Original and transformed exact integer equations agree at every supplied vector. -/
theorem IntegerMatrixChange.equation_iff {M : Matrix ρ κ ℤ} (c : IntegerMatrixChange M)
    (a : κ → ℤ) (t : ρ → ℤ) :
    M.mulVec a = t ↔ c.D.mulVec (((↑(c.V⁻¹) : Matrix κ κ ℤ).mulVec) a) = ((↑c.U : Matrix ρ ρ
      ℤ).mulVec) t := by
  have hd : c.D.mulVec (((↑(c.V⁻¹) : Matrix κ κ ℤ).mulVec) a) = ((↑c.U : Matrix ρ ρ ℤ).mulVec)
    (M.mulVec a) := by
    rw [c.factorization, Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv c.V, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [hd]
  exact ⟨fun h ↦ congrArg ((↑c.U : Matrix ρ ρ ℤ).mulVec) h, fun h ↦
    Matrix.mulVec_injective_of_isUnit c.U.isUnit h⟩

/-- A transformed integer solution reconstructs an exact original solution using V. -/
theorem IntegerMatrixChange.reconstruct_sound {M : Matrix ρ κ ℤ} (c : IntegerMatrixChange M)
    (y : κ → ℤ) (t : ρ → ℤ) (hy : c.D.mulVec y = ((↑c.U : Matrix ρ ρ ℤ).mulVec) t) :
    M.mulVec (((↑c.V : Matrix κ κ ℤ).mulVec) y) = t := by
  apply (c.equation_iff (((↑c.V : Matrix κ κ ℤ).mulVec) y) t).mpr
  simpa only [Matrix.mulVec_mulVec, Units.inv_mul c.V, Matrix.one_mulVec] using hy

/-- Both checked inverse directions give a bijection of the exact integer solution fibres. -/
def IntegerMatrixChange.solutionEquiv {M : Matrix ρ κ ℤ} (c : IntegerMatrixChange M) (t : ρ → ℤ) :
    {a : κ → ℤ // M.mulVec a = t} ≃ {y : κ → ℤ // c.D.mulVec y = ((↑c.U : Matrix ρ ρ ℤ).mulVec)
      t} where
  toFun a := ⟨((↑(c.V⁻¹) : Matrix κ κ ℤ).mulVec) a.val, (c.equation_iff a.val t).mp a.property⟩
  invFun y := ⟨((↑c.V : Matrix κ κ ℤ).mulVec) y.val, c.reconstruct_sound y.val t y.property⟩
  left_inv a := by
    apply Subtype.ext
    simp only [Matrix.mulVec_mulVec, Units.mul_inv c.V, Matrix.one_mulVec]
  right_inv y := by
    apply Subtype.ext
    simp only [Matrix.mulVec_mulVec, Units.inv_mul c.V, Matrix.one_mulVec]

/-- Rectangular diagonal certificates check EVERY entry, with arbitrary signed diagonal values. -/
structure IntegerRectangularDiagonal {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) where
  /-- Arbitrary signed integer diagonal entries; remaining rows need no diagonal column. -/
  diagonal : Fin m → ℤ
  entries : ∀ i j, D i j = if i.val = j.val then diagonal i else 0

/-- In a common row, the exact diagonal equation is one integer multiplication. -/
theorem IntegerRectangularDiagonal.common_row {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (d : IntegerRectangularDiagonal D) (y : Fin n → ℤ) (i : Fin m) (hi : i.val < n) :
    D.mulVec y i = d.diagonal i * y ⟨i.val, hi⟩ := by
  classical
  change (∑ j : Fin n, D i j * y j) = _
  rw [Finset.sum_eq_single ⟨i.val, hi⟩]
  · rw [d.entries]
    simp
  · intro j _ hj
    change D i j * y j = 0
    rw [d.entries]
    have hn : i.val ≠ j.val := by
      intro h
      apply hj
      exact Fin.ext h.symm
    simp only [ite_eq_right hn, zero_mul]
  · simp

/-- Rows beyond the number of columns are identically zero. -/
theorem IntegerRectangularDiagonal.remaining_row {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (d : IntegerRectangularDiagonal D) (y : Fin n → ℤ) (i : Fin m) (hi : ¬i.val < n) :
    D.mulVec y i = 0 := by
  classical
  change (∑ j : Fin n, D i j * y j) = 0
  apply Finset.sum_eq_zero
  intro j _
  change D i j * y j = 0
  rw [d.entries]
  have hn : i.val ≠ j.val := by intro h; exact hi (h.symm ▸ j.isLt)
  simp only [ite_eq_right hn, zero_mul]

/-- Exact finite arithmetic requirements: divisibility in common rows, zero in remaining rows. -/
def IntegerRectangularDiagonal.compatible {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (d : IntegerRectangularDiagonal D) (z : Fin m → ℤ) : Prop :=
  (∀ i : Fin m, i.val < n → d.diagonal i ∣ z i) ∧
  (∀ i : Fin m, ¬i.val < n → z i = 0)

/-- Explicit quotient witnesses give a diagonal solution, with unused column coordinates set to
zero. -/
def IntegerRectangularDiagonal.witnessVector {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (_d : IntegerRectangularDiagonal D) (w : Fin m → ℤ) : Fin n → ℤ :=
  fun j ↦ if hj : j.val < m then w ⟨j.val, hj⟩ else 0

/-- Every checked quotient and zero-row equality yields an exact diagonal integer solution. -/
theorem IntegerRectangularDiagonal.witness_sound {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℤ}
    (d : IntegerRectangularDiagonal D) (z w : Fin m → ℤ)
    (hw : ∀ i : Fin m, i.val < n → d.diagonal i * w i = z i)
    (hz : ∀ i : Fin m, ¬i.val < n → z i = 0) :
    D.mulVec (d.witnessVector w) = z := by
  classical
  ext i
  by_cases hi : i.val < n
  · rw [d.common_row _ i hi]
    simpa only [IntegerRectangularDiagonal.witnessVector, dite_eq_left i.isLt] using hw i hi
  · exact (d.remaining_row _ i hi).trans (hz i hi).symm

omit [DecidableEq κ] in
/-- Divisibility of every paired column forces divisibility of every actual integer image. -/
theorem integralRow_image_divisible (M : Matrix ι κ ℤ) (c : ι → ℤ) (d : ℤ)
    (hc : ∀ j, d ∣ ∑ i, c i * M i j) (a : κ → ℤ) :
    d ∣ ∑ i, c i * (M.mulVec a) i := by
  change d ∣ dotProduct c (M.mulVec a)
  rw [Matrix.dotProduct_mulVec]
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hc j) (a j)

/-- Only an integer row, modulus and finite exact divisibility checks enter this certificate.
Zero modulus is allowed and gives an exact integer annihilator certificate. -/
structure IntegralCongruenceObstruction (M : Matrix ι κ ℤ) (t : ι → ℤ) where
  /-- The integer modulus; no positive-modulus premise is needed for soundness. -/
  modulus : ℤ
  /-- The finite integer row. -/
  row : ι → ℤ
  /-- Every actual integer matrix column pairs to a multiple of the modulus. -/
  column_dvd : ∀ j, modulus ∣ ∑ i, row i * M i j
  /-- The target pairing is not a multiple of the same modulus. -/
  target_not_dvd : ¬ modulus ∣ ∑ i, row i * t i

omit [DecidableEq κ] in
/-- A checked congruence certificate excludes every integer solution of this exact matrix. -/
theorem IntegralCongruenceObstruction.no_integer_solution {M : Matrix ι κ ℤ} {t : ι → ℤ}
    (cert : IntegralCongruenceObstruction M t) : ¬ ∃ a : κ → ℤ, M.mulVec a = t := by
  rintro ⟨a, ha⟩
  apply cert.target_not_dvd
  have he := congrArg (fun v : ι → ℤ ↦ ∑ i, cert.row i * v i) ha
  exact he ▸ integralRow_image_divisible M cert.row cert.modulus cert.column_dvd a

/-- The supplied factorization and checked integer column inverse give U M = D Vi. -/
theorem IntegerMatrixChange.row_factorization {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (c : IntegerMatrixChange M) : (↑c.U : Matrix (Fin m) (Fin m) ℤ) * M = c.D * (↑(c.V⁻¹) :
      Matrix (Fin n) (Fin n) ℤ) := by
  rw [c.factorization, Matrix.mul_assoc, Units.mul_inv c.V, Matrix.mul_one]

/-- Common rows use their signed diagonal modulus; every remaining row uses modulus zero. -/
def diagonalCongruenceModulus {m n : ℕ}
    (diagonal : Fin m → ℤ) (i : Fin m) : ℤ :=
  if i.val < n then diagonal i else 0

/-- Every constructed row/modulus pair has the required exact column-divisibility proof. -/
theorem diagonalCongruence_column_dvd {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (c : IntegerMatrixChange M) (d : IntegerRectangularDiagonal c.D) (i : Fin m) (j : Fin n) :
    diagonalCongruenceModulus (n := n) d.diagonal i ∣ ∑ k : Fin m, c.U i k * M k j := by
  classical
  have he : (∑ k : Fin m, c.U i k * M k j) = c.D.mulVec (fun k ↦ (↑(c.V⁻¹) : Matrix (Fin n) (Fin
    n) ℤ) k j) i := by
    change ((↑c.U : Matrix (Fin m) (Fin m) ℤ) * M) i j = (c.D * (↑(c.V⁻¹) : Matrix (Fin n) (Fin
      n) ℤ)) i j
    exact congrArg (fun A : Matrix (Fin m) (Fin n) ℤ ↦ A i j) c.row_factorization
  rw [he]
  by_cases hi : i.val < n
  · rw [d.common_row _ i hi]
    simpa only [diagonalCongruenceModulus, ite_eq_left hi] using
      dvd_mul_right (d.diagonal i) ((↑(c.V⁻¹) : Matrix (Fin n) (Fin n) ℤ) ⟨i.val, hi⟩ j)
  · rw [d.remaining_row _ i hi]
    simp only [diagonalCongruenceModulus, ite_eq_right hi, dvd_zero]

/-- The constructed finite family passes exactly when every target row pairing is divisible by its
modulus. -/
def diagonalCongruenceChecks {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (c : IntegerMatrixChange M) (d : IntegerRectangularDiagonal c.D) (t : Fin m → ℤ) : Prop :=
  ∀ i : Fin m, diagonalCongruenceModulus (n := n) d.diagonal i ∣ ∑ k : Fin m, c.U i k * t k

/-- The root-standard row/modulus checks are precisely the accepted diagonal compatibility
predicate. -/
theorem diagonalCongruenceChecks_iff_compatible {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (c : IntegerMatrixChange M) (d : IntegerRectangularDiagonal c.D) (t : Fin m → ℤ) :
    diagonalCongruenceChecks c d t ↔ d.compatible (((↑c.U : Matrix (Fin m) (Fin m) ℤ).mulVec) t)
      := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [diagonalCongruenceModulus, hi, Matrix.mulVec, dotProduct] using h i
    · intro i hi
      simpa [diagonalCongruenceModulus, hi, Matrix.mulVec, dotProduct] using h i
  · rintro ⟨hd, hz⟩ i
    by_cases hi : i.val < n
    · simpa [diagonalCongruenceModulus, hi, Matrix.mulVec, dotProduct] using hd i hi
    · simpa [diagonalCongruenceModulus, hi, Matrix.mulVec, dotProduct] using hz i hi

/-- External arithmetic supplies these finite integer data, with no proof fields. -/
structure RawIntegerCertificate (m n : ℕ) where
  /-- Supplied integer row transformation. -/
  U : Matrix (Fin m) (Fin m) ℤ
  /-- Supplied proposed two-sided inverse of the row transformation. -/
  Ui : Matrix (Fin m) (Fin m) ℤ
  /-- Supplied integer column transformation. -/
  V : Matrix (Fin n) (Fin n) ℤ
  /-- Supplied proposed two-sided inverse of the column transformation. -/
  Vi : Matrix (Fin n) (Fin n) ℤ
  /-- Supplied proposed transformed rectangular integer matrix. -/
  D : Matrix (Fin m) (Fin n) ℤ
  /-- Supplied signed diagonal entry for each row, with unused rows permitted. -/
  diagonal : Fin m → ℤ

/-- Exact finite validity conditions on every supplied entry and inverse direction. -/
def RawIntegerCertificate.Valid {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  r.Ui * r.U = 1 ∧ r.U * r.Ui = 1 ∧ r.Vi * r.V = 1 ∧ r.V * r.Vi = 1 ∧
    r.D = r.U * M * r.V ∧
      ∀ i j, r.D i j = if i.val = j.val then r.diagonal i else 0

/-- Validity uses the constructive finite decision procedures for integer entries. -/
instance RawIntegerCertificate.decidableValid {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) : Decidable (r.Valid M) := by
  letI : DecidablePred (fun i : Fin m ↦
      ∀ j : Fin n, r.D i j = if i.val = j.val then r.diagonal i else 0) :=
    fun _ ↦ inferInstance
  unfold Valid
  infer_instance

/-- Computable finite integer check; no complex equality or analytic oracle occurs. -/
def RawIntegerCertificate.check {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  decide (r.Valid M)

/-- Kernel reflection equates successful finite checking with all required identities. -/
theorem RawIntegerCertificate.check_true_iff {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) : r.check M = true ↔ r.Valid M := by
  simp [check]

/-- Rejected raw data are malformed; no claim about the equation's feasibility follows. -/
theorem RawIntegerCertificate.check_false_iff {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) : r.check M = false ↔ ¬ r.Valid M := by
  simp [check]

/-- A successful raw check builds the already accepted two-sided change of basis. -/
def RawIntegerCertificate.toChange {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true) : IntegerMatrixChange M where
  U := ⟨r.U, r.Ui, (r.check_true_iff M).mp hv |>.2.1, (r.check_true_iff M).mp hv |>.1⟩
  V := ⟨r.V, r.Vi, (r.check_true_iff M).mp hv |>.2.2.2.1,
    (r.check_true_iff M).mp hv |>.2.2.1⟩
  D := r.D
  factorization := (r.check_true_iff M).mp hv |>.2.2.2.2.1

/-- A successful raw check also builds the original all-entry diagonal certificate. -/
def RawIntegerCertificate.toDiagonal {m n : ℕ} (r : RawIntegerCertificate m n)
    (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true) :
    IntegerRectangularDiagonal (r.toChange M hv).D where
  diagonal := r.diagonal
  entries := (r.check_true_iff M).mp hv |>.2.2.2.2.2

/-- Finite target check on the original supplied rows, including modulus zero. -/
def RawIntegerCertificate.checkTarget {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) : Bool :=
  decide (∀ i : Fin m, diagonalCongruenceModulus (n := n) r.diagonal i ∣
    ∑ k : Fin m, r.U i k * t k)

/-- The raw target Boolean is precisely the existing finite congruence family. -/
theorem RawIntegerCertificate.checkTarget_true_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hv : r.check M = true) (t : Fin m → ℤ) :
    r.checkTarget t = true ↔ diagonalCongruenceChecks (r.toChange M hv)
      (r.toDiagonal M hv) t := by
  simp only [checkTarget, decide_eq_true_eq]
  rfl

/-- Exact integer quotient on common nonzero diagonal rows; every other row gets zero. -/
@[noinline, nospecialize]
def RawIntegerCertificate.solutionRowQuotient {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) (i : Fin m) : ℤ :=
  if i.val < n then if r.diagonal i = 0 then 0 else r.U.mulVec t i / r.diagonal i else 0

/-- The diagonal vector uses common quotient rows and sets every surplus column to zero. -/
@[noinline, nospecialize]
def RawIntegerCertificate.solutionDiagonalVector {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) : Fin n → ℤ :=
  fun j ↦ if hj : j.val < m then r.solutionRowQuotient t ⟨j.val, hj⟩ else 0

/-- A deterministic integer solution candidate is V times the direct quotient vector. -/
@[noinline, nospecialize]
def RawIntegerCertificate.integerSolutionVector {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) : Fin n → ℤ :=
  r.V.mulVec (r.solutionDiagonalVector t)

/-- The direct arithmetic vector agrees with the accepted diagonal witness construction. -/
theorem RawIntegerCertificate.solutionDiagonalVector_eq_witness {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hv : r.check M = true) (t : Fin m → ℤ) :
    r.solutionDiagonalVector t = (r.toDiagonal M hv).witnessVector (r.solutionRowQuotient t) := by
  unfold solutionDiagonalVector IntegerRectangularDiagonal.witnessVector
  funext j
  split <;> rfl

/-- Checked common rows satisfy the exact quotient multiplication identity, including zero and
signed entries. -/
theorem RawIntegerCertificate.solutionRowQuotient_sound {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hv : r.check M = true) (t : Fin m → ℤ) (ht : r.checkTarget t = true)
    (i : Fin m) (hi : i.val < n) :
    (r.toDiagonal M hv).diagonal i * r.solutionRowQuotient t i = r.U.mulVec t i := by
  have hc := (diagonalCongruenceChecks_iff_compatible (r.toChange M hv)
    (r.toDiagonal M hv) t).mp ((r.checkTarget_true_iff M hv t).mp ht)
  have hd : r.diagonal i ∣ r.U.mulVec t i := hc.1 i hi
  change r.diagonal i * r.solutionRowQuotient t i = r.U.mulVec t i
  by_cases hz : r.diagonal i = 0
  · have he : r.U.mulVec t i = 0 := by simpa only [hz, zero_dvd_iff] using hd
    simp [solutionRowQuotient, hi, hz, he]
  · simpa only [solutionRowQuotient, ite_eq_left hi, ite_eq_right hz] using Int.mul_ediv_cancel' hd

/-- Every remaining transformed target row is zero after successful target checking. -/
theorem RawIntegerCertificate.solution_remaining_row_zero {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hv : r.check M = true) (t : Fin m → ℤ) (ht : r.checkTarget t = true)
    (i : Fin m) (hi : ¬i.val < n) : r.U.mulVec t i = 0 :=
  ((diagonalCongruenceChecks_iff_compatible (r.toChange M hv) (r.toDiagonal M hv) t).mp
    ((r.checkTarget_true_iff M hv t).mp ht)).2 i hi

/-- The directly computed integer quotient vector solves the ORIGINAL exact integer matrix equation.
-/
theorem RawIntegerCertificate.integerSolutionVector_sound {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hv : r.check M = true) (t : Fin m → ℤ) (ht : r.checkTarget t = true) :
    M.mulVec (r.integerSolutionVector t) = t := by
  apply (r.toChange M hv).reconstruct_sound
  rw [r.solutionDiagonalVector_eq_witness M hv t]
  exact (r.toDiagonal M hv).witness_sound (r.U.mulVec t) (r.solutionRowQuotient t)
    (r.solutionRowQuotient_sound M hv t ht) (r.solution_remaining_row_zero M hv t ht)

/-- Successful finite target checking is exactly feasibility of the original integer matrix. -/
theorem RawIntegerCertificate.checkTarget_feasible_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hv : r.check M = true) (t : Fin m → ℤ) :
    r.checkTarget t = true ↔ ∃ a : Fin n → ℤ, M.mulVec a = t := by
  constructor
  · intro ht
    exact ⟨r.integerSolutionVector t, r.integerSolutionVector_sound M hv t ht⟩
  · rintro ⟨a, ha⟩
    apply (r.checkTarget_true_iff M hv t).mpr
    intro i
    have hd := integralRow_image_divisible M ((r.toChange M hv).U i)
      (diagonalCongruenceModulus (n := n) (r.toDiagonal M hv).diagonal i)
      (diagonalCongruence_column_dvd (r.toChange M hv) (r.toDiagonal M hv) i) a
    simpa only [ha] using hd

/-- Failed target checking after valid certificate checking excludes every integer solution. -/
theorem RawIntegerCertificate.checkTarget_infeasible_iff {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ)
    (hv : r.check M = true) (t : Fin m → ℤ) :
    r.checkTarget t = false ↔ ¬∃ a : Fin n → ℤ, M.mulVec a = t := by
  rw [← r.checkTarget_feasible_iff M hv t]
  cases r.checkTarget t <;> simp

end TauCeti.IntegerFibre
