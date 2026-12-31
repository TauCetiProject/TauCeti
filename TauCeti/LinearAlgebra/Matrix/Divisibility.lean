/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.mul_apply` expands a product entry as a sum; it also re-exports
-- `Mathlib.Data.Matrix.Diagonal`, which supplies `Matrix.diagonal_apply_eq`.
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic
-- `Fin.prod_castLE_dvd_prod_of_injective`, used only inside proofs below.
import TauCeti.Algebra.BigOperators.Fin
-- `Matrix.det_mul_eq_sum_prod_mul_det_submatrix` expands the minors of a product.
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Divisibility of matrix entries and minors under multiplication

A common divisor of the entries of a matrix survives multiplication on either side: every
entry of `P * A * Q` is an `S`-combination of entries of `A`, so anything dividing all of
those divides all of these. Likewise a common divisor of the coordinates of a vector divides
every coordinate of its product with a matrix, so multiplying two vectors congruent modulo `c` by
the same matrix gives vectors congruent modulo `c`, and a common divisor of the entries of a row
vector times a matrix, `c ᵥ* M`, divides `c ⬝ᵥ (M *ᵥ a)` for every `a`; this last statement does
not need commutativity.

Nothing in the entrywise statements needs invertibility, a square shape, or a diagonal target —
only that the products are conformable — so they are at `NonUnitalCommSemiring` and
rectangular. No multiplicative identity is involved; multiplication is used both associatively
and commutatively.

The same holds one level up, for the `k × k` minors over a commutative ring: each minor of
`P * A * Q` is an `R`-combination of minors of `A`. Applied to `diagonal c₁ * Q * diagonal c₂`
with `c₁`, `c₂` divisibility chains, whose `k × k` minors are all divisible by the products of
the first `k` entries of `c₁` and of `c₂`, this bounds the leading invariant factors of a product
of two matrices from below by those of the factors.

The Smith-normal-form theory consumes these statements, but none has a Smith-normal-form
hypothesis and none should require importing that theory to reach.

The minor statements generalize the leading-minor expansion by which the AINTLIB
`LeanModularForms` project (Chris Birkbeck, `LeanModularForms/HeckeRIngs/GLn/DiagonalCosets.lean`)
proves the uniqueness of the Smith normal form, from one diagonal factor to two.

## Main results

* `Matrix.dvd_mul_mul_apply`: a common divisor of the entries of `A` divides every entry of
  `P * A * Q`.
* `Matrix.dvd_mulVec_apply`: a common divisor of the coordinates of `v` divides every
  coordinate of `N *ᵥ v`.
* `Matrix.dvd_mulVec_sub_mulVec_apply`: if `c` divides every coordinate of `v - w`, then it divides
  every coordinate of `N *ᵥ v - N *ᵥ w`.
* `Matrix.dvd_dotProduct_mulVec_of_dvd_vecMul`: a common divisor of the entries of `c ᵥ* M`
  divides `c ⬝ᵥ (M *ᵥ a)` for every `a`.
* `Matrix.pow_dvd_dotProduct_pow_of_dvd_sub_pow`: the Frobenius dot-product divisibility
  from `Matrix.pow_dvd_dotProduct_pow` still holds for a right vector congruent to a vector
  of powers modulo `d^(p^e)`.
* `Matrix.dvd_diag_of_dvd_entries`: if `L * A * R` is `Matrix.diagonal d`, then a common
  divisor of the entries of `A` divides every `d k`.
* `Matrix.forall_dvd_apply_iff_of_mul_eq_mul`: if `W * B = A * W`, then an element coprime to
  `det W` divides every entry of `A` exactly when it divides every entry of `B` — `A` and `B`
  are conjugate after inverting `det W`.
* `Matrix.exists_eq_mul_and_eq_mul_of_mul_eq_mul_of_isCoprime`: if `P * M = N * Q` with `det P`
  and `det Q` coprime, then `Q` is a right divisor of `M`, with `M = W * Q` and `N = P * W`.
* `Matrix.exists_diagonal_mul_eq_mul_diagonal_iff`: `diagonal a * W = v * diagonal a` for some
  matrix `W` exactly when `a i ∣ v i j * a j` for all `i` and `j` (over a domain with every `a i`
  nonzero, this says `diagonal a⁻¹ * v * diagonal a`, computed in the fraction field, is
  integral); by `Matrix.isUnit_det_of_diagonal_mul_eq_mul_diagonal`, over a commutative ring in
  which no `a i` is a zero divisor, such a `W` has unit determinant when `v` does.
* `Matrix.dvd_of_forall_dvd_vecMul`: a common divisor of the entries of `r ᵥ* τ`, with `det τ` a
  unit, divides every entry of `r`.
* `Matrix.dvd_apply_mul_of_dvd_row`: if `a i * b i` divides row `i` of
  `σ * diagonal a * τ * diagonal b`, with `det τ` a unit and `b i` divisible by every `b j`,
  then `a i ∣ σ i k * a k` for every `k`.
* `Matrix.dvd_det_submatrix_mul_mul`: a common divisor of the minors of `A` divides every
  minor of `P * A * Q` of the same size.
* `Matrix.prod_castLE_mul_prod_castLE_dvd_det_submatrix_diagonal_mul_diagonal`: the minors of
  `diagonal c₁ * Q * diagonal c₂` for divisibility chains `c₁`, `c₂`.
* `Matrix.prod_castLE_mul_prod_castLE_dvd_of_mul_diagonal_mul_diagonal_mul_eq`: if
  `P * diagonal c₁ * Q * diagonal c₂ * S = diagonal d`, then the product of the first `k`
  entries of `d` is divisible by those of `c₁` and `c₂`.
-/

public section

namespace Matrix

variable {l m n o S : Type*} [NonUnitalCommSemiring S]

/-- **A common divisor of the entries survives two-sided multiplication.** If `c` divides
every entry of `A`, then it divides every entry of `P * A * Q`, since each entry of the
product is an `S`-combination of entries of `A`. -/
theorem dvd_mul_mul_apply [Fintype m] [Fintype n] {A : Matrix m n S} {c : S}
    (hc : ∀ i j, c ∣ A i j) (P : Matrix l m S) (Q : Matrix n o S) (i : l) (j : o) :
    c ∣ (P * A * Q) i j := by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Dvd.dvd.mul_right (Finset.dvd_sum fun p _ ↦ (hc p k).mul_left _) _

/-- **A common divisor of the coordinates survives multiplication by a matrix.** If `c` divides
every coordinate of `v`, then it divides every coordinate of `N *ᵥ v`. -/
theorem dvd_mulVec_apply [Fintype n] {v : n → S} {c : S} (hc : ∀ j, c ∣ v j) (N : Matrix m n S)
    (i : m) : c ∣ (N *ᵥ v) i :=
  Finset.dvd_sum fun j _ ↦ (hc j).mul_left _

/-- **Multiplication by a matrix preserves congruences.** If `c` divides `v j - w j` for every `j`,
then it divides every coordinate of `N *ᵥ v - N *ᵥ w`. -/
theorem dvd_mulVec_sub_mulVec_apply {R : Type*} [NonUnitalCommRing R] [Fintype n] {v w : n → R}
    {c : R} (h : ∀ j, c ∣ v j - w j) (N : Matrix m n R) (i : m) :
    c ∣ (N *ᵥ v) i - (N *ᵥ w) i := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  exact dvd_mulVec_apply h N i

/-- If `d` divides every entry of the row vector `c ᵥ* M`, it divides `c ⬝ᵥ (M *ᵥ a)` for every
`a`. -/
theorem dvd_dotProduct_mulVec_of_dvd_vecMul {R : Type*} [NonUnitalSemiring R] [Fintype m]
    [Fintype n] (M : Matrix m n R) {c : m → R} {d : R} (hc : ∀ j, d ∣ (c ᵥ* M) j) (a : n → R) :
    d ∣ c ⬝ᵥ (M *ᵥ a) := by
  rw [dotProduct_mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hc j) (a j)

/-- If `d` divides a dot product and `d^(p^e)` divides the prime `p`, then `d^(p^e)` divides
the dot product of the entrywise `p^e`-th powers. -/
theorem pow_dvd_dotProduct_pow {R : Type*} [CommRing R] [Fintype n] {p e : ℕ}
    (hp : p.Prime) {d : R} (hd : d ^ (p ^ e) ∣ (p : R)) {x y : n → R} (h : d ∣ x ⬝ᵥ y) :
    d ^ (p ^ e) ∣ (fun i ↦ x i ^ (p ^ e)) ⬝ᵥ (fun i ↦ y i ^ (p ^ e)) := by
  let I : Ideal R := Ideal.span {d ^ (p ^ e)}
  let ρ := Ideal.Quotient.mk I
  have h0 (r : R) : ρ r = 0 ↔ d ^ (p ^ e) ∣ r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  by_cases hI : I = ⊤
  · exact (h0 _).1 (Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Submodule.mem_top))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ρ]
    exact (h0 _).2 hd)
  have hpow := (h0 _).2 (pow_dvd_pow_of_dvd h (p ^ e))
  simp only [dotProduct, map_pow, map_sum, map_mul] at hpow
  apply (h0 _).1
  simpa only [dotProduct, map_sum, map_mul, map_pow, ← mul_pow, ← sum_pow_char_pow p e]
    using hpow

/-- If `d^(p^e)` divides the prime `p`, `y` is a coordinatewise root of `z` modulo
`d^(p^e)`, and `d` divides `x ⬝ᵥ y`, then `d^(p^e)` divides the dot product of the
entrywise `p^e`-th powers of `x` with `z`. This is the modular-root variant of
`Matrix.pow_dvd_dotProduct_pow`, as in `New.dvd_sum_pow_mul_of_root_dvd` in
`grh/src/New/Derivatives/Divisibility/NullFrames.lean` of grh-lean at `72fead1`. -/
theorem pow_dvd_dotProduct_pow_of_dvd_sub_pow {R : Type*} [CommRing R] [Fintype n] {p e : ℕ}
    (hp : p.Prime) {d : R} (hd : d ^ (p ^ e) ∣ (p : R)) {x y z : n → R}
    (hroot : ∀ i, d ^ (p ^ e) ∣ z i - y i ^ (p ^ e)) (h : d ∣ x ⬝ᵥ y) :
    d ^ (p ^ e) ∣ (fun i ↦ x i ^ (p ^ e)) ⬝ᵥ z := by
  have hdiff : d ^ (p ^ e) ∣
      (fun i ↦ x i ^ (p ^ e)) ⬝ᵥ z -
        (fun i ↦ x i ^ (p ^ e)) ⬝ᵥ (fun i ↦ y i ^ (p ^ e)) := by
    rw [← dotProduct_sub]
    exact Finset.dvd_sum fun i _ ↦ (hroot i).mul_left _
  exact (dvd_iff_dvd_of_dvd_sub hdiff).2 (pow_dvd_dotProduct_pow hp hd h)

/-- **Every common divisor of the entries divides every diagonal entry.** Each `d k` is the
`(k, k)` entry of `L * A * R`, hence an `S`-combination of the entries of `A`. -/
theorem dvd_diag_of_dvd_entries [Fintype m] [Fintype n] [DecidableEq o] (A : Matrix m n S)
    (c : S) (d : o → S) (L : Matrix o m S) (R : Matrix n o S)
    (h : L * A * R = Matrix.diagonal d) (hc : ∀ i j, c ∣ A i j) (k : o) : c ∣ d k := by
  have hkk := congr_fun₂ h k k
  rw [Matrix.diagonal_apply_eq] at hkk
  exact hkk ▸ dvd_mul_mul_apply hc L R k k

/-- **Conjugation by a matrix of determinant coprime to `e` preserves divisibility by `e`.** If
`W * B = A * W`, then `adjugate W * A * W = det W • B` and `W * B * adjugate W = det W • A`, so an
`e` coprime to `det W` divides every entry of `A` exactly when it divides every entry of `B`. -/
theorem forall_dvd_apply_iff_of_mul_eq_mul {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A B W : Matrix n n R} (h : W * B = A * W) {e : R} (he : IsCoprime e W.det) :
    (∀ i j, e ∣ A i j) ↔ ∀ i j, e ∣ B i j := by
  constructor
  · intro hA i j
    have hij := dvd_mul_mul_apply hA W.adjugate W i j
    rw [mul_assoc, ← h, ← mul_assoc, adjugate_mul, smul_mul, one_mul, Matrix.smul_apply,
      smul_eq_mul] at hij
    exact he.dvd_of_dvd_mul_left hij
  · intro hB i j
    have hij := dvd_mul_mul_apply hB W W.adjugate i j
    rw [h, mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul] at hij
    exact he.dvd_of_dvd_mul_left hij

/-- **A right divisor passes through a left factor of coprime determinant.** If `P * M = N * Q`,
where `det P` and `det Q` are coprime, then `Q` is a right divisor of `M`: `M = W * Q` and
`N = P * W` for some `W`. -/
theorem exists_eq_mul_and_eq_mul_of_mul_eq_mul_of_isCoprime {R : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {P : Matrix m m R} {Q : Matrix n n R}
    {M N : Matrix m n R} (h : P * M = N * Q) (hcop : IsCoprime P.det Q.det) :
    ∃ W, M = W * Q ∧ N = P * W := by
  -- The Bézout cofactor: if `a * det P + b * det Q = 1`, take
  -- `W = a • (adj P * N) + b • (M * adj Q)`.
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a • (P.adjugate * N) + b • (M * Q.adjugate), ?_, ?_⟩
  · calc M = (a * P.det + b * Q.det) • M := by rw [hab, one_smul]
      _ = a • (P.adjugate * (P * M)) + b • (M * (Q.adjugate * Q)) := by
          rw [← Matrix.mul_assoc, adjugate_mul, adjugate_mul, add_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
      _ = (a • (P.adjugate * N) + b • (M * Q.adjugate)) * Q := by
          rw [h, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
            Matrix.mul_assoc]
  · calc N = (a * P.det + b * Q.det) • N := by rw [hab, one_smul]
      _ = a • ((P * P.adjugate) * N) + b • (N * Q * Q.adjugate) := by
          rw [mul_adjugate, Matrix.mul_assoc, mul_adjugate, add_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
      _ = P * (a • (P.adjugate * N) + b • (M * Q.adjugate)) := by
          rw [← h, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc,
            Matrix.mul_assoc]

/-- **Divisibility criterion for `diagonal a * W = v * diagonal a`.** Such a matrix `W` exists
exactly when `a i ∣ v i j * a j` for all `i` and `j`, with `W i j` a witness of the divisibility.
No hypothesis on `a` is needed. Over a domain with every `a i` nonzero, `W` is then
`diagonal a⁻¹ * v * diagonal a` computed in the fraction field, so the criterion says that this
conjugate is integral. -/
theorem exists_diagonal_mul_eq_mul_diagonal_iff [Fintype m] [DecidableEq m] {a : m → S}
    {v : Matrix m m S} :
    (∃ W : Matrix m m S, diagonal a * W = v * diagonal a) ↔ ∀ i j, a i ∣ v i j * a j := by
  refine ⟨fun ⟨W, h⟩ i j ↦ ⟨W i j, by simpa using (congrFun (congrFun h i) j).symm⟩, fun h ↦ ?_⟩
  choose W hW using h
  exact ⟨Matrix.of W, by ext i j; simp [hW]⟩

/-- An integral conjugate `W` of a matrix `v` of unit determinant by a diagonal matrix whose
entries are not zero divisors, `diagonal a * W = v * diagonal a`, also has unit determinant. -/
theorem isUnit_det_of_diagonal_mul_eq_mul_diagonal {R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {a : n → R} (ha₀ : ∀ i, a i ∈ nonZeroDivisors R)
    {v W : Matrix n n R} (hv : IsUnit v.det) (h : diagonal a * W = v * diagonal a) :
    IsUnit W.det := by
  have hdet := congrArg det h
  rw [det_mul, det_mul, mul_comm v.det] at hdet
  have hreg : (diagonal a).det ∈ nonZeroDivisors R := by
    rw [det_diagonal]
    exact prod_mem fun i _ ↦ ha₀ i
  rwa [(mul_cancel_left_mem_nonZeroDivisors hreg).1 hdet]

/-- A common divisor of the entries of `r ᵥ* τ`, for `τ` of unit determinant, divides every
entry of `r`: `r ᵥ* τ ᵥ* adjugate τ = det τ • r`. -/
theorem dvd_of_forall_dvd_vecMul {R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {τ : Matrix n n R} (hτ : IsUnit τ.det) {c : R} {r : n → R} (h : ∀ j, c ∣ (r ᵥ* τ) j)
    (k : n) : c ∣ r k := by
  have hr : (r ᵥ* τ) ᵥ* τ.adjugate = τ.det • r := by
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
  have hk : c ∣ τ.det * r k := by
    rw [← smul_eq_mul, ← Pi.smul_apply, ← hr]
    exact Finset.dvd_sum fun j _ ↦ (h j).mul_right _
  exact (hτ.dvd_mul_left).1 hk

/-- **A row of `σ * diagonal a * τ * diagonal b` divisible by `a i * b i`.** If `τ` has unit
determinant, every `b j` is nonzero and divides `b i`, and `a i * b i` divides every entry in row
`i` of `σ * diagonal a * τ * diagonal b`, then `a i ∣ σ i k * a k` for every `k`. Row `i` of the
product is `(fun k ↦ σ i k * a k) ᵥ* τ` scaled entrywise by `b`, so this is
`Matrix.dvd_of_forall_dvd_vecMul` after cancelling `b j`. -/
theorem dvd_apply_mul_of_dvd_row {R : Type*} [CommRing R] [IsDomain R] [Fintype n]
    [DecidableEq n] {a b : n → R} {σ τ : Matrix n n R} (hτ : IsUnit τ.det) (hb₀ : ∀ j, b j ≠ 0)
    {i : n} (hbi : ∀ j, b j ∣ b i) (h : ∀ j, a i * b i ∣ (σ * diagonal a * τ * diagonal b) i j)
    (k : n) : a i ∣ σ i k * a k := by
  refine dvd_of_forall_dvd_vecMul hτ (r := fun k ↦ σ i k * a k) (fun j ↦ ?_) k
  obtain ⟨e, he⟩ := hbi j
  have hj := h j
  have hrow : (σ * diagonal a * τ * diagonal b) i j =
      ((fun k ↦ σ i k * a k) ᵥ* τ) j * b j := by
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [mul_diagonal, vecMul, dotProduct]
  rw [hrow, he, ← mul_assoc, mul_right_comm] at hj
  exact (dvd_mul_right _ e).trans ((mul_dvd_mul_iff_right (hb₀ j)).1 hj)

/-! ### Divisibility of minors

The square analogue of the entrywise statements above: a common divisor of the `k × k` minors
of `A` divides every `k × k` minor of `P * A * Q`. Entries are the `1 × 1` minors. -/

section Minor

variable {ι R : Type*} [CommRing R]

/-- **A common divisor of the minors survives left multiplication.** If `c` divides every
`ι`-minor of `B`, then it divides every `ι`-minor of `A * B`, since each such minor is an
`R`-combination of minors of `B`. -/
theorem dvd_det_submatrix_mul_left [Fintype ι] [DecidableEq ι] [Fintype m]
    {B : Matrix m n R} {c : R} (hc : ∀ (f : ι → m) (g : ι → n), c ∣ (B.submatrix f g).det)
    (A : Matrix l m R) (f : ι → l) (g : ι → n) : c ∣ ((A * B).submatrix f g).det := by
  rw [submatrix_mul A B f id g Function.bijective_id, det_mul_eq_sum_prod_mul_det_submatrix]
  exact Finset.dvd_sum fun r _ ↦ (hc r g).mul_left _

/-- **A common divisor of the minors survives two-sided multiplication.** If `c` divides every
`ι`-minor of `A`, then it divides every `ι`-minor of `P * A * Q`, since each such minor is an
`R`-combination of minors of `A`. -/
theorem dvd_det_submatrix_mul_mul [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n]
    {A : Matrix m n R} {c : R} (hc : ∀ (f : ι → m) (g : ι → n), c ∣ (A.submatrix f g).det)
    (P : Matrix l m R) (Q : Matrix n o R) (f : ι → l) (g : ι → o) :
    c ∣ ((P * A * Q).submatrix f g).det := by
  -- the right factor is handled by transposing it into a left factor
  have hAQ : ∀ (f' : ι → m) (g' : ι → o), c ∣ ((A * Q).submatrix f' g').det := by
    intro f' g'
    rw [← det_transpose, transpose_submatrix, transpose_mul]
    exact dvd_det_submatrix_mul_left
      (fun g'' f'' ↦ by rw [← transpose_submatrix, det_transpose]; exact hc f'' g'') _ g' f'
  rw [Matrix.mul_assoc]
  exact dvd_det_submatrix_mul_left hAQ P f g

end Minor

/-! ### Minors of diagonal matrices with chained entries -/

section ChainMinor

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Minors of a matrix scaled on both sides by divisibility chains.** If `c₁` and `c₂` are
divisibility chains, every `k × k` minor of `diagonal c₁ * Q * diagonal c₂` is divisible by the
product of the first `k` entries of `c₁` times the product of the first `k` entries of `c₂`. -/
theorem prod_castLE_mul_prod_castLE_dvd_det_submatrix_diagonal_mul_diagonal
    {c₁ c₂ : Fin n → R} (hc₁ : ∀ ⦃i j : Fin n⦄, i ≤ j → c₁ i ∣ c₁ j)
    (hc₂ : ∀ ⦃i j : Fin n⦄, i ≤ j → c₂ i ∣ c₂ j) (Q : Matrix (Fin n) (Fin n) R) {k : ℕ}
    (hk : k ≤ n) (f g : Fin k → Fin n) :
    (∏ j : Fin k, c₁ (Fin.castLE hk j)) * ∏ j : Fin k, c₂ (Fin.castLE hk j) ∣
      ((diagonal c₁ * Q * diagonal c₂).submatrix f g).det := by
  -- a repeated row or column makes the minor vanish
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq])]
    exact dvd_zero _
  by_cases hg : Function.Injective g
  swap
  · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
    rw [det_zero_of_column_eq hne (fun i ↦ by simp [hgeq])]
    exact dvd_zero _
  have hsub : (diagonal c₁ * Q * diagonal c₂).submatrix f g =
      diagonal (c₁ ∘ f) * Q.submatrix f g * diagonal (c₂ ∘ g) := by
    ext i j
    simp [diagonal_mul, mul_diagonal]
  rw [hsub, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (Fin.prod_castLE_dvd_prod_of_injective hc₁ hk hf)
    (Fin.prod_castLE_dvd_prod_of_injective hc₂ hk hg)) _

/-- **The leading invariant factors of a product of two diagonal matrices.** If
`P * diagonal c₁ * Q * diagonal c₂ * S = diagonal d` with `c₁`, `c₂` divisibility chains, then
for every `k ≤ n` the product of the first `k` entries of `d` is divisible by the product of
the first `k` entries of `c₁` times that of `c₂`. For `P`, `Q`, `S` invertible this says that
the leading `k` invariant factors of the product of two matrices are divisible by those of
the factors. -/
theorem prod_castLE_mul_prod_castLE_dvd_of_mul_diagonal_mul_diagonal_mul_eq
    {c₁ c₂ d : Fin n → R} (hc₁ : ∀ ⦃i j : Fin n⦄, i ≤ j → c₁ i ∣ c₁ j)
    (hc₂ : ∀ ⦃i j : Fin n⦄, i ≤ j → c₂ i ∣ c₂ j) (P Q S : Matrix (Fin n) (Fin n) R)
    (h : P * diagonal c₁ * Q * diagonal c₂ * S = diagonal d) {k : ℕ} (hk : k ≤ n) :
    (∏ j : Fin k, c₁ (Fin.castLE hk j)) * ∏ j : Fin k, c₂ (Fin.castLE hk j) ∣
      ∏ j : Fin k, d (Fin.castLE hk j) := by
  have hd : ∏ j : Fin k, d (Fin.castLE hk j) =
      ((diagonal d).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
    rw [submatrix_diagonal _ _ (Fin.castLE_injective hk), det_diagonal]
    simp only [Function.comp_apply]
  rw [hd, ← h]
  simpa only [Matrix.mul_assoc] using dvd_det_submatrix_mul_mul
    (prod_castLE_mul_prod_castLE_dvd_det_submatrix_diagonal_mul_diagonal hc₁ hc₂ Q hk) P S
    (Fin.castLE hk) (Fin.castLE hk)

end ChainMinor

end Matrix
