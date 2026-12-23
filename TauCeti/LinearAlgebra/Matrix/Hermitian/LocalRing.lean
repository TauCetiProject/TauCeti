/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Orthonormal bases of unimodular hermitian matrices over a local ring

Let `R` be a commutative local ring with an involution `star`. A hermitian matrix `b` over `R`
whose determinant is a unit is the Gram matrix of a *unimodular* hermitian form on `R^n`. This
file shows that such a form has an orthonormal basis, `kᴴ * b * k = 1`, as soon as

* some trace `s + star s` is a unit (for instance `s = 1` when `2` is a unit), and
* every unit `u` with `star u = u` is a norm `star y * y`.

Both conditions are necessary. Over `ℤ_[2]` with the trivial involution every `s + star s = 2 * s`
lies in the maximal ideal, and the hyperbolic plane `!![0, 1; 1, 0]` represents no unit, while an
orthonormal basis would make it represent `1`. Over `ℝ` with the trivial involution `-1` is not a
norm, and the `1 × 1` matrix `!![-1]` is not congruent to `1`.

The proof is Gram–Schmidt. A unimodular form represents a unit by a vector with a coordinate equal
to `1` (`Matrix.IsHermitian.exists_isUnit_star_dotProduct_mulVec`): a row of `b` contains a unit,
and if no diagonal entry of the two rows involved is a unit, the trace condition produces a vector
of unit norm in the plane they span. That unit is a norm, so the vector may be scaled to norm `1`,
and the orthogonal complement is split off using
`Matrix.conjTranspose_mul_fromBlocks_one₂₂_mul` from `Matrix/SchurComplement/Basic.lean`.

Over a discrete valuation ring the same step diagonalizes every hermitian matrix with nonzero
determinant. The entries generate an ideal `(ϖ ^ m)`, so the matrix is `ϖ ^ m` times a hermitian
matrix with a unit entry. That matrix represents `1` on a line, which is split off, and the
complement is diagonalized by induction on the size.

The integral finite adeles of a CM field are not local, but they are a product of local rings and
of pairs of rings exchanged by the involution, and the statement here is the local case of the
existence of orthonormal bases of unimodular hermitian forms over them.

## Main results

* `Matrix.IsHermitian.exists_isUnit_star_dotProduct_mulVec`: over a local ring with a unit trace,
  a hermitian form with a unit entry represents a unit, by a vector with a coordinate equal to `1`.
* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one`: over a local ring with a unit trace
  whose conjugation-fixed units are norms, a unimodular hermitian matrix `b` satisfies
  `kᴴ * b * k = 1` for some `k`, which is then invertible.
* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_diagonal_pow`: over a discrete valuation
  ring with the same two conditions and an irreducible `ϖ` with `star ϖ = ϖ`, a hermitian matrix
  `A` with nonzero determinant satisfies `kᴴ * A * k = diagonal fun i ↦ ϖ ^ a i` for some
  invertible `k` and exponents `a`.

## References

* R. Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math. 84 (1962), 441–465, for
  unimodular hermitian lattices over local rings of integers.
* M.-A. Knus, *Quadratic and Hermitian Forms over Rings*, Springer, 1991, for hermitian forms
  over local rings.
* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/Adelic/Witt/WittTheorem.lean`
  (declaration `New.exists_orthonormal_Ô`); Apache 2.0, Copyright 2026 Anthropic, PBC. That
  declaration states the result over the integral finite adeles of a CM field; the local
  statement and its proof here are independent of that code.
-/

public section

open Matrix

namespace Matrix

variable {R : Type*} [CommRing R] [StarRing R] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **A hermitian form with a unit entry over a local ring represents a unit.**
Let `R` be a local ring with an involution in which some trace `s + star s` is a unit. A
hermitian matrix `b` with a unit entry takes a unit value `star v ⬝ᵥ b *ᵥ v` at a vector `v`
with a coordinate equal to `1`. -/
theorem IsHermitian.exists_isUnit_star_dotProduct_mulVec [IsLocalRing R]
    {b : Matrix n n R} (hb : b.IsHermitian) (hentry : ∃ i j, IsUnit (b i j)) {s : R}
    (hs : IsUnit (s + star s)) :
    ∃ i v, v i = 1 ∧ IsUnit (star v ⬝ᵥ b *ᵥ v) := by
  classical
  -- the value at a basis vector is a diagonal entry
  have hsingle (j : n) : star (Pi.single j 1 : n → R) ⬝ᵥ b *ᵥ Pi.single j 1 = b j j := by
    simp
  obtain ⟨i, j, hij⟩ := hentry
  by_cases hii : IsUnit (b i i)
  · exact ⟨i, Pi.single i 1, Pi.single_eq_same i 1, by rwa [hsingle]⟩
  by_cases hjj : IsUnit (b j j)
  · exact ⟨j, Pi.single j 1, Pi.single_eq_same j 1, by rwa [hsingle]⟩
  have hne : j ≠ i := by rintro rfl; exact hii hij
  -- in the plane of `e_i` and `e_j`, the vector `e_i + t e_j` with `b i j * t = s`
  set t : R := ↑hij.unit⁻¹ * s with ht
  have hts : b i j * t = s := by rw [ht, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have hval : star (Pi.single i 1 + Pi.single j t : n → R) ⬝ᵥ b *ᵥ (Pi.single i 1 + Pi.single j t) =
      (s + star s) + (b i i + star t * (b j j * t)) := by
    have hji : b j i = star (b i j) := by rw [← hb.apply i j, star_star]
    have hts' : star t * star (b i j) = star s := by rw [← star_mul', mul_comm, hts]
    -- expanding bilinearly: `b i i + star t * b j i + t * (b i j + star t * b j j)`
    simp [mulVec_add, mulVec_single, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_eq_mul, hji]
    linear_combination hts + hts'
  refine ⟨i, Pi.single i 1 + Pi.single j t, by simp [hne.symm], ?_⟩
  -- a unit plus a sum of two nonunits is a unit
  have hrest : ¬IsUnit (b i i + star t * (b j j * t)) := IsLocalRing.nonunits_add hii
    fun h ↦ hjj (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right h))
  rw [hval]
  exact TauCeti.isUnit_add_of_isUnit_of_not_isUnit hs hrest

/-- **Normalizing a vector of unit norm.** If every conjugation-fixed unit is a norm, a vector `v`
with a unit coordinate `v i` and unit norm for a hermitian `b` yields an invertible change of
basis `P`
after which the `i`-th basis vector has norm `1`. -/
private theorem IsHermitian.exists_isUnit_det_and_conjTranspose_mul_mul_apply_self_eq_one
    {b : Matrix n n R} (hb : b.IsHermitian)
    (hnorm : ∀ u : R, IsUnit u → star u = u → ∃ y, star y * y = u) {i : n} {v : n → R}
    (hvi : IsUnit (v i)) (hv : IsUnit (star v ⬝ᵥ b *ᵥ v)) :
    ∃ P : Matrix n n R, IsUnit P.det ∧ (Pᴴ * b * P) i i = 1 := by
  obtain ⟨y, hy⟩ := hnorm _ hv (hb.star_dotProduct_mulVec_comm v v)
  have hyu : IsUnit y := isUnit_of_mul_isUnit_right (hy ▸ hv)
  set z : R := ↑hyu.unit⁻¹
  have hzy : z * y = 1 := IsUnit.val_inv_mul hyu
  -- the change of basis replacing the `i`-th basis vector by `z • v`
  refine ⟨updateCol 1 i (z • v), ?_, ?_⟩
  · have hdet : (updateCol (1 : Matrix n n R) i (z • v)).det = z * v i := by
      rw [← det_transpose, ← updateRow_transpose, transpose_one, det_updateRow_one]
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hdet]
    exact (hyu.unit⁻¹).isUnit.mul hvi
  · have hscale : star (z • v) ⬝ᵥ b *ᵥ (z • v) =
        (star z * z) * (star v ⬝ᵥ b *ᵥ v) := by
      simpa only [Pi.star_def, Function.comp_def, starRingEnd_apply] using
        b.comp_smul_dotProduct_mulVec_smul (starRingEnd R) z v
    rw [conjTranspose_mul_mul_updateCol_apply_self, hscale, ← hy]
    have hzy' : star z * star y = 1 := by rw [← star_mul', hzy, star_one]
    calc
      (star z * z) * (star y * y) = (star z * star y) * (z * y) := by ac_rfl
      _ = 1 := by rw [hzy', hzy, mul_one]

/-- **Diagonalizing a hermitian block matrix with lower right block `1`.** For a hermitian `c`
with `c.toBlocks₂₂ = 1`, the Schur complement `S = c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ` is
hermitian with the determinant of `c`, and every invertible `kS` that makes `S` diagonal extends
to an invertible `K` that makes `c` diagonal, with the entries `1` on the second block. -/
private theorem IsHermitian.exists_split_of_toBlocks₂₂_eq_one {m o : Type*} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] {c : Matrix (m ⊕ o) (m ⊕ o) R}
    (hc : c.IsHermitian) (h22 : c.toBlocks₂₂ = 1) :
    (c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ).IsHermitian ∧
      (c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ).det = c.det ∧
      ∀ kS : Matrix m m R, IsUnit kS → ∀ d,
        kSᴴ * (c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ) * kS = diagonal d →
        ∃ K : Matrix (m ⊕ o) (m ⊕ o) R, IsUnit K ∧ Kᴴ * c * K = diagonal (Sum.elim d 1) := by
  have hch :
      (Matrix.fromBlocks c.toBlocks₁₁ c.toBlocks₁₂ c.toBlocks₂₁ c.toBlocks₂₂).IsHermitian := by
    rw [fromBlocks_toBlocks]
    exact hc
  obtain ⟨hA, hBC, -, -⟩ := isHermitian_fromBlocks_iff.1 hch
  have hcb : c = Matrix.fromBlocks c.toBlocks₁₁ c.toBlocks₁₂ c.toBlocks₁₂ᴴ 1 := by
    rw [hBC, ← h22, fromBlocks_toBlocks]
  refine ⟨hA.sub (isHermitian_mul_conjTranspose_self _), by rw [← det_fromBlocks_one₂₂, ← hcb],
    fun kS hkS d hd ↦ ⟨Matrix.fromBlocks kS 0 (-(c.toBlocks₁₂ᴴ * kS)) 1, ?_, ?_⟩⟩
  · rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₁₂, det_one, mul_one]
    exact (isUnit_iff_isUnit_det _).1 hkS
  have hK := conjTranspose_mul_fromBlocks_one₂₂_mul c.toBlocks₁₁ c.toBlocks₁₂ kS
  rw [hd, ← hcb] at hK
  rw [hK, ← fromBlocks_diagonal, Pi.one_def, diagonal_one]

/-- **The block step of Gram–Schmidt.** If the `i`-th basis vector has norm `1` for a hermitian
`b`, then `b` splits as this line plus a hermitian matrix `c` on the complement of `i` with the
same determinant: every invertible `kS` that makes `c` diagonal extends to an invertible `k` that
makes `b` diagonal, with the entry `1` at `i`. -/
private theorem IsHermitian.exists_split_of_apply_self_eq_one {b : Matrix n n R}
    (hb : b.IsHermitian) {i : n} (hi : b i i = 1) :
    ∃ c : Matrix {j // j ≠ i} {j // j ≠ i} R, c.IsHermitian ∧ c.det = b.det ∧
      ∀ kS : Matrix {j // j ≠ i} {j // j ≠ i} R, IsUnit kS → ∀ d, kSᴴ * c * kS = diagonal d →
        ∃ k : Matrix n n R, IsUnit k ∧
          kᴴ * b * k = diagonal fun j ↦ if h : j = i then 1 else d ⟨j, h⟩ := by
  -- order the basis as the complement of `i`, followed by `i`
  let e : {j // j ≠ i} ⊕ {j // j = i} ≃ n :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl (· = i))
  set c := b.submatrix e e with hc
  have h22 : c.toBlocks₂₂ = 1 := by
    ext ⟨a, rfl⟩ ⟨a', rfl⟩
    simp [c, e, toBlocks₂₂, hi]
  have hcH : c.IsHermitian := hb.submatrix e
  obtain ⟨hS, hSdet, hsplit⟩ := hcH.exists_split_of_toBlocks₂₂_eq_one h22
  refine ⟨_, hS, by rw [hSdet, hc, det_submatrix_equiv_self], fun kS hkS d hd ↦ ?_⟩
  -- transport the diagonalizing basis of `c` back along `e`
  obtain ⟨K, hK, hKc⟩ := hsplit kS hkS d hd
  refine ⟨K.submatrix e.symm e.symm, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det, det_submatrix_equiv_self, ← isUnit_iff_isUnit_det]
    exact hK
  have hbc : b = c.submatrix e.symm e.symm := by
    rw [hc, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [conjTranspose_submatrix, hbc, submatrix_mul_equiv, submatrix_mul_equiv]
  rw [hKc, submatrix_diagonal_equiv]
  congr 1
  funext j
  by_cases h : j = i <;> simp [e, h]

/-- **The block step of Gram–Schmidt, unimodular case.** If the `i`-th basis vector has norm `1`
for a unimodular hermitian `b`, and the unimodular hermitian matrices on the complement of `i` have
orthonormal bases, then so does `b`. -/
private theorem IsHermitian.exists_conjTranspose_mul_mul_eq_one_of_apply_self_eq_one
    {b : Matrix n n R} (hb : b.IsHermitian) (hdet : IsUnit b.det) {i : n} (hi : b i i = 1)
    (ih : ∀ c : Matrix {j // j ≠ i} {j // j ≠ i} R, c.IsHermitian → IsUnit c.det →
      ∃ k, kᴴ * c * k = 1) :
    ∃ k : Matrix n n R, kᴴ * b * k = 1 := by
  obtain ⟨c, hc, hcdet, hsplit⟩ := hb.exists_split_of_apply_self_eq_one hi
  obtain ⟨kS, hkS⟩ := ih c hc (hcdet ▸ hdet)
  obtain ⟨k, -, hk⟩ := hsplit kS (IsUnit.of_mul_eq_one_right _ hkS) 1 (hkS.trans diagonal_one.symm)
  refine ⟨k, hk.trans ?_⟩
  rw [← diagonal_one]
  congr 1
  funext j
  split_ifs <;> rfl
/-- **Orthonormal bases of unimodular hermitian forms over a local ring.** Let `R` be a local
ring with an involution in which some trace `s + star s` is a unit and every unit `u` with
`star u = u` is a norm `star y * y`. Then every hermitian matrix `b` over `R` with unit
determinant is congruent to the identity: `kᴴ * b * k = 1` for some invertible `k`. -/
theorem IsHermitian.exists_conjTranspose_mul_mul_eq_one [IsLocalRing R] {b : Matrix n n R}
    (hb : b.IsHermitian) (hdet : IsUnit b.det) {s : R} (hs : IsUnit (s + star s))
    (hnorm : ∀ u : R, IsUnit u → star u = u → ∃ y, star y * y = u) :
    ∃ k : Matrix n n R, IsUnit k ∧ kᴴ * b * k = 1 := by
  suffices ∃ k : Matrix n n R, kᴴ * b * k = 1 by
    obtain ⟨k, hk⟩ := this
    exact ⟨k, IsUnit.of_mul_eq_one_right _ hk, hk⟩
  induction h : Fintype.card n using Nat.strong_induction_on generalizing n with
  | _ N ih =>
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨i₀⟩ := hn
  obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum
    (Matrix.det_eq_sum_mul_adjugate_row b i₀ ▸ hdet)
  obtain ⟨i, v, hvi, hv⟩ := hb.exists_isUnit_star_dotProduct_mulVec
    ⟨i₀, j, isUnit_of_mul_isUnit_left hj⟩ hs
  obtain ⟨P, hP, hPi⟩ :=
    hb.exists_isUnit_det_and_conjTranspose_mul_mul_apply_self_eq_one hnorm
      (by rw [hvi]; exact isUnit_one) hv
  have hb₁ : (Pᴴ * b * P).IsHermitian := isHermitian_conjTranspose_mul_mul P hb
  have hdet₁ : IsUnit (Pᴴ * b * P).det := by
    rw [det_mul, det_mul, det_conjTranspose]
    exact (hP.star.mul hdet).mul hP
  obtain ⟨k, hk⟩ := hb₁.exists_conjTranspose_mul_mul_eq_one_of_apply_self_eq_one hdet₁ hPi
    fun c hc hcdet ↦ ih _ (h ▸ Fintype.card_subtype_lt (x := i) (by simp)) hc hcdet rfl
  exact ⟨P * k, by rw [conjTranspose_mul, ← hk]; simp only [Matrix.mul_assoc]⟩

omit [StarRing R] [Fintype n] [DecidableEq n] in
/-- **A matrix over a discrete valuation ring is a power of a uniformizer times a matrix with a
unit entry.** If `ϖ` is irreducible in a discrete valuation ring `R`, every nonzero matrix `A`
over `R` is `ϖ ^ m • B` for some `m` and a matrix `B` with a unit entry. -/
theorem exists_eq_pow_smul_and_isUnit_apply [Finite n] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) {A : Matrix n n R} (hA : A ≠ 0) :
    ∃ (m : ℕ) (B : Matrix n n R), A = ϖ ^ m • B ∧ ∃ i j, IsUnit (B i j) := by
  have := Fintype.ofFinite n
  -- the ideal generated by the entries is `(ϖ ^ m)`
  set I : Ideal R := Ideal.span (Set.range fun p : n × n ↦ A p.1 p.2)
  have hmem (i j : n) : A i j ∈ I := Ideal.subset_span ⟨(i, j), rfl⟩
  have hI : I ≠ ⊥ := fun h ↦ hA (Matrix.ext fun i j ↦ by simpa [h] using hmem i j)
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
  choose B hB using fun i j ↦ Ideal.mem_span_singleton'.1 (hm ▸ hmem i j)
  refine ⟨m, Matrix.of fun i j ↦ B i j, Matrix.ext fun i j ↦ by simp [hB, mul_comm], ?_⟩
  -- writing `ϖ ^ m` as a combination of the entries gives a unit combination of entries of `B`
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hm ▸ Ideal.mem_span_singleton_self _)
  have hsum : ∑ p : n × n, c p * B p.1 p.2 = 1 := by
    have hterm (p : n × n) : ϖ ^ m * (c p * B p.1 p.2) = c p * A p.1 p.2 := by
      rw [← hB]; ring
    apply mul_left_cancel₀ (pow_ne_zero m hϖ.ne_zero)
    rw [mul_one, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun p _ ↦ hterm p).trans hc
  obtain ⟨p, -, hp⟩ := IsLocalRing.exists_of_isUnit_sum (hsum ▸ isUnit_one)
  exact ⟨p.1, p.2, isUnit_of_mul_isUnit_right hp⟩

/-- **Dividing a hermitian matrix by a power of a uniformizer.** If `ϖ` is irreducible in a
discrete valuation ring `R` and `star ϖ = ϖ`, a hermitian matrix `A` over `R` with nonzero
determinant is `ϖ ^ m • B` for a hermitian matrix `B` with nonzero determinant and a unit
entry. -/
private theorem IsHermitian.exists_eq_pow_smul_of_det_ne_zero [IsDomain R]
    [IsDiscreteValuationRing R] [Nonempty n] {A : Matrix n n R} (hA : A.IsHermitian)
    (hdet : A.det ≠ 0) {ϖ : R} (hϖ : Irreducible ϖ) (hϖs : star ϖ = ϖ) :
    ∃ (m : ℕ) (B : Matrix n n R),
      A = ϖ ^ m • B ∧ B.IsHermitian ∧ B.det ≠ 0 ∧ ∃ i j, IsUnit (B i j) := by
  obtain ⟨m, B, rfl, hB⟩ :=
    exists_eq_pow_smul_and_isUnit_apply hϖ (A := A) fun h ↦ hdet (by rw [h, det_zero])
  refine ⟨m, B, rfl, ?_, right_ne_zero_of_mul (det_smul B (ϖ ^ m) ▸ hdet), hB⟩
  -- `ϖ ^ m` is fixed by `star` and is not a zero divisor
  have h₁ := hA.eq
  rw [conjTranspose_smul, star_pow, hϖs] at h₁
  exact smul_right_injective _ (pow_ne_zero m hϖ.ne_zero) h₁

/-- **Multiplying a diagonal form by a power of `ϖ`.** If `k` makes `Pᴴ * B * P` diagonal with
the entry `1` at `i` and powers of `ϖ` elsewhere, then `P * k` makes `ϖ ^ m • B` diagonal with
powers of `ϖ` on the diagonal. -/
private theorem conjTranspose_mul_pow_smul_mul_eq_diagonal_pow {ϖ : R} (m : ℕ)
    {B P k : Matrix n n R} {i : n} {a : {j // j ≠ i} → ℕ}
    (hk : kᴴ * (Pᴴ * B * P) * k = diagonal fun j ↦ if h : j = i then 1 else ϖ ^ a ⟨j, h⟩) :
    (P * k)ᴴ * (ϖ ^ m • B) * (P * k) =
      diagonal fun j ↦ ϖ ^ (m + if h : j = i then 0 else a ⟨j, h⟩) := by
  have hPk : (P * k)ᴴ * (ϖ ^ m • B) * (P * k) = ϖ ^ m • (kᴴ * (Pᴴ * B * P) * k) := by
    simp only [conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hPk, hk]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    by_cases hp : p = i <;> simp [hp, pow_add]
  · simp [hpq]

/-- **Diagonalization of hermitian matrices over a discrete valuation ring.** Let `R` be a
discrete valuation ring with an involution, and let `ϖ` be an irreducible element with
`star ϖ = ϖ`. Assume that some trace `s + star s` is a unit and that every unit `u` with
`star u = u` is a norm `star y * y`. Then every hermitian matrix `A` over `R` with nonzero
determinant is congruent to a diagonal matrix of powers of `ϖ`: there are an invertible `k` and
exponents `a` with `kᴴ * A * k = diagonal fun i ↦ ϖ ^ a i`. -/
theorem IsHermitian.exists_conjTranspose_mul_mul_eq_diagonal_pow [IsDomain R]
    [IsDiscreteValuationRing R] {A : Matrix n n R} (hA : A.IsHermitian) (hdet : A.det ≠ 0)
    {ϖ : R} (hϖ : Irreducible ϖ) (hϖs : star ϖ = ϖ) {s : R} (hs : IsUnit (s + star s))
    (hnorm : ∀ u : R, IsUnit u → star u = u → ∃ y, star y * y = u) :
    ∃ k : Matrix n n R, IsUnit k ∧ ∃ a : n → ℕ, kᴴ * A * k = diagonal fun i ↦ ϖ ^ a i := by
  induction h : Fintype.card n using Nat.strong_induction_on generalizing n with
  | _ N ih =>
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, isUnit_one, isEmptyElim, Subsingleton.elim _ _⟩
  obtain ⟨m, B, rfl, hB, hBdet, i₀, j, hj⟩ := hA.exists_eq_pow_smul_of_det_ne_zero hdet hϖ hϖs
  -- split off a line on which `B` takes the value `1`
  obtain ⟨i, v, hvi, hv⟩ := hB.exists_isUnit_star_dotProduct_mulVec ⟨i₀, j, hj⟩ hs
  obtain ⟨P, hP, hPi⟩ :=
    hB.exists_isUnit_det_and_conjTranspose_mul_mul_apply_self_eq_one hnorm
      (by rw [hvi]; exact isUnit_one) hv
  obtain ⟨c, hc, hcdet, hsplit⟩ :=
    (isHermitian_conjTranspose_mul_mul P hB).exists_split_of_apply_self_eq_one hPi
  have hcdet' : c.det ≠ 0 := by
    rw [hcdet, det_mul, det_mul, det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero hP.star.ne_zero hBdet) hP.ne_zero
  -- the complement is smaller
  obtain ⟨kS, hkS, a, hka⟩ :=
    ih _ (h ▸ Fintype.card_subtype_lt (x := i) (by simp)) hc hcdet' rfl
  obtain ⟨k, hk, hkb⟩ := hsplit kS hkS _ hka
  exact ⟨P * k, ((isUnit_iff_isUnit_det P).2 hP).mul hk, _,
    conjTranspose_mul_pow_smul_mul_eq_diagonal_pow m hkb⟩

end Matrix
