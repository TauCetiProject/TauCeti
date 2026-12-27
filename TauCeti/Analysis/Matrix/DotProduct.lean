/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Data.Matrix.DotProduct

/-!
# Diagonal and off-diagonal decomposition of matrix forms

For a square matrix `A : Matrix n n 𝕜` over an `RCLike` field `𝕜`, the sesquilinear quadratic form
`star v ⬝ᵥ A *ᵥ v` splits into the weighted squared-norm sum `∑ i, A i i * ‖v i‖ ^ 2` and the
off-diagonal form `star v ⬝ᵥ (A - diagonal A.diag) *ᵥ v`
(`Matrix.star_dotProduct_mulVec_eq_sum_diag_add`), with real-part counterpart
`Matrix.re_star_dotProduct_mulVec_eq_sum_diag_add`. For a symmetric real matrix and a
vector with unit coordinate norms, `Matrix.IsSymm.dotProduct_mulVec_sub_trace_eq_sum_lt`
expresses the form minus the trace as an upper-triangle sum.

Over a linearly ordered field, `Matrix.dotProduct_mulVec_le_of_offDiag_gram` bounds a quadratic
form when the off-diagonal entries on the support of the vector are controlled by a multiple
of the Gram matrix of the entrywise absolute values of a rectangular matrix. The diagonal
entries enter the bound with their original signs.

The form of a diagonal matrix is the weighted sum `∑ i, d i * ‖v i‖ ^ 2`
(`Matrix.star_dotProduct_diagonal_mulVec`), so isotropy of `v` for a real diagonal Hermitian form
gives `∑ k, d k * ‖v k‖ ^ 2 = 0` (`Matrix.sum_mul_norm_sq_eq_zero_of_isotropic`), and the form of
`B * diagonal d * Bᴴ` is the same sum for the coordinates of `Bᴴ *ᵥ v`
(`Matrix.star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec`). With `B` the eigenvector
unitary of a Hermitian matrix, the latter expands a quadratic form over the eigenbasis.

A Hermitian matrix is determined by its quadratic form: if `star v ⬝ᵥ A *ᵥ v = 0` for every `v`,
then `A = 0` (`Matrix.IsHermitian.forall_star_dotProduct_mulVec_self_eq_zero_iff`). This is
polarization for Hermitian forms, read from Mathlib's
`LinearMap.IsSymmetric.inner_map_self_eq_zero` through `Matrix.toEuclideanLin`.

The self pairing `star x ⬝ᵥ x` is real: it is the cast of its real part
(`Matrix.star_dotProduct_self_eq_ofReal_re`), namely of the squared norm `∑ i, ‖x i‖ ^ 2`
(`Matrix.ofReal_sum_norm_sq_eq_dotProduct_star_self`). A real multiple `c • u uᴴ` of the outer
product of `u` with itself is Hermitian (`Matrix.isHermitian_ofReal_smul_vecMulVec_self_star`).
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

variable [RCLike 𝕜]

/-- The form `star v ⬝ᵥ diagonal d *ᵥ v` is the weighted sum of the squared moduli of the
coordinates of `v`. -/
theorem star_dotProduct_diagonal_mulVec (d v : n → 𝕜) :
    star v ⬝ᵥ diagonal d *ᵥ v = ∑ i, d i * ((‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul]; norm_cast

/-- Isotropy of `v : n → 𝕜` for a real diagonal Hermitian form `diagonal (fun i ↦ (d i : 𝕜))`
translates to the real sum identity `∑ k, d k * ‖v k‖ ^ 2 = 0`. -/
theorem sum_mul_norm_sq_eq_zero_of_isotropic {d : n → ℝ} {v : n → 𝕜}
    (hv : star v ⬝ᵥ diagonal (fun i ↦ (d i : 𝕜)) *ᵥ v = 0) :
    ∑ k : n, d k * ‖v k‖ ^ 2 = 0 :=
  RCLike.ofReal_eq_zero.mp <| by
    rw [star_dotProduct_diagonal_mulVec] at hv
    simpa only [RCLike.ofReal_sum, RCLike.ofReal_mul] using hv

/-- An isotropic vector `v : n → 𝕜` for a `±1` diagonal Hermitian form with `0 < ∑ i, ‖v i‖ ^ 2`
forces both signs `+1` and `-1` to occur among `s`. -/
theorem exists_sign_eq_one_and_neg_one_of_isotropic {s : n → ℤˣ} {v : n → 𝕜}
    (hv : star v ⬝ᵥ diagonal (fun i ↦ (s i : 𝕜)) *ᵥ v = 0)
    (hsum_pos : 0 < ∑ i : n, ‖v i‖ ^ 2) :
    (∃ i : n, s i = 1) ∧ (∃ j : n, s j = -1) := by
  have hsum_sign : ∑ k : n, (s k : ℝ) * ‖v k‖ ^ 2 = 0 :=
    sum_mul_norm_sq_eq_zero_of_isotropic (by simpa using hv)
  refine ⟨?_, ?_⟩
  · by_contra hno
    have hall : ∀ k : n, s k = -1 := fun k ↦ Int.units_ne_iff_eq_neg.mp fun hk ↦ hno ⟨k, hk⟩
    have hneg : ∑ k : n, (s k : ℝ) * ‖v k‖ ^ 2 = -(∑ k : n, ‖v k‖ ^ 2) := by
      simp [hall, Finset.sum_neg_distrib]
    linarith
  · by_contra hno
    have hall : ∀ k : n, s k = 1 := fun k ↦ by
      by_contra hk; exact hno ⟨k, Int.units_ne_iff_eq_neg.mp hk⟩
    have hpos : ∑ k : n, (s k : ℝ) * ‖v k‖ ^ 2 = ∑ k : n, ‖v k‖ ^ 2 := by simp [hall]
    linarith

/-- The form of `B * diagonal d * Bᴴ` at `v` is the weighted sum of the squared moduli of the
coordinates of `Bᴴ *ᵥ v`. -/
theorem star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec {m : Type*} [Fintype m]
    (B : Matrix m n 𝕜) (d : n → 𝕜) (v : m → 𝕜) :
    star v ⬝ᵥ (B * diagonal d * Bᴴ) *ᵥ v = ∑ j, d j * ((‖(Bᴴ *ᵥ v) j‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← star_dotProduct_diagonal_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    star_mulVec, conjTranspose_conjTranspose]

/-- Decomposes `star v ⬝ᵥ A *ᵥ v` into its diagonal squared-norm sum and its off-diagonal part
`star v ⬝ᵥ (A - diagonal A.diag) *ᵥ v`. -/
theorem star_dotProduct_mulVec_eq_sum_diag_add (A : Matrix n n 𝕜) (v : n → 𝕜) :
    star v ⬝ᵥ A *ᵥ v =
      (∑ i, A i i * ((‖v i‖ ^ 2 : ℝ) : 𝕜)) + star v ⬝ᵥ (A - diagonal A.diag) *ᵥ v := by
  nth_rw 1 [← add_sub_cancel (diagonal A.diag) A]
  simp only [add_mulVec, dotProduct_add, star_dotProduct_diagonal_mulVec, diag_apply]

omit [DecidableEq n] in
/-- Subtracting a weighted diagonal sum leaves the off-diagonal sum and the weighted
differences from the diagonal squared norms. -/
theorem star_dotProduct_mulVec_sub_sum_diag_eq (A : Matrix n n 𝕜) (v : n → 𝕜) (m : n → ℝ) :
    star v ⬝ᵥ A *ᵥ v - ∑ i, A i i * (m i : 𝕜) =
      (∑ p ∈ (Finset.univ : Finset n).offDiag, A p.1 p.2 * (star (v p.1) * v p.2)) +
      ∑ i, A i i * ((‖v i‖ ^ 2 - m i : ℝ) : 𝕜) := by
  classical
  rw [A.star_dotProduct_mulVec_eq_sum_diag_add,
    A.dotProduct_mulVec_sub_diagonal_eq_sum_offDiag, add_comm, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  simp only [RCLike.ofReal_sub, mul_sub, Pi.star_apply, mul_assoc, mul_left_comm (star _) (A _ _)]

omit [DecidableEq n] in
/-- For a symmetric real matrix `A` and a vector with unit coordinate norms, subtracting
the trace from the quadratic form leaves twice the contribution of the strictly upper triangle. -/
theorem IsSymm.dotProduct_mulVec_sub_trace_eq_sum_lt [LinearOrder n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {v : n → ℝ} (hv : ∀ i, ‖v i‖ = 1) :
    v ⬝ᵥ (A *ᵥ v) - A.trace =
      ∑ p ∈ (Finset.univ : Finset (n × n)) with p.1 < p.2, (2 • A) p.1 p.2 * (v p.1 * v p.2) := by
  calc
    _ = ∑ p ∈ (Finset.univ : Finset n).offDiag, A p.1 p.2 * (v p.1 * v p.2) := by
      simpa [Matrix.trace, hv] using A.star_dotProduct_mulVec_sub_sum_diag_eq v (fun _ ↦ 1)
    _ = _ := by
      rw [TauCeti.sum_offDiag_eq_sum_lt_add_swap, Finset.univ_product_univ]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      calc
        _ = A p.1 p.2 * (v p.1 * v p.2) + A p.1 p.2 * (v p.1 * v p.2) := by
          simp only [Prod.fst_swap, Prod.snd_swap, hA.apply p.1 p.2, mul_comm (v p.2)]
        _ = _ := by simp only [Matrix.smul_apply, two_nsmul, add_mul]

/-- Real part of the diagonal/off-diagonal decomposition of `star v ⬝ᵥ A *ᵥ v`. -/
theorem re_star_dotProduct_mulVec_eq_sum_diag_add (A : Matrix n n 𝕜) (v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ A *ᵥ v) =
      (∑ i, RCLike.re (A i i) * ‖v i‖ ^ 2) + RCLike.re (star v ⬝ᵥ (A - diagonal A.diag) *ᵥ v) := by
  rw [A.star_dotProduct_mulVec_eq_sum_diag_add v, map_add, map_sum]
  simp [RCLike.mul_re]

omit [DecidableEq n] in
/-- **Polarization for Hermitian matrices.** A Hermitian matrix over `ℝ` or `ℂ` whose quadratic
form `star v ⬝ᵥ A *ᵥ v` vanishes identically is zero. -/
theorem IsHermitian.forall_star_dotProduct_mulVec_self_eq_zero_iff {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : (∀ v, star v ⬝ᵥ A *ᵥ v = 0) ↔ A = 0 := by
  classical
  refine ⟨fun h => ?_, fun h v => by simp [h]⟩
  refine toEuclideanLin.injective ?_
  rw [map_zero, ← (isSymmetric_toEuclideanLin_iff.mpr hA).inner_map_self_eq_zero]
  intro x
  rw [inner_eq_zero_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simpa using h x

omit [DecidableEq n] in
/-- The self pairing `star x ⬝ᵥ x` is real: it is the cast of its real part. -/
theorem star_dotProduct_self_eq_ofReal_re (x : n → 𝕜) :
    star x ⬝ᵥ x = (RCLike.re (star x ⬝ᵥ x) : 𝕜) :=
  (RCLike.conj_eq_iff_re.mp (by rw [← RCLike.star_def, ← star_dotProduct_star, star_star])).symm

omit [DecidableEq n] in
/-- The squared norm `∑ i, ‖x i‖ ^ 2`, cast to `𝕜`, is the self pairing `star x ⬝ᵥ x`. -/
theorem ofReal_sum_norm_sq_eq_dotProduct_star_self (x : n → 𝕜) :
    ((∑ i, ‖x i‖ ^ 2 : ℝ) : 𝕜) = star x ⬝ᵥ x := by
  simpa only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp] using
    (EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 x)).symm

omit [Fintype n] [DecidableEq n] in
/-- A real multiple `c • u uᴴ` of the outer product of `u` with itself is Hermitian. -/
theorem isHermitian_ofReal_smul_vecMulVec_self_star (c : ℝ) (u : n → 𝕜) :
    ((c : 𝕜) • vecMulVec u (star u)).IsHermitian :=
  IsHermitian.smul (by simp [IsHermitian, conjTranspose_vecMulVec]) (RCLike.conj_ofReal c)

section Gram

open Finset

variable {ι ρ K : Type*} [Fintype ρ] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem offDiag_le {R : Matrix ρ ι K} {γ e x y : K} {i j : ι}
    (hγ : 0 ≤ γ) (h : |e| ≤ γ * (Rᵀ.map abs * R.map abs) i j) :
    x * (e * y) ≤ (γ * (Rᵀ * R) i i * x ^ 2 + γ * (Rᵀ * R) j j * y ^ 2) / 2 := by
  calc
    _ ≤ |x| * (γ * (Rᵀ.map abs * R.map abs) i j * |y|) := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (abs_nonneg _))
        (abs_nonneg _)
    _ = γ * ∑ p, |R p i * x| * |R p j * y| := by
      simp only [Matrix.mul_apply, transpose_apply, map_apply, sum_mul, mul_sum]
      apply sum_congr rfl
      intro p _
      simp only [abs_mul]
      ring
    _ ≤ γ * ∑ p, ((R p i * x) ^ 2 + (R p j * y) ^ 2) / 2 := by
      apply mul_le_mul_of_nonneg_left _ hγ
      apply sum_le_sum
      intro p _
      have hpair := two_mul_le_add_sq |R p i * x| |R p j * y|
      rw [sq_abs, sq_abs] at hpair
      linarith only [hpair]
    _ = _ := by
      simp only [Matrix.mul_apply, transpose_apply, mul_pow, div_eq_mul_inv, sum_add_distrib,
        ← sum_mul, ← sq]
      ring

variable [Fintype ι]

private theorem sum_pair_bound (f g : ι → K) [DecidableEq ι] :
    (∑ i, ∑ j, ((f i + f j) / 2 + if i = j then g i - f i else 0)) =
      ∑ i, (g i + ((Fintype.card ι : K) - 1) * f i) := by
  simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true, sum_sub_distrib, ← mul_sum]
  ring

/-- A one-sided quadratic form bound from **off-diagonal** Gram error estimates.
Only indices on the support of `v` matter. Each diagonal error is counted exactly;
the remaining `card ι - 1` entries each cost at most one column weight on average. -/
theorem dotProduct_mulVec_le_of_offDiag_gram {E : Matrix ι ι K} {R : Matrix ρ ι K}
    {γ : K} (hγ : 0 ≤ γ) (v : ι → K)
    (hoff : ∀ i j, v i ≠ 0 → v j ≠ 0 → i ≠ j → |E i j| ≤ γ * (Rᵀ.map abs * R.map abs) i j) :
    v ⬝ᵥ (E *ᵥ v) ≤ ∑ i, (E i i + ((Fintype.card ι : K) - 1) * γ * (Rᵀ * R) i i) * v i ^ 2 := by
  classical
  let f := fun i ↦ γ * (Rᵀ * R) i i * v i ^ 2
  let g := fun i ↦ E i i * v i ^ 2
  have hf (i) : 0 ≤ f i :=
    mul_nonneg (mul_nonneg hγ (Matrix.dotProduct_self_nonneg (fun p ↦ R p i))) (sq_nonneg _)
  have he (i j) : v i * (E i j * v j) ≤
      (f i + f j) / 2 + if i = j then g i - f i else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte]
      dsimp [g]
      exact le_of_eq (by ring)
    simp only [hij, ↓reduceIte, add_zero]
    by_cases hi : v i = 0
    · rw [hi, zero_mul]
      exact div_nonneg (add_nonneg (hf i) (hf j)) (by norm_num)
    by_cases hj : v j = 0
    · rw [hj, mul_zero, mul_zero]
      exact div_nonneg (add_nonneg (hf i) (hf j)) (by norm_num)
    exact offDiag_le hγ (hoff i j hi hj hij)
  simp only [mulVec, dotProduct, mul_sum]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ he i j).trans_eq ?_
  rw [sum_pair_bound]
  apply sum_congr rfl
  intro i _
  dsimp only [f, g]
  ring

end Gram

end Matrix
