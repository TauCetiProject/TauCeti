/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Group.Pi

/-!
# Euclidean operator norms and the largest Gram eigenvalue

For a rectangular matrix `A`, the square of its Euclidean operator norm is the largest
real eigenvalue of its source Gram matrix `Aᴴ * A`. We express this both with the decreasing
eigenvalue list and as an `IsGreatest` statement about the real spectrum. A unit eigenvector
for this eigenvalue attains the operator norm, including when `A = 0`.

The source must be nonempty for a largest eigenvalue or a unit attaining vector to exist.
For an empty source the operator norm is zero by subsingleton elimination, and
`spectrum.of_subsingleton` gives the empty Gram spectrum. Conversely, a positive operator norm
forces a nonempty source.

For a Hermitian matrix, each ordered eigenvalue, and the largest eigenvalue, is bounded in
absolute value by the operator norm, which on a nonempty carrier is the larger of the absolute
values of the largest and smallest eigenvalues, and the `2 * k`-th power of the operator norm is
bounded by the real trace of the `2 * k`-th matrix power, provided the matrix is nonempty when
`k = 0`. This is the trace bound behind moment estimates for the operator norm of random
matrices. For a positive-semidefinite matrix, every power of the operator norm, that is of the
largest eigenvalue, is bounded by the real trace of the same matrix power, again provided the
matrix is nonempty for the zeroth power. For positive-semidefinite `B` and `c ≥ 0`, the operator
norm bound `‖B‖ ≤ c` is equivalent to `B ≤ c • 1` in the Loewner order
(`Matrix.PosSemidef.l2_opNorm_le_iff`).
A Hermitian matrix whose operator norm is at least `t > 0` has an eigenvalue at least `t`, or its
negative has one. A real star-algebra homomorphism between `ℝ` and `ℂ`, applied entrywise, preserves
the operator norm (`Matrix.l2_opNorm_map_starAlgHom`).
For a positive-semidefinite matrix `z`, `‖z - 1‖ ≤ ‖z * z - 1‖`
(`Matrix.PosSemidef.l2_opNorm_sub_one_le_norm_mul_self_sub_one`), the matrix case of
`IsSelfAdjoint.norm_sub_one_le_norm_mul_self_sub_one` for the isometric functional calculus.

Off one eigendirection, the bilinear form of a Hermitian matrix is bounded by the largest
remaining eigenvalue modulus: if `|μ_j| ≤ β` for every `j ≠ i₀` and `x` is orthogonal to
the `i₀`-th eigenvector, then `|x ⬝ T y| ≤ β ‖x‖ ‖y‖` for every `y`
(`Matrix.IsHermitian.abs_dotProduct_mulVec_le_of_orthogonal`), the bilinear step behind the
expander mixing lemma.

All matrix norms here use `Matrix.Norms.L2Operator`, hence agree with the norms of the
native maps on `EuclideanSpace`. The proof uses Mathlib's
`Matrix.IsHermitian.spectral_theorem`, its orthonormal eigenvector basis, and
`Matrix.l2_opNorm_conjTranspose_mul_self`.
-/

public section

open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- A matrix with positive Euclidean operator norm has a nonempty source index type: for an
empty source the matrix is zero. -/
theorem nonempty_of_l2_opNorm_pos {A : Matrix m n 𝕜} (h : 0 < ‖A‖) : Nonempty n := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  rw [Subsingleton.elim A 0, norm_zero] at h
  exact lt_irrefl _ h

/-- The Euclidean operator norm of a Hermitian matrix is the sup norm of its real
eigenvalue list. This includes the empty index type. -/
theorem IsHermitian.l2_opNorm_eq_norm_eigenvalues {B : Matrix n n 𝕜}
    (hB : B.IsHermitian) : ‖B‖ = ‖hB.eigenvalues‖ := by
  conv_lhs => rw [hB.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  simp only [Pi.norm_def]
  congr 2
  funext i
  apply NNReal.eq
  simp

/-- A matrix over `𝕜` has the same Euclidean operator norm as its image under a real star-algebra
homomorphism `f : 𝕜 →⋆ₐ[ℝ] 𝕜'`. For the inclusion of `ℝ` in `ℂ` this is
`Matrix.l2_opNorm_map_ofReal`. -/
@[simp]
theorem l2_opNorm_map_starAlgHom {𝕜' : Type*} [RCLike 𝕜'] (A : Matrix m n 𝕜)
    (f : 𝕜 →⋆ₐ[ℝ] 𝕜') : ‖A.map f‖ = ‖A‖ := by
  have hA := isHermitian_conjTranspose_mul_self A
  have hmap : (A.map f)ᴴ * A.map f = (Aᴴ * A).map f := by
    rw [Matrix.map_mul, conjTranspose_map _ (map_star f)]
  have hA' : ((Aᴴ * A).map f).IsHermitian := hmap ▸ isHermitian_conjTranspose_mul_self (A.map f)
  refine (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self, hmap,
    hA'.l2_opNorm_eq_norm_eigenvalues, hA.eigenvalues_map_starAlgHom f hA',
    ← hA.l2_opNorm_eq_norm_eigenvalues]

/-- On a nonempty carrier, the Euclidean operator norm of a positive-semidefinite matrix
is the first entry of its decreasing eigenvalue list. -/
theorem PosSemidef.l2_opNorm_eq_eigenvalues₀_zero [Nonempty n] {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) :
    ‖B‖ = hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have he (i : Fin (Fintype.card n)) : hB.isHermitian.eigenvalues (e i) =
      hB.isHermitian.eigenvalues₀ i := by
    simp [IsHermitian.eigenvalues, e]
  have hnonneg : 0 ≤ hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [← he]
    exact hB.eigenvalues_nonneg _
  rw [hB.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg hnonneg).2 fun i ↦ ?_
    rw [Real.norm_of_nonneg (hB.eigenvalues_nonneg i)]
    exact hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm i))
  · simpa only [he, Real.norm_of_nonneg hnonneg] using
      norm_le_pi_norm hB.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩)

/-- The Euclidean operator norm of a positive-semidefinite matrix is its largest eigenvalue. On an
empty index type both sides are `0`. -/
theorem PosSemidef.l2_opNorm_eq_iSup_eigenvalues {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    ‖B‖ = ⨆ i, hB.isHermitian.eigenvalues i := by
  rw [hB.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Real.iSup_nonneg hB.eigenvalues_nonneg)).2
    fun i ↦ ?_) (Real.iSup_le (fun i ↦ ?_) (norm_nonneg _))
  · rw [Real.norm_of_nonneg (hB.eigenvalues_nonneg i)]
    exact le_ciSup (Finite.bddAbove_range _) i
  · exact (Real.le_norm_self _).trans (norm_le_pi_norm hB.isHermitian.eigenvalues i)

/-- Every power of the Euclidean operator norm of a positive-semidefinite matrix, that is of its
largest eigenvalue, is at most the real trace of the same power of the matrix. The carrier must be
nonempty when `k = 0`: for the empty matrix and `k = 0` the left side is `1` and the trace is `0`.
-/
theorem PosSemidef.l2_opNorm_pow_le_re_trace_pow {B : Matrix n n 𝕜}
    (hB : B.PosSemidef) (k : ℕ) (hn : k = 0 → Nonempty n) :
    ‖B‖ ^ k ≤ RCLike.re (B ^ k).trace := by
  rcases isEmpty_or_nonempty n with hne | hne
  · have hk : k ≠ 0 := fun hk ↦ (hn hk).elim isEmptyElim
    simp [Subsingleton.elim B 0, zero_pow hk]
  obtain ⟨j, hj⟩ := Pi.exists_norm_apply_eq_norm hB.isHermitian.eigenvalues
  rw [hB.isHermitian.l2_opNorm_eq_norm_eigenvalues, ← hj,
    Real.norm_of_nonneg (hB.eigenvalues_nonneg j), hB.isHermitian.trace_pow_eq_sum_eigenvalues_pow,
    map_sum]
  simp_rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (hB.eigenvalues_nonneg i) _)
    (Finset.mem_univ j)

/-- The square of the Euclidean operator norm of a rectangular matrix is the largest
eigenvalue of its source Gram matrix, enumerated in decreasing order. -/
theorem l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self [Nonempty n]
    (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀
      ⟨0, Fintype.card_pos⟩ := by
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self]
  exact (posSemidef_conjTranspose_mul_self A).l2_opNorm_eq_eigenvalues₀_zero

/-- The squared Euclidean operator norm is the greatest point of the real spectrum of
the source Gram matrix. Nonemptiness of the source excludes the empty spectrum. -/
theorem isGreatest_spectrum_conjTranspose_mul_self [Nonempty n] (A : Matrix m n 𝕜) :
    IsGreatest (spectrum ℝ (Aᴴ * A)) (‖A‖ ^ 2) := by
  let hG := isHermitian_conjTranspose_mul_self A
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self,
    hG.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e ⟨0, Fintype.card_pos⟩, ?_⟩, ?_⟩
  · simp [IsHermitian.eigenvalues, e]
  · rintro _ ⟨i, rfl⟩
    exact hG.eigenvalues₀_antitone (Fin.zero_le (e.symm i))

/-- The largest real Gram eigenvalue is attained by a unit vector on which `A` attains
its Euclidean operator norm. The statement also applies to the zero matrix. -/
theorem exists_unit_eigenvector_conjTranspose_mul_self [Nonempty n]
    (A : Matrix m n 𝕜) :
    ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧
      (Aᴴ * A).toEuclideanLin v = ((‖A‖ ^ 2 : ℝ) : 𝕜) • v ∧
      ‖A.toEuclideanLin v‖ = ‖A‖ := by
  classical
  let hG := isHermitian_conjTranspose_mul_self A
  obtain ⟨i, hi⟩ := hG.spectrum_real_eq_range_eigenvalues ▸
    (A.isGreatest_spectrum_conjTranspose_mul_self).1
  let v := hG.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one i
  have heig : (Aᴴ * A).toEuclideanLin v = ((‖A‖ ^ 2 : ℝ) : 𝕜) • v := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul, hi,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), v] using hG.mulVec_eigenvectorBasis i
  refine ⟨v, hv, heig, ?_⟩
  have hinner : ⟪A.toEuclideanLin v, A.toEuclideanLin v⟫_𝕜 =
      ⟪v, (Aᴴ * A).toEuclideanLin v⟫_𝕜 := by
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      A.inner_toEuclideanLin_toEuclideanLin 1 v
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, hv] at hinner
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 = ‖A‖ ^ 2 := by
    have hcast : ((‖A.toEuclideanLin v‖ ^ 2 : ℝ) : 𝕜) = ((‖A‖ ^ 2 : ℝ) : 𝕜) := by
      simpa using hinner
    exact_mod_cast hcast
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The absolute value of each ordered Hermitian eigenvalue is bounded by the Euclidean
operator norm. -/
theorem IsHermitian.norm_eigenvalues₀_le_l2_opNorm {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (j : Fin (Fintype.card n)) : ‖hA.eigenvalues₀ j‖ ≤ ‖A‖ := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  simpa only [hA.eigenvalues_apply_equivOfCardEq] using
    norm_le_pi_norm hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j)

/-- The largest eigenvalue of a Hermitian matrix is bounded in absolute value by the Euclidean
operator norm. On an empty index type both sides are `0`. -/
theorem IsHermitian.abs_iSup_eigenvalues_le_l2_opNorm {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : |⨆ i, hA.eigenvalues i| ≤ ‖A‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Real.iSup_of_isEmpty, abs_zero]
    exact norm_nonneg _
  obtain ⟨i, hi⟩ := Finite.ciSup_mem hA.eigenvalues
  rw [← hi, ← Real.norm_eq_abs, hA.l2_opNorm_eq_norm_eigenvalues]
  exact norm_le_pi_norm _ i

/-- A positive-semidefinite matrix has Euclidean operator norm at most `c ≥ 0` exactly when
`c • 1 - B` is positive semidefinite, that is `B ≤ c • 1` in the Loewner order. -/
theorem PosSemidef.l2_opNorm_le_iff {B : Matrix n n 𝕜} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ‖B‖ ≤ c ↔ (c • (1 : Matrix n n 𝕜) - B).PosSemidef := by
  rw [hB.isHermitian.posSemidef_smul_one_sub_iff, hB.isHermitian.l2_opNorm_eq_norm_eigenvalues,
    pi_norm_le_iff_of_nonneg hc]
  simp only [Real.norm_of_nonneg (hB.eigenvalues_nonneg _)]
  rw [(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).surjective.forall]
  simp only [IsHermitian.eigenvalues_apply_equivOfCardEq]

/-- On a nonempty carrier, the Euclidean operator norm of a Hermitian matrix is the larger of the
absolute values of its largest and smallest eigenvalues. -/
theorem IsHermitian.l2_opNorm_eq_max_abs_eigenvalues₀ [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    ‖A‖ = max |hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩|
      |hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_one_lt Fintype.card_ne_zero⟩| := by
  refine le_antisymm ?_ (max_le (hA.norm_eigenvalues₀_le_l2_opNorm _)
    (hA.norm_eigenvalues₀_le_l2_opNorm _))
  rw [hA.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [← hA.eigenvalues₀_equivOfCardEq_symm, Real.norm_eq_abs, max_comm]
  exact abs_le_max_abs_abs
    (hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt (Fin.isLt _))))
    (hA.eigenvalues₀_antitone (Fin.zero_le _))

/-- For a Hermitian matrix, the `2*k`-th power of the Euclidean operator norm is bounded by the
real trace of its `2*k`-th power. The dimension must be nonempty only for `k = 0`, where the
power of the norm is `1` and the trace is the dimension. -/
theorem IsHermitian.l2_opNorm_pow_two_mul_le_re_trace_pow_two_mul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (k : ℕ) (hn : k = 0 → Nonempty n) :
    ‖A‖ ^ (2 * k) ≤ RCLike.re (A ^ (2 * k)).trace := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues, hA.trace_pow_eq_sum_eigenvalues_pow]
  simp only [map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rcases eq_or_ne k 0 with rfl | hk
  · have := hn rfl
    simpa using (Nat.one_le_cast.mpr Fintype.card_pos : (1 : ℝ) ≤ Fintype.card n)
  · simpa only [Real.norm_eq_abs, pow_abs_two_mul] using
      Pi.norm_pow_le_sum_norm_pow hA.eigenvalues (mul_ne_zero two_ne_zero hk)

/-- A Hermitian matrix `A` with Euclidean operator norm at least `t > 0` has an eigenvalue at
least `t`, or `-A` has one: the operator norm of `A` is the largest absolute value of an
eigenvalue. -/
theorem IsHermitian.exists_le_mem_spectrum_or_of_le_norm {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {t : ℝ} (ht : 0 < t) (h : t ≤ ‖A‖) :
    (∃ x ∈ spectrum ℝ A, t ≤ x) ∨ ∃ x ∈ spectrum ℝ (-A), t ≤ x := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues] at h
  obtain ⟨i, hi⟩ : ∃ i, t ≤ ‖hA.eigenvalues i‖ := by
    by_contra hcon
    push Not at hcon
    exact h.not_gt ((pi_norm_lt_iff ht).2 hcon)
  have hmem : hA.eigenvalues i ∈ spectrum ℝ A :=
    hA.spectrum_real_eq_range_eigenvalues ▸ Set.mem_range_self i
  rcases le_abs.1 (Real.norm_eq_abs _ ▸ hi) with h1 | h1
  · exact Or.inl ⟨_, hmem, h1⟩
  · exact Or.inr ⟨_, by rw [← spectrum.neg_eq]; exact Set.neg_mem_neg.2 hmem, h1⟩

open scoped MatrixOrder in
/-- For a positive semidefinite matrix `z`, `‖z - 1‖ ≤ ‖z * z - 1‖` in the `ℓ²` operator norm.
This is `IsSelfAdjoint.norm_sub_one_le_norm_mul_self_sub_one` for the matrix functional
calculus. -/
theorem PosSemidef.l2_opNorm_sub_one_le_norm_mul_self_sub_one {z : Matrix n n 𝕜}
    (hz : z.PosSemidef) : ‖z - 1‖ ≤ ‖z * z - 1‖ := by
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have := Matrix.instNonnegSpectrumClass (n := n) (𝕜 := 𝕜)
  exact hz.isHermitian.isSelfAdjoint.norm_sub_one_le_norm_mul_self_sub_one
    fun _ hx ↦ spectrum_nonneg_of_nonneg hz.nonneg hx

namespace IsHermitian

variable {T : Matrix n n ℝ}

/-- Termwise bound for the bilinear expansion off the `i₀`-th eigendirection:
`|∑_j μ_j c_j(x) c_j(y)| ≤ β ∑_{j ≠ i₀} |c_j(x)| |c_j(y)|`. -/
private theorem abs_sum_eigenvalues_mul_repr_le (hT : T.IsHermitian) (i0 : n)
    {β : ℝ} (hβ : ∀ j, j ≠ i0 → |hT.eigenvalues j| ≤ β)
    {x y : n → ℝ}
    (hx : hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0 = 0) :
    |∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)| ≤
      β * ∑ j ∈ Finset.univ.erase i0,
        (|hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| *
          |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|) := by
  have hterm : ∀ j ∈ Finset.univ.erase i0,
      |hT.eigenvalues j * (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
        hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)| ≤
        β * (|hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| *
          |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|) := by
    intro j hj
    have hj' : j ≠ i0 := Finset.ne_of_mem_erase hj
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hβ j hj')
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsum0 : (∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)) =
      ∑ j ∈ Finset.univ.erase i0, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hx]
    simp
  rw [hsum0, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  exact Finset.sum_le_sum hterm

/-- **Squared bilinear spectral bound.** If `|μ_j| ≤ β` for every `j ≠ i₀` and
`x` is orthogonal to the `i₀`-th basis vector, then
`(x ⬝ T y)² ≤ β² ‖x‖² ‖y‖²` for every `y`. -/
theorem sq_dotProduct_mulVec_le_of_orthogonal (hT : T.IsHermitian) (i0 : n)
    {β : ℝ} (hβ : ∀ j, j ≠ i0 → |hT.eigenvalues j| ≤ β)
    {x y : n → ℝ}
    (hx : hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0 = 0) :
    (x ⬝ᵥ (T *ᵥ y)) ^ 2 ≤ β ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [hT.dotProduct_mulVec_eq_sum x y]
  have habs := hT.abs_sum_eigenvalues_mul_repr_le (y := y) i0 hβ hx
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i0)
    (fun j ↦ |hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j|)
    (fun j ↦ |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|)
  have hx' : (∑ j ∈ Finset.univ.erase i0,
        |hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| ^ 2) = ‖WithLp.toLp 2 x‖ ^ 2 := by
    have hx'' := hT.eigenvectorBasis.sum_erase_norm_repr_sq_eq (WithLp.toLp 2 x) i0
    simp only [Real.norm_eq_abs] at hx''
    rw [hx'', hx]
    simp
  have hy' : (∑ j ∈ Finset.univ.erase i0,
        |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j| ^ 2) ≤ ‖WithLp.toLp 2 y‖ ^ 2 := by
    have hy'' := hT.eigenvectorBasis.sum_erase_norm_repr_sq_eq (WithLp.toLp 2 y) i0
    simp only [Real.norm_eq_abs] at hy''
    rw [hy'']
    exact sub_le_self _ (sq_nonneg _)
  rw [hx'] at hcs
  have hcs' := hcs.trans (mul_le_mul_of_nonneg_left hy' (sq_nonneg _))
  have h1 : (∑ j, hT.eigenvalues j *
        (hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
          hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j)) ^ 2 ≤
      (β * ∑ j ∈ Finset.univ.erase i0,
        (|hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j| *
          |hT.eigenvectorBasis.repr (WithLp.toLp 2 y) j|)) ^ 2 :=
    sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
  refine le_trans h1 ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs' (sq_nonneg β)

/-- **Bilinear spectral bound (expander mixing step).** If `|μ_j| ≤ β` for
every `j ≠ i₀` and `x` is orthogonal to the `i₀`-th basis vector,
then `|x ⬝ T y| ≤ β ‖x‖ ‖y‖` for every `y`. -/
theorem abs_dotProduct_mulVec_le_of_orthogonal (hT : T.IsHermitian) (i0 : n)
    {β : ℝ} (hβ : ∀ j, j ≠ i0 → |hT.eigenvalues j| ≤ β)
    {x y : n → ℝ}
    (hx : hT.eigenvectorBasis.repr (WithLp.toLp 2 x) i0 = 0) :
    |x ⬝ᵥ (T *ᵥ y)| ≤ β * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have h := hT.sq_dotProduct_mulVec_le_of_orthogonal (y := y) i0 hβ hx
  by_cases hβ0 : 0 ≤ β
  · exact abs_le_of_sq_le_sq (by simpa only [mul_pow] using h) (by positivity)
  · -- With `β < 0`, `hβ` leaves no index other than `i₀`, so `x` vanishes.
    push Not at hβ0
    have hrepr : ∀ j, hT.eigenvectorBasis.repr (WithLp.toLp 2 x) j = 0 := by
      intro j
      by_cases hj : j = i0
      · rw [hj]; exact hx
      · exact absurd (hβ j hj) (not_le.mpr (lt_of_lt_of_le hβ0 (abs_nonneg _)))
    have hnorm : ‖WithLp.toLp 2 x‖ = 0 := by
      rw [← LinearIsometryEquiv.norm_map hT.eigenvectorBasis.repr (WithLp.toLp 2 x)]
      have h0 : hT.eigenvectorBasis.repr (WithLp.toLp 2 x) = 0 := by
        ext j
        exact hrepr j
      rw [h0, norm_zero]
    have hdot : x ⬝ᵥ (T *ᵥ y) = 0 := by
      rw [hT.dotProduct_mulVec_eq_sum x y]
      simp [hrepr]
    rw [hdot, hnorm]
    simp

end IsHermitian

end Matrix
