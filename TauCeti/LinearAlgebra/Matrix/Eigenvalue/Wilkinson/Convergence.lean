/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.HessenbergQRStep
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.Wilkinson.Shift
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Convergence of the QR algorithm with Wilkinson's shift

The QR algorithm for an unreduced Hermitian tridiagonal matrix, shifted at every step by
Wilkinson's shift (`TauCeti.wilkinsonShift`) of the trailing `2 × 2` block of the current iterate,
has last subdiagonal entry tending to `0`. For reduced Hermitian inputs the same conclusion holds
if the last row of every iterate vanishes before its last two entries.

Let `b` be the last subdiagonal entry of an iterate and `e` the Euclidean norm of the part of
the penultimate row outside the trailing `2 × 2` block. For a tridiagonal iterate, `e` is the
absolute value of the preceding subdiagonal entry, or `0` in order two. If `r` is the last
diagonal entry of the triangular factor of the step, then `|r|² ≤ |b| e / √2` and `|r|² ≤ 2 |b|²`.
The corresponding quantities `b₁` and `e₁` for the next iterate satisfy `|b₁| ≤ |r|` and
`|b₁| e₁ ≤ |r b|`. Thus `|b|² e` decreases by at least a factor of `√2` at each step and bounds
`|b₁|³`. If the current iterate is unreduced and the shift is an eigenvalue, the step deflates
and the last subdiagonal entry remains `0` thereafter.

## Main results

* `TauCeti.IsShiftedQRIteration.tendsto_wilkinson_of_apply_last_eq_zero`: convergence for a
  Hermitian matrix, reduced or not, as long as the last row of every iterate vanishes before its
  last two entries.
* `TauCeti.IsShiftedQRIteration.tendsto_wilkinson_of_isHermitian`: convergence for a Hermitian
  unreduced Hessenberg (hence tridiagonal) matrix over `ℝ` or `ℂ`.
* `TauCeti.IsShiftedQRIteration.tendsto_wilkinson`: **Wilkinson's theorem**, the case of real
  symmetric matrices.

## References

* B. N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM Classics in Applied Mathematics, 1998,
  Lemma 8.9.1, p. 163, and Theorem 8.10.1, p. 166 (for the QL algorithm).
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 5.8, p. 214.
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (6.6.5.8), p. 430.
-/

public section

open Matrix Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### One step -/

section Step

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T Q R : Matrix ι ι 𝕜} {w : ℝ} {m n : ι}

/-- The equation of the last but one row, multiplied by the signed difference between the shift
and the last diagonal entry. -/
private theorem mul_sum_eq_mul_apply_last (hT : T.IsHermitian)
    (hTn : ∀ j, j ≠ m → j ≠ n → T n j = 0) (hQ : Q ∈ unitaryGroup ι 𝕜)
    (hRn : R n m = 0) (hQR : T - (w : 𝕜) • 1 = Q * R)
    (hw : (w - RCLike.re (T m m)) * (w - RCLike.re (T n n)) = ‖T n m‖ ^ 2) :
    ((w : 𝕜) - T n n) * ∑ i ∈ {m, n}ᶜ, star (Q i n) * star (T m i) = T n m * R n n := by
  rcases eq_or_ne m n with rfl | hmn
  · rw [hRn, mul_zero, Finset.sum_eq_zero, mul_zero]
    intro i hi
    have him : i ≠ m := by simpa using hi
    rw [hTn i him him, star_zero, mul_zero]
  have h := sum_star_mul_apply_eq_of_eq_mul (n := n) (Unitary.star_mul_self_of_mem hQ) hQR m
  rw [← Finset.sum_add_sum_compl {m, n}, Finset.sum_pair hmn, hRn] at h
  have hs : ∑ i ∈ ({m, n}ᶜ : Finset ι), star (Q i n) * (T - (w : 𝕜) • 1) i m =
      ∑ i ∈ {m, n}ᶜ, star (Q i n) * star (T m i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≠ m := fun h ↦ by simp [h] at hi
    simp [him, hT.apply]
  have hw' : ((w : 𝕜) - T m m) * (w - T n n) = star (T n m) * T n m := by
    rw [RCLike.star_def, RCLike.conj_mul, ← hT.coe_re_apply_self m, ← hT.coe_re_apply_self n]
    exact_mod_cast hw
  rw [hs] at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, one_apply_ne hmn.symm, smul_eq_mul,
    mul_one, mul_zero, sub_zero] at h
  rw [apply_self_eq_star_mul_add_star_mul_of_sparse_col hmn
    (fun i him hin ↦ by rw [← hT.apply, hTn i him hin, star_zero])
    (Unitary.star_mul_self_of_mem hQ) hQR, ← hT.apply m n]
  linear_combination ((w : 𝕜) - T n n) * h + star (Q m n) * hw'

/-- The two bounds for `P = ‖r‖²`, where `r` is the last diagonal entry of the triangular
factor. -/
private theorem sq_le_and_le_of_bounds {B E P X u v : ℝ} (hP0 : 0 ≤ P) (hE : 0 ≤ E) (hX : 0 ≤ X)
    (huv : u + v = 1) (hXB : X ≤ B) (h1 : B * P ≤ X * (E * u)) (h2 : P ≤ (B + X) * v) :
    P ^ 2 ≤ B * E / 2 ∧ P ≤ 2 * B := by
  have hB : 0 ≤ B := hX.trans hXB
  rcases hP0.eq_or_lt with rfl | hP0
  · rw [zero_pow two_ne_zero]
    exact ⟨by positivity, by positivity⟩
  have hv : 0 < v := pos_of_mul_pos_right (hP0.trans_le h2) (by positivity)
  have hB : 0 < B := by
    refine hB.lt_of_ne' fun h0 ↦ hP0.not_ge ?_
    simpa [h0, le_antisymm (h0 ▸ hXB) hX] using h2
  have hu : 0 < E * u := pos_of_mul_pos_right ((mul_pos hB hP0).trans_le h1) hX
  have hu : 0 < u := pos_of_mul_pos_right hu hE
  refine ⟨le_of_mul_le_mul_left ?_ hB, by nlinarith⟩
  calc B * P ^ 2 = B * P * P := by ring
    _ ≤ X * (E * u) * ((B + X) * v) := by gcongr
    _ ≤ B * (E * u) * ((B + B) * v) := by gcongr
    _ = B * (2 * B * E * (u * v)) := by ring
    _ ≤ B * (2 * B * E * (1 / 4)) := by gcongr; nlinarith [sq_nonneg (u - v)]
    _ = B * (B * E / 2) := by ring

/-- The two bounds for the last diagonal entry of the triangular factor in a step with Wilkinson's
shift. -/
private theorem norm_apply_last_bounds (hT : T.IsHermitian)
    (hTn : ∀ j, j ≠ m → j ≠ n → T n j = 0) (hQ : Q ∈ unitaryGroup ι 𝕜)
    (hRn : R n m = 0) (hQR : T - (w : 𝕜) • 1 = Q * R)
    (hw : w = wilkinsonShift (RCLike.re (T m m)) ‖T n m‖ (RCLike.re (T n n))) :
    (‖R n n‖ ^ 2) ^ 2 ≤ ‖T n m‖ ^ 2 * (∑ j ∈ {m, n}ᶜ, ‖T m j‖ ^ 2) / 2 ∧
      ‖R n n‖ ^ 2 ≤ 2 * ‖T n m‖ ^ 2 := by
  rcases eq_or_ne m n with rfl | hmn
  · rw [hRn, norm_zero, zero_pow two_ne_zero, zero_pow two_ne_zero]
    exact ⟨by positivity, by positivity⟩
  have hX : (RCLike.re (T n n) - w) ^ 2 ≤ ‖T n m‖ ^ 2 := by
    rw [hw]
    exact sq_le_sq.2 (abs_sub_wilkinsonShift_le _ _ _)
  have hnorm : ‖T n n - w‖ = |RCLike.re (T n n) - w| := by
    rw [← RCLike.norm_ofReal (K := 𝕜), RCLike.ofReal_sub, hT.coe_re_apply_self]
  have hcol : ∑ i ∈ {m, n}ᶜ, ‖Q i n‖ ^ 2 + (‖Q m n‖ ^ 2 + ‖Q n n‖ ^ 2) = 1 := by
    rw [← Finset.sum_pair (f := fun i ↦ ‖Q i n‖ ^ 2) hmn, Finset.sum_compl_add_sum]
    simpa using (mem_doublyStochastic_iff_sum.1 (of_norm_sq_mem_doublyStochastic hQ)).2.2 n
  refine sq_le_and_le_of_bounds (by positivity) (by positivity) (sq_nonneg _) hcol hX ?_ ?_
  · have h := congrArg (‖·‖ ^ 2) (mul_sum_eq_mul_apply_last hT hTn hQ hRn hQR
      (hw ▸ (wilkinsonShift_spec _ _ _).1))
    simp only [norm_mul, mul_pow] at h
    rw [← h, norm_sub_rev, hnorm, sq_abs]
    gcongr
    calc ‖∑ i ∈ {m, n}ᶜ, star (Q i n) * star (T m i)‖ ^ 2
        ≤ (∑ i ∈ {m, n}ᶜ, ‖T m i‖ * ‖Q i n‖) ^ 2 := by
          gcongr
          refine norm_sum_le_of_le _ fun i _ ↦ ?_
          rw [norm_mul, norm_star, norm_star, mul_comm]
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · rw [apply_self_eq_star_mul_add_star_mul_of_sparse_col hmn
      (fun i him hin ↦ by rw [← hT.apply, hTn i him hin, star_zero])
      (Unitary.star_mul_self_of_mem hQ) hQR, ← hT.apply m n]
    calc _ ≤ (‖T n m‖ * ‖Q m n‖ + |RCLike.re (T n n) - w| * ‖Q n n‖) ^ 2 := by
          gcongr
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, norm_mul, norm_star, norm_star, norm_star, hnorm, mul_comm ‖Q m n‖,
            mul_comm ‖Q n n‖]
      _ ≤ _ := by
          rw [← sq_abs (RCLike.re (T n n) - w)]
          nlinarith [sq_nonneg (‖T n m‖ * ‖Q n n‖ - |RCLike.re (T n n) - w| * ‖Q m n‖)]

/-- One step with Wilkinson's shift: with `b` the last subdiagonal entry and `e²` the squared norm
of the rest of the row above it, `|b|⁴ e²` is at least halved and bounds `|b₁|⁶` for the next last
subdiagonal entry `b₁`. -/
private theorem step_bounds (hmn : m ≠ n) (hT : T.IsHermitian)
    (hTn : ∀ j, j ≠ m → j ≠ n → T n j = 0) (hQ : Q ∈ unitaryGroup ι 𝕜)
    (hRn : ∀ j, j ≠ n → R n j = 0) (hQR : T - (w : 𝕜) • 1 = Q * R)
    (hw : w = wilkinsonShift (RCLike.re (T m m)) ‖T n m‖ (RCLike.re (T n n))) {S : Matrix ι ι 𝕜}
    (hS : S = R * Q + (w : 𝕜) • 1) (hSn : ∀ j, j ≠ m → j ≠ n → S n j = 0) :
    (‖S n m‖ ^ 2) ^ 3 ≤ (‖T n m‖ ^ 2) ^ 2 * ∑ j ∈ {m, n}ᶜ, ‖T m j‖ ^ 2 ∧
      (‖S n m‖ ^ 2) ^ 2 * ∑ j ∈ {m, n}ᶜ, ‖S m j‖ ^ 2 ≤
        1 / 2 * ((‖T n m‖ ^ 2) ^ 2 * ∑ j ∈ {m, n}ᶜ, ‖T m j‖ ^ 2) := by
  subst hS
  obtain ⟨h1, h2⟩ := norm_apply_last_bounds hT hTn hQ (hRn m hmn) hQR hw
  have hb : ‖(R * Q + (w : 𝕜) • 1) n m‖ ^ 2 ≤ ‖R n n‖ ^ 2 := by
    rw [shiftedQRStep_apply_of_diagonal_row hRn hmn, norm_mul]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hQ _ _)
  have hrow : ∑ j ∈ {m, n}ᶜ, ‖Q m j‖ ^ 2 ≤ 1 := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ?_
    simpa using (mem_doublyStochastic_iff_sum.1 (of_norm_sq_mem_doublyStochastic hQ)).2.1 m
  have he : ‖(R * Q + (w : 𝕜) • 1) n m‖ ^ 2 *
      ∑ j ∈ {m, n}ᶜ, ‖(R * Q + (w : 𝕜) • 1) m j‖ ^ 2 ≤ ‖R n n‖ ^ 2 * ‖T n m‖ ^ 2 := by
    calc _ = ‖R n n‖ ^ 2 * ‖T n m‖ ^ 2 * ∑ j ∈ {m, n}ᶜ, ‖Q m j‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hjm, hjn⟩ : j ≠ m ∧ j ≠ n := by simpa using hj
          rw [← mul_pow, ← norm_mul, shiftedQRStep_apply_mul_of_sparse_row hTn hRn hQR hSn hjm hjn,
            norm_mul, norm_mul, mul_pow, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hrow
  constructor
  · calc _ ≤ (‖R n n‖ ^ 2) ^ 3 := by gcongr
      _ = (‖R n n‖ ^ 2) ^ 2 * ‖R n n‖ ^ 2 := pow_succ _ _
      _ ≤ _ * (2 * ‖T n m‖ ^ 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  · rw [sq (‖(R * Q + (w : 𝕜) • 1) n m‖ ^ 2), mul_assoc]
    calc _ ≤ ‖R n n‖ ^ 2 * (‖R n n‖ ^ 2 * ‖T n m‖ ^ 2) := by gcongr
      _ = (‖R n n‖ ^ 2) ^ 2 * ‖T n m‖ ^ 2 := by ring
      _ ≤ ‖T n m‖ ^ 2 * (∑ j ∈ {m, n}ᶜ, ‖T m j‖ ^ 2) / 2 * ‖T n m‖ ^ 2 := by gcongr
      _ = _ := by ring

end Step

/-! ### The iteration -/

namespace IsShiftedQRIteration

variable {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜} {k : ℕ → 𝕜}
  {B Q R : ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) 𝕜}

/-- **Convergence of the QR algorithm with Wilkinson's shift, without irreducibility.** Let `A` be
Hermitian of order at least `2`, and let every step of the shifted QR iteration use Wilkinson's
shift of the trailing `2 × 2` block of the iterate. If the last row of every iterate vanishes
before its last two entries, as it does when all iterates are upper Hessenberg, then the last
subdiagonal entry of the iterates tends to `0`. -/
theorem tendsto_wilkinson_of_apply_last_eq_zero (hA : A.IsHermitian)
    (h : IsShiftedQRIteration A k B Q R)
    (hk : ∀ i, k i = (wilkinsonShift (RCLike.re (B i (Fin.last n).castSucc (Fin.last n).castSucc))
      ‖B i (Fin.last (n + 1)) (Fin.last n).castSucc‖
      (RCLike.re (B i (Fin.last (n + 1)) (Fin.last (n + 1)))) : 𝕜))
    (hB : ∀ i (j : Fin n), B i (Fin.last (n + 1)) j.castSucc.castSucc = 0) :
    Tendsto (fun i ↦ B i (Fin.last (n + 1)) (Fin.last n).castSucc) atTop (𝓝 0) := by
  have hrow (i : ℕ) (j : Fin (n + 2)) (hjm : j ≠ (Fin.last n).castSucc)
      (hjn : j ≠ Fin.last (n + 1)) : B i (Fin.last (n + 1)) j = 0 := by
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hjn
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun hj ↦ hjm (hj ▸ rfl)
    exact hB i j
  let G (i : ℕ) : ℝ := (‖B i (Fin.last (n + 1)) (Fin.last n).castSucc‖ ^ 2) ^ 2 *
    ∑ j ∈ {(Fin.last n).castSucc, Fin.last (n + 1)}ᶜ, ‖B i (Fin.last n).castSucc j‖ ^ 2
  have hstep (i : ℕ) : (‖B (i + 1) (Fin.last (n + 1)) (Fin.last n).castSucc‖ ^ 2) ^ 3 ≤ G i ∧
      G (i + 1) ≤ 1 / 2 * G i :=
    step_bounds (Fin.castSucc_ne_last _) (h.isHermitian hA i) (hrow i) (h.mem_unitary i)
      (fun j hj ↦ h.isUpperTriangular i (Fin.lt_last_iff_ne_last.2 hj))
      (hk i ▸ h.sub_smul_one_eq_mul i) rfl (hk i ▸ h.succ i) (hrow (i + 1))
  have hG (i : ℕ) : G i ≤ (1 / 2) ^ i * G 0 := le_geom (by norm_num) i fun j _ ↦ (hstep j).2
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_dist_pow_le_of_tendsto_zero (n := 2 * 3)
    (g := fun i ↦ (1 / 2) ^ i * G 0) (Eventually.of_forall fun i ↦ ?_) ?_
  · rw [dist_zero_right, pow_mul]
    exact (hstep i).1.trans (hG i)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (G 0)

/-- **Wilkinson's theorem for Hermitian matrices.** Let `A` be a Hermitian unreduced upper
Hessenberg (hence tridiagonal) matrix of order at least `2` over `ℝ` or `ℂ`. If every step of the
shifted QR iteration uses Wilkinson's shift of the trailing `2 × 2` block of the iterate, then the
last subdiagonal entry of the iterates tends to `0`. -/
theorem tendsto_wilkinson_of_isHermitian (hA : A.IsHermitian) (hU : A.IsUnreducedHessenberg)
    (h : IsShiftedQRIteration A k B Q R)
    (hk : ∀ i, k i = (wilkinsonShift (RCLike.re (B i (Fin.last n).castSucc (Fin.last n).castSucc))
      ‖B i (Fin.last (n + 1)) (Fin.last n).castSucc‖
      (RCLike.re (B i (Fin.last (n + 1)) (Fin.last (n + 1)))) : 𝕜)) :
    Tendsto (fun i ↦ B i (Fin.last (n + 1)) (Fin.last n).castSucc) atTop (𝓝 0) := by
  -- Every iterate is unreduced, until a step deflates; then the last row stays diagonal.
  have hshape (i : ℕ) : (B i).IsUnreducedHessenberg ∨
      ∀ j, j ≠ Fin.last (n + 1) → B i (Fin.last (n + 1)) j = 0 := by
    induction i with
    | zero => exact .inl (h.zero ▸ hU)
    | succ i ih =>
      rw [h.succ]
      rcases ih with hi | hi
      · by_cases hdet : (B i - k i • 1).det = 0
        · refine .inr fun j hj ↦ ?_
          rw [hi.shiftedQRStep_apply_last_of_det_eq_zero (k i)
            (UnitaryGroup.det_isUnit ⟨Q i, h.mem_unitary i⟩).ne_zero (h.isUpperTriangular i)
            (h.sub_smul_one_eq_mul i) hdet, Pi.single_eq_of_ne hj]
        · exact .inl (hi.shiftedQRStep (k i) (h.isUpperTriangular i) (h.sub_smul_one_eq_mul i) hdet)
      · have hR (j) (hj : j ≠ Fin.last (n + 1)) : R i (Fin.last (n + 1)) j = 0 :=
          h.isUpperTriangular i (Fin.lt_last_iff_ne_last.2 hj)
        have hr := (norm_apply_last_bounds (h.isHermitian hA i) (fun j _ hj ↦ hi j hj)
          (h.mem_unitary i) (hR _ (Fin.castSucc_ne_last (Fin.last n)))
          (hk i ▸ h.sub_smul_one_eq_mul i) rfl).2
        rw [hi _ (Fin.castSucc_ne_last _), norm_zero, zero_pow two_ne_zero, mul_zero] at hr
        refine .inr fun j hj ↦ ?_
        rw [hk i, shiftedQRStep_apply_of_diagonal_row hR hj,
          norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hr (sq_nonneg _))),
          zero_mul]
  refine h.tendsto_wilkinson_of_apply_last_eq_zero hA hk fun i j ↦ ?_
  rcases hshape i with hi | hi
  · exact isUpperHessenberg_fin_iff.1 hi.isUpperHessenberg _ _ (by simp)
  · exact hi _ (Fin.castSucc_ne_last _)

/-- **Wilkinson's theorem.** Let `A` be a real symmetric unreduced upper Hessenberg (hence
tridiagonal) matrix of order at least `2`. If every step of the shifted QR iteration uses
Wilkinson's shift of the trailing `2 × 2` block of the iterate, then the last subdiagonal entry of
the iterates tends to `0`. -/
theorem tendsto_wilkinson {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hA : A.IsSymm)
    (hU : A.IsUnreducedHessenberg) {k : ℕ → ℝ} {B Q R : ℕ → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (h : IsShiftedQRIteration A k B Q R)
    (hk : ∀ i, k i = wilkinsonShift (B i (Fin.last n).castSucc (Fin.last n).castSucc)
      (B i (Fin.last (n + 1)) (Fin.last n).castSucc) (B i (Fin.last (n + 1)) (Fin.last (n + 1)))) :
    Tendsto (fun i ↦ B i (Fin.last (n + 1)) (Fin.last n).castSucc) atTop (𝓝 0) :=
  h.tendsto_wilkinson_of_isHermitian (isHermitian_iff_isSymm.2 hA) hU fun i ↦ by
    simpa using hk i

end IsShiftedQRIteration

end TauCeti
