/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.HessenbergQRStep
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.WilkinsonShift
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Convergence of the QR algorithm with Wilkinson's shift

The QR algorithm for a Hermitian tridiagonal matrix, shifted at every step by Wilkinson's shift
(`TauCeti.wilkinsonShift`) of the trailing `2 × 2` block of the current iterate, always converges:
the last subdiagonal entry of the iterates tends to `0`.

Let `b` be the last subdiagonal entry of an iterate and `b'` the one before it. If `r` is the last
diagonal entry of the triangular factor of the step, then `|r|² ≤ |b b'| / √2` and `|r|² ≤ 2 |b|²`,
and the entries `b₁`, `b₁'` of the next iterate satisfy `|b₁| ≤ |r|` and `|b₁ b₁'| ≤ |r b|`. So
`b² b'` decreases in absolute value at least by the factor `√2` at each step, and it bounds
`|b₁|³`. No shift needs to be excluded: at a shift that is an eigenvalue the step deflates, and the
last subdiagonal entry is `0` from then on.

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

/-- The last row of the triangular factor in terms of the last column of the unitary factor. -/
private theorem sum_star_mul_sub_apply (hQ : Q ∈ unitaryGroup ι 𝕜)
    (hQR : T - (w : 𝕜) • 1 = Q * R) (j : ι) :
    ∑ i, star (Q i n) * (T - (w : 𝕜) • 1) i j = R n j := by
  have h : Qᴴ * (T - (w : 𝕜) • 1) = R := by
    rw [hQR, ← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hQ,
      Matrix.one_mul]
  simpa only [Matrix.mul_apply, conjTranspose_apply] using congr_fun₂ h n j

/-- The last diagonal entry of the triangular factor. -/
private theorem apply_last_eq (hmn : m ≠ n) (hT : T.IsHermitian)
    (hTn : ∀ j, j ≠ m → j ≠ n → T n j = 0) (hQ : Q ∈ unitaryGroup ι 𝕜)
    (hQR : T - (w : 𝕜) • 1 = Q * R) :
    R n n = star (Q m n) * star (T n m) + star (Q n n) * (T n n - w) := by
  rw [← sum_star_mul_sub_apply hQ hQR, Fintype.sum_eq_add m n hmn fun i hi ↦ ?_]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hmn, one_apply_eq, hT.apply,
      smul_eq_mul, mul_zero, mul_one, sub_zero]
  · rw [Matrix.sub_apply, ← hT.apply, hTn i hi.1 hi.2]
    simp [hi.2]

/-- The equation of the last but one row, multiplied by the distance of the shift to the last
diagonal entry. -/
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
  have h := sum_star_mul_sub_apply (n := n) hQ hQR m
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
  rw [apply_last_eq hmn hT hTn hQ hQR]
  linear_combination ((w : 𝕜) - T n n) * h + star (Q m n) * hw'

/-- The last row of the next iterate off the diagonal. -/
private theorem step_apply_last (hRn : ∀ j, j ≠ n → R n j = 0) {j : ι} (hj : j ≠ n) :
    (R * Q + (w : 𝕜) • 1) n j = R n n * Q n j := by
  rw [Matrix.add_apply, Matrix.mul_apply,
    Fintype.sum_eq_single n fun i hi ↦ by rw [hRn i hi, zero_mul]]
  simp [hj.symm]

/-- The product of the last subdiagonal entry of the next iterate with an earlier entry of the row
above it. -/
private theorem step_apply_last_mul (hTn : ∀ j, j ≠ m → j ≠ n → T n j = 0)
    (hRn : ∀ j, j ≠ n → R n j = 0) (hQR : T - (w : 𝕜) • 1 = Q * R)
    (hSn : ∀ j, j ≠ m → j ≠ n → (R * Q + (w : 𝕜) • 1) n j = 0) {j : ι} (hjm : j ≠ m)
    (hjn : j ≠ n) :
    (R * Q + (w : 𝕜) • 1) n m * (R * Q + (w : 𝕜) • 1) m j = R n n * (T n m * Q m j) := by
  set S := R * Q + (w : 𝕜) • 1 with hS
  have hr {i : ι} (hi : i ≠ n) : R n n * Q n i = S n i := (step_apply_last hRn hi).symm
  rcases eq_or_ne m n with rfl | hmn
  · rw [mul_left_comm, hr hjn, hSn j hjm hjn, mul_zero, mul_zero]
  have hQS : Q * S = T * Q := by
    rw [hS, Matrix.mul_add, ← Matrix.mul_assoc, ← hQR, Matrix.sub_mul]
    simp
  have h := congr_fun₂ hQS n j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_add (f := fun i ↦ T n i * Q i j) m n hmn
    fun i hi ↦ by rw [hTn i hi.1 hi.2, zero_mul]] at h
  have h' := congrArg (R n n * ·) h
  simp only [Finset.mul_sum] at h'
  rw [Fintype.sum_eq_add m n hmn fun i hi ↦ by
    rw [← mul_assoc, hr hi.2, hSn i hi.1 hi.2, zero_mul], hSn j hjm hjn] at h'
  linear_combination h' - S m j * hr hmn + T n n * hr hjn + T n n * hSn j hjm hjn

/-- The two bounds for the square `P` of the last diagonal entry of the triangular factor. -/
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
  · rw [apply_last_eq hmn hT hTn hQ hQR]
    calc _ ≤ (‖T n m‖ * ‖Q m n‖ + |RCLike.re (T n n) - w| * ‖Q n n‖) ^ 2 := by
          gcongr
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, norm_mul, norm_star, norm_star, norm_star, hnorm, mul_comm ‖Q m n‖,
            mul_comm ‖Q n n‖]
      _ ≤ _ := by
          rw [← sq_abs (RCLike.re (T n n) - w)]
          nlinarith [sq_nonneg (‖T n m‖ * ‖Q n n‖ - |RCLike.re (T n n) - w| * ‖Q m n‖)]

/-- One step with Wilkinson's shift: with `b` the last subdiagonal entry and `e²` the squared norm
of the rest of the row above it, `b⁴ e²` is at least halved and bounds `|b₁|⁶` for the next last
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
    rw [step_apply_last hRn hmn, norm_mul]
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
          rw [← mul_pow, ← norm_mul, step_apply_last_mul hTn hRn hQR hSn hjm hjn, norm_mul,
            norm_mul, mul_pow, mul_pow, mul_assoc]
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
  have hlim : Tendsto (fun i ↦ (‖B (i + 1) (Fin.last (n + 1)) (Fin.last n).castSucc‖ ^ 2) ^ 3)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun i ↦ (hstep i).1.trans (hG i)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (G 0)
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
  refine (hlim.rpow_const_nhds_zero (p := ((6 : ℕ) : ℝ)⁻¹) (by positivity)).congr fun i ↦ ?_
  rw [← pow_mul, Real.pow_rpow_inv_natCast (norm_nonneg _) (by norm_num)]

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
        rw [hk i, step_apply_last hR hj, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
          (le_antisymm hr (sq_nonneg _))), zero_mul]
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
