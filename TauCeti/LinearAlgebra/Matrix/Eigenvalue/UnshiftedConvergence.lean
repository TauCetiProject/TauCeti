/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.QRIteration
public import TauCeti.LinearAlgebra.Matrix.LU
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.Matrix.QR
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Triangular.Factor

/-!
# Convergence of the unshifted QR algorithm

Let `A = X * D * X⁻¹` over `ℝ` or `ℂ` with `D = diagonal d` and `|d 0| > |d 1| > ⋯`, and suppose
that `X⁻¹ = L * Y` has an LU factorization, equivalently that the proper leading principal minors
of `X⁻¹` do not vanish. Let `X = U * T` be a QR factorization. This file proves that every QR
iteration `B k = Q k * R k`, `B (k + 1) = R k * Q k` started at `A` converges up to phases to the
Schur form `Uᴴ * A * U = T * D * T⁻¹` of `A`; in particular the diagonal of `B k` tends to the
eigenvalues in order of decreasing modulus, and the entries below the diagonal tend to `0`.

The smallest eigenvalue may be `0`. The hypothesis on `X⁻¹` fixes the order in which the
eigenvalues appear: the upper triangular matrix `A = !![-2, 1; 0, 3]` is a fixed point of the
iteration with `Q k = 1`, and its diagonal is not in the order of decreasing modulus.

The argument compares two factorizations of `A ^ k`. On the one hand `A ^ k = P k * V k` with `P k`
the accumulated unitary factor and `V k` upper triangular
(`TauCeti.IsQRIteration.pow_eq_accumulatedQ_mul_accumulatedR`). On the other hand
`A ^ k = X * D ^ k * L * Y = X * M k * D ^ k * Y`, where `M k → 1` because `L` is lower
unitriangular and the moduli decrease. Hence `P k` is a unitary factor of `X * M k → U * T`, and
the QR factorization is continuous up to phases (`TauCeti.exists_phase_tendsto_of_tendsto_mul`).

## Main results

* `Matrix.diagonalPowConj`: the matrices `M k`, given by their entries
  (`Matrix.diagonalPowConj_apply`). If no entry of `d` vanishes, `M k = D ^ k * L * (D ^ k)⁻¹`
  (`Matrix.diagonalPowConj_eq_mul_mul_inv`).
* `Matrix.IsLowerTriangular.diagonal_pow_mul_eq_diagonalPowConj_mul`,
  `Matrix.IsLowerTriangular.tendsto_diagonalPowConj`: for `L` lower triangular and `d` with no
  vanishing entry except possibly the last, `D ^ k * L = M k * D ^ k`; if moreover the moduli of
  the entries of `d` decrease strictly, `M k` tends to the diagonal part of `L`.
* `Matrix.IsLowerTriangular.norm_diagonalPowConj_sub_diagonal_diag_le`: if `‖d i‖ ≤ c * ‖d j‖`
  for `j < i`, then `M k` is within `card n * ‖L‖ * c ^ k` of the diagonal part of `L` in the
  spectral norm.
* `TauCeti.IsQRIteration.isUpperTriangular_conjTranspose_accumulatedQ_mul`: `(P k)ᴴ * (X * M k)` is
  upper triangular, so `P k` is a unitary factor in a QR factorization of `X * M k`. This step is
  algebraic and holds over any commutative star domain, with no ordering of the entries of `d`.
* `TauCeti.IsQRIteration.exists_tendsto_accumulatedQ_mul_diagonal`: the accumulated unitary
  factors converge to `U` up to phases.
* `TauCeti.IsQRIteration.exists_tendsto_conjTranspose_mul`: up to phases, `Q k → 1` and both `R k`
  and `B k` tend to `T * D * T⁻¹`.
* `TauCeti.IsQRIteration.tendsto_diag_and_tendsto_below`: `B k i i → d i`, and `B k i j → 0` for
  `j < i`.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorem (6.6.4.12), pp. 421–423.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 4.8, p. 158.
-/

public section

open Matrix Filter Topology

namespace Matrix

variable {n K : Type*}

section DecidableEq

variable [DecidableEq n]

/-- The matrix with the diagonal of `L` and the entries `(d i / d j) ^ k * L i j` off the diagonal.
For `D = diagonal d` nonsingular it is `D ^ k * L * (D ^ k)⁻¹`; see
`Matrix.diagonalPowConj_eq_mul_mul_inv`. If `L` is lower triangular, then it
satisfies `D ^ k * L = diagonalPowConj d L k * D ^ k` even when the last entry of `d` is `0`; see
`Matrix.IsLowerTriangular.diagonal_pow_mul_eq_diagonalPowConj_mul`. -/
def diagonalPowConj [Field K] (d : n → K) (L : Matrix n n K) (k : ℕ) : Matrix n n K :=
  of fun i j ↦ if i = j then L i j else (d i / d j) ^ k * L i j

theorem diagonalPowConj_apply [Field K] (d : n → K) (L : Matrix n n K) (k : ℕ) (i j : n) :
    diagonalPowConj d L k i j = if i = j then L i j else (d i / d j) ^ k * L i j := by
  rw [diagonalPowConj, of_apply]

@[simp]
theorem diagonalPowConj_apply_self [Field K] (d : n → K) (L : Matrix n n K) (k : ℕ) (i : n) :
    diagonalPowConj d L k i i = L i i := by
  rw [diagonalPowConj_apply, ite_eq_left rfl]

@[simp]
theorem diagonalPowConj_apply_of_ne [Field K] (d : n → K) (L : Matrix n n K) (k : ℕ) {i j : n}
    (hij : i ≠ j) : diagonalPowConj d L k i j = (d i / d j) ^ k * L i j := by
  rw [diagonalPowConj_apply, ite_eq_right hij]

@[simp]
theorem diagonalPowConj_zero [Field K] (d : n → K) (L : Matrix n n K) :
    diagonalPowConj d L 0 = L := by
  ext i j
  simp [diagonalPowConj_apply]

/-- If no entry of `d` vanishes, then `D ^ k * L = diagonalPowConj d L k * D ^ k` for
`D = diagonal d` and every matrix `L`. For `L` lower triangular the last entry of `d` may vanish;
see `Matrix.IsLowerTriangular.diagonal_pow_mul_eq_diagonalPowConj_mul`. -/
theorem diagonal_pow_mul_eq_diagonalPowConj_mul [Fintype n] [Field K] {d : n → K}
    (hd : ∀ i, d i ≠ 0) (L : Matrix n n K) (k : ℕ) :
    diagonal d ^ k * L = diagonalPowConj d L k * diagonal d ^ k := by
  ext i j
  simp only [diagonal_pow, diagonal_mul, mul_diagonal, Pi.pow_apply]
  obtain rfl | hij := eq_or_ne i j
  · rw [diagonalPowConj_apply_self, mul_comm]
  · rw [diagonalPowConj_apply_of_ne d L k hij, div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero k (hd j))]

/-- If no entry of `d` vanishes, then `diagonalPowConj d L k` is the conjugate
`D ^ k * L * (D ^ k)⁻¹` of `L` by the `k`-th power of `D = diagonal d`. -/
theorem diagonalPowConj_eq_mul_mul_inv [Fintype n] [Field K] {d : n → K}
    (hd : ∀ i, d i ≠ 0) (L : Matrix n n K) (k : ℕ) :
    diagonalPowConj d L k = diagonal d ^ k * L * (diagonal d ^ k)⁻¹ := by
  have hdet : IsUnit (diagonal d ^ k).det := by
    rw [det_pow, det_diagonal]
    exact (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)).pow k
  rw [diagonal_pow_mul_eq_diagonalPowConj_mul hd, mul_nonsing_inv_cancel_right _ _ hdet]

end DecidableEq

variable [LinearOrder n]

/-- If `L` is lower triangular and the entries of `d`, except possibly the one at the largest
index, are nonzero, then `D ^ k * L = diagonalPowConj d L k * D ^ k` for `D = diagonal d`. -/
theorem IsLowerTriangular.diagonal_pow_mul_eq_diagonalPowConj_mul [Fintype n] [Field K]
    {L : Matrix n n K} (hL : L.IsLowerTriangular) {d : n → K} (hd : ∀ j, ¬ IsMax j → d j ≠ 0)
    (k : ℕ) :
    diagonal d ^ k * L = diagonalPowConj d L k * diagonal d ^ k := by
  ext i j
  simp only [diagonal_pow, diagonal_mul, mul_diagonal, diagonalPowConj_apply, Pi.pow_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hL (OrderDual.toDual_lt_toDual.mpr hij)]
  · simp [mul_comm]
  · rw [ite_eq_right hij.ne', div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero k (hd j (not_isMax_of_lt hij)))]

/-- If `L` is lower triangular and the moduli of the entries of `d` are strictly decreasing, then
`diagonalPowConj d L k` tends to the diagonal part of `L` as `k → ∞`. -/
theorem IsLowerTriangular.tendsto_diagonalPowConj [NormedField K] {L : Matrix n n K}
    (hL : L.IsLowerTriangular) {d : n → K} (hd : StrictAnti fun i ↦ ‖d i‖) :
    Tendsto (diagonalPowConj d L) atTop (𝓝 (diagonal L.diag)) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  simp only [diagonalPowConj_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij.ne, hL (OrderDual.toDual_lt_toDual.mpr hij)]
  · simp
  · have hlt : ‖d i / d j‖ < 1 := by
      rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt (hd hij))]
      exact hd hij
    simpa [hij.ne'] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const (L i j)

open scoped Matrix.Norms.L2Operator in
/-- If `L` is lower triangular, `c ≥ 0` and `‖d i‖ ≤ c * ‖d j‖` whenever `j < i`, then
`diagonalPowConj d L k` is within `card n * (‖L‖ * c ^ k)` of the diagonal part of `L` in the
spectral norm. -/
theorem IsLowerTriangular.norm_diagonalPowConj_sub_diagonal_diag_le [Fintype n] {𝕜 : Type*}
    [RCLike 𝕜] {L : Matrix n n 𝕜} (hL : L.IsLowerTriangular) {d : n → 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (hdc : ∀ i j, j < i → ‖d i‖ ≤ c * ‖d j‖) (k : ℕ) :
    ‖diagonalPowConj d L k - diagonal L.diag‖ ≤ Fintype.card n * (‖L‖ * c ^ k) := by
  have hentry (i j : n) : ‖(diagonalPowConj d L k - diagonal L.diag) i j‖ ≤ ‖L‖ * c ^ k := by
    rw [Matrix.sub_apply, diagonalPowConj_apply, diagonal_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij.ne, ite_false, hL (OrderDual.toDual_lt_toDual.mpr hij), mul_zero, sub_zero,
        norm_zero]
      positivity
    · simp only [ite_true, diag_apply, sub_self, norm_zero]
      positivity
    · have hq : ‖d i / d j‖ ≤ c := by
        rw [norm_div]
        exact div_le_of_le_mul₀ (norm_nonneg _) hc (hdc i j hij)
      rw [ite_eq_right hij.ne', ite_eq_right hij.ne', sub_zero, norm_mul, norm_pow, mul_comm]
      gcongr
      exact norm_apply_le_l2_opNorm L i j
  calc _ ≤ √(Fintype.card n * Fintype.card n) * (‖L‖ * c ^ k) :=
        (l2_opNorm_le_sqrt_card_mul_norm _).trans
          (by gcongr; exact (norm_le_iff (by positivity)).2 hentry)
    _ = Fintype.card n * (‖L‖ * c ^ k) := by rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]

end Matrix

namespace TauCeti

namespace IsQRIteration

section Algebraic

variable {n α : Type*} [Fintype n] [LinearOrder n] [CommRing α] [IsDomain α] [StarRing α]
  {A : Matrix n n α} {B Q R : ℕ → Matrix n n α}

/-- **The accumulated unitary factor `P k` is a unitary QR factor of `X * M`.** Let
`A = X * D * X⁻¹` with `X` nonsingular and `D = diagonal d`, where the entries of `d`, except
possibly the one at the largest index, are nonzero, and let `X⁻¹ = L * Y` with `Y` upper
triangular. If `D ^ k * L = M * D ^ k`, then `V = (P k)ᴴ * (X * M)`, the matrix with
`P k * V = X * M`, is upper triangular, since `V * (D ^ k * Y)` is the accumulated triangular
factor. Over a field, one such `M` for lower triangular `L` is `Matrix.diagonalPowConj d L k`; see
`Matrix.IsLowerTriangular.diagonal_pow_mul_eq_diagonalPowConj_mul`. -/
theorem isUpperTriangular_conjTranspose_accumulatedQ_mul (h : IsQRIteration A B Q R)
    {d : n → α} (hd : ∀ j, ¬ IsMax j → d j ≠ 0) {X : Matrix n n α} (hX : IsUnit X.det)
    (hA : A = X * diagonal d * X⁻¹) {L Y : Matrix n n α} (hY : Y.IsUpperTriangular)
    (hLY : X⁻¹ = L * Y) {k : ℕ} {M : Matrix n n α}
    (hM : diagonal d ^ k * L = M * diagonal d ^ k) :
    ((accumulatedQ Q k)ᴴ * (X * M)).IsUpperTriangular := by
  have hPP : (accumulatedQ Q k)ᴴ * accumulatedQ Q k = 1 :=
    Unitary.star_mul_self_of_mem (h.accumulatedQ_mem_unitary k)
  have hApow : A ^ k = X * diagonal d ^ k * X⁻¹ := by rw [hA, Matrix.conj_pow hX]
  have hY0 (i : n) : Y i i ≠ 0 := by
    refine hY.det_ne_zero_iff.mp (right_ne_zero_of_mul (a := L.det) ?_) i
    rw [← det_mul, ← hLY]
    exact (isUnit_nonsing_inv_det X hX).ne_zero
  have hDY : (diagonal d ^ k * Y).IsUpperTriangular := by
    rw [diagonal_pow]
    exact (blockTriangular_diagonal _).mul hY
  refine IsUpperTriangular.of_mul_left ?_ hDY fun j hj ↦ ?_
  · have hacc : (accumulatedQ Q k)ᴴ * (X * M) * (diagonal d ^ k * Y) = accumulatedR R k :=
      calc (accumulatedQ Q k)ᴴ * (X * M) * (diagonal d ^ k * Y)
          = (accumulatedQ Q k)ᴴ * (X * (M * diagonal d ^ k) * Y) := by
            simp only [Matrix.mul_assoc]
        _ = (accumulatedQ Q k)ᴴ * A ^ k := by
            rw [← hM, hApow, hLY]
            simp only [Matrix.mul_assoc]
        _ = accumulatedR R k := by
            rw [h.pow_eq_accumulatedQ_mul_accumulatedR, Matrix.mul_mul_of_mul_eq hPP,
              Matrix.one_mul]
    rw [hacc]
    exact h.isUpperTriangular_accumulatedR k
  · rw [diagonal_pow, diagonal_mul]
    exact mul_ne_zero (pow_ne_zero k (hd j hj)) (hY0 j)

end Algebraic

variable {𝕜 : Type*} [RCLike 𝕜]

section LinearOrder

variable {n : Type*} [Fintype n] [LinearOrder n] {A : Matrix n n 𝕜} {B Q R : ℕ → Matrix n n 𝕜}

/-- **The accumulated unitary factors of the QR algorithm converge up to phases.** Let
`A = X * diagonal d * X⁻¹` with entries of `d` of strictly decreasing modulus, let `X⁻¹` have an LU
factorization, and let `X = U * T` with `U` unitary and `T` upper triangular. Then for every QR
iteration started at `A` there are phase matrices `S k` with `P k * S k → U`, where
`P k = Q 0 * ⋯ * Q (k - 1)`. The last entry of `d` may be `0`. -/
theorem exists_tendsto_accumulatedQ_mul_diagonal (h : IsQRIteration A B Q R) {d : n → 𝕜}
    (hd : StrictAnti fun i ↦ ‖d i‖) {X : Matrix n n 𝕜} (hX : X.det ≠ 0)
    (hA : A = X * diagonal d * X⁻¹) {L Y : Matrix n n 𝕜} (hLU : IsLU X⁻¹ L Y)
    {U T : Matrix n n 𝕜} (hU : U ∈ unitary (Matrix n n 𝕜)) (hT : T.IsUpperTriangular)
    (hUT : X = U * T) :
    ∃ s : ℕ → n → 𝕜, (∀ k i, ‖s k i‖ = 1) ∧
      Tendsto (fun k ↦ accumulatedQ Q k * diagonal (s k)) atTop (𝓝 U) := by
  have hM1 : Tendsto (diagonalPowConj d L) atTop (𝓝 1) := by
    have hL1 : L.diag = 1 := funext hLU.left_apply_self
    simpa only [hL1, diagonal_one'] using hLU.isLowerTriangular.tendsto_diagonalPowConj hd
  have hTd : T.det ≠ 0 := by
    rw [hUT, det_mul] at hX
    exact right_ne_zero_of_mul hX
  have hd0 (j : n) (hj : ¬ IsMax j) : d j ≠ 0 := ne_zero_of_strictAnti_norm_of_not_isMax hd hj
  have hlim : Tendsto (fun k ↦ accumulatedQ Q k *
      ((accumulatedQ Q k)ᴴ * (X * diagonalPowConj d L k))) atTop (𝓝 (U * T)) := by
    rw [← hUT]
    have hXM := hM1.const_mul X
    rw [Matrix.mul_one] at hXM
    refine hXM.congr fun k ↦ ?_
    rw [← star_eq_conjTranspose, Matrix.mul_mul_of_mul_eq
      (Unitary.mul_star_self_of_mem (h.accumulatedQ_mem_unitary k)), Matrix.one_mul]
  obtain ⟨s, hs, hsU, -⟩ := exists_phase_tendsto_of_tendsto_mul h.accumulatedQ_mem_unitary
    (fun k ↦ h.isUpperTriangular_conjTranspose_accumulatedQ_mul hd0 (isUnit_iff_ne_zero.mpr hX) hA
      hLU.isUpperTriangular hLU.mul_eq.symm
      (hLU.isLowerTriangular.diagonal_pow_mul_eq_diagonalPowConj_mul hd0 k))
    hU hT hTd hlim
  exact ⟨s, hs, hsU⟩

/-- If the accumulated unitary factors of a QR iteration converge to `U` up to phases,
`P k * S k → U`, then `(S k)ᴴ * Q k * S (k + 1) → 1`, and both `(S (k + 1))ᴴ * R k * S k` and
`(S k)ᴴ * B k * S k` tend to `Uᴴ * A * U`. -/
theorem tendsto_of_tendsto_accumulatedQ_mul_diagonal (h : IsQRIteration A B Q R)
    {s : ℕ → n → 𝕜} (hs : ∀ k i, ‖s k i‖ = 1) {U : Matrix n n 𝕜}
    (hU : Tendsto (fun k ↦ accumulatedQ Q k * diagonal (s k)) atTop (𝓝 U)) :
    Tendsto (fun k ↦ (diagonal (s k))ᴴ * Q k * diagonal (s (k + 1))) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (diagonal (s (k + 1)))ᴴ * R k * diagonal (s k)) atTop
        (𝓝 (Uᴴ * A * U)) ∧
      Tendsto (fun k ↦ (diagonal (s k))ᴴ * B k * diagonal (s k)) atTop
        (𝓝 (Uᴴ * A * U)) := by
  have hSu (k : ℕ) : diagonal (s k) ∈ unitary (Matrix n n 𝕜) :=
    diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦
      TauCeti.RCLike.mem_unitary_iff_norm_eq_one.mpr (hs k i))
  have hPS (k : ℕ) : accumulatedQ Q k * diagonal (s k) ∈ unitary (Matrix n n 𝕜) :=
    mul_mem (h.accumulatedQ_mem_unitary k) (hSu k)
  have hP (k : ℕ) (N : Matrix n n 𝕜) : (accumulatedQ Q k)ᴴ * (accumulatedQ Q k * N) = N := by
    rw [← star_eq_conjTranspose, Matrix.mul_mul_of_mul_eq
      (Unitary.star_mul_self_of_mem (h.accumulatedQ_mem_unitary k)), Matrix.one_mul]
  have hstar := hU.star
  simp only [star_eq_conjTranspose] at hstar
  have hUU : Uᴴ * U = 1 :=
    Unitary.star_mul_self_of_mem (isClosed_unitary.mem_of_tendsto hU (.of_forall hPS))
  have hQ : Tendsto (fun k ↦ (diagonal (s k))ᴴ * Q k * diagonal (s (k + 1))) atTop (𝓝 1) := by
    refine hUU ▸ (hstar.mul (hU.comp (tendsto_add_atTop_nat 1))).congr fun k ↦ ?_
    simp only [Function.comp_apply, accumulatedQ_succ, conjTranspose_mul, Matrix.mul_assoc, hP]
  have hB : Tendsto (fun k ↦ (diagonal (s k))ᴴ * B k * diagonal (s k)) atTop
      (𝓝 (Uᴴ * A * U)) :=
    ((hstar.mul_const A).mul hU).congr fun k ↦ by
      simp only [h.eq_conjTranspose_mul_mul k, conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨hQ, ?_, hB⟩
  -- `R k = (Q k)ᴴ * B k`, so the third limit is a product of the other two
  have hR := hQ.star.mul hB
  simp only [star_eq_conjTranspose, conjTranspose_one, Matrix.one_mul] at hR
  refine hR.congr fun k ↦ ?_
  have hS (N : Matrix n n 𝕜) : diagonal (s k) * ((diagonal (s k))ᴴ * N) = N := by
    rw [← star_eq_conjTranspose, Matrix.mul_mul_of_mul_eq (Unitary.mul_star_self_of_mem (hSu k)),
      Matrix.one_mul]
  have hQQ (N : Matrix n n 𝕜) : (Q k)ᴴ * (Q k * N) = N := by
    rw [← star_eq_conjTranspose, Matrix.mul_mul_of_mul_eq
      (Unitary.star_mul_self_of_mem (h.mem_unitary k)), Matrix.one_mul]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hS, h.eq_mul k,
    hQQ]

end LinearOrder

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜}

/-- **Convergence of the unshifted QR algorithm up to phases.** Let `A = X * D * X⁻¹` with
`D = diagonal d` and `‖d 0‖ > ‖d 1‖ > ⋯`, let the leading principal minors of `X⁻¹` of orders less
than `n` be nonzero, and let `X = U * T` with `U` unitary and `T` upper triangular. Then for every
QR iteration started at `A` there are phase matrices `S k` with `(S k)ᴴ * Q k * S (k + 1) → 1`,
`(S (k + 1))ᴴ * R k * S k → T * D * T⁻¹` and `(S k)ᴴ * B k * S k → T * D * T⁻¹`. The smallest
eigenvalue may be `0`. The limit is a Schur form of `A`: it is upper triangular with diagonal `d`
by `Matrix.IsUpperTriangular.mul_mul_inv` and `Matrix.IsUpperTriangular.diag_mul_mul_inv`. -/
theorem exists_tendsto_conjTranspose_mul (h : IsQRIteration A B Q R) {d : Fin n → 𝕜}
    (hd : StrictAnti fun i ↦ ‖d i‖) {X : Matrix (Fin n) (Fin n) 𝕜} (hX : X.det ≠ 0)
    (hA : A = X * diagonal d * X⁻¹)
    (hminor : ∀ k (hk : k < n), (X⁻¹.leadingBlock k hk.le).det ≠ 0)
    {U T : Matrix (Fin n) (Fin n) 𝕜} (hU : U ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hT : T.IsUpperTriangular) (hUT : X = U * T) :
    ∃ s : ℕ → Fin n → 𝕜, (∀ k i, ‖s k i‖ = 1) ∧
      Tendsto (fun k ↦ (diagonal (s k))ᴴ * Q k * diagonal (s (k + 1))) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (diagonal (s (k + 1)))ᴴ * R k * diagonal (s k)) atTop
        (𝓝 (T * diagonal d * T⁻¹)) ∧
      Tendsto (fun k ↦ (diagonal (s k))ᴴ * B k * diagonal (s k)) atTop
        (𝓝 (T * diagonal d * T⁻¹)) := by
  obtain ⟨L, Y, hLU⟩ := exists_isLU_of_isUnit_det_leadingBlock X⁻¹ fun k hk ↦
    isUnit_iff_ne_zero.mpr (hminor k hk)
  obtain ⟨s, hs, hsU⟩ := h.exists_tendsto_accumulatedQ_mul_diagonal hd hX hA hLU hU hT hUT
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hlim : Uᴴ * A * U = T * diagonal d * T⁻¹ := by
    rw [hA, hUT, Matrix.mul_inv_rev, inv_eq_left_inv hUU]
    simpa only [Matrix.mul_assoc] using
      Matrix.mul_mul_mul_mul_of_mul_eq_one hUU (T * diagonal d * T⁻¹)
  exact ⟨s, hs, hlim ▸ h.tendsto_of_tendsto_accumulatedQ_mul_diagonal hs hsU⟩

/-- **The QR algorithm finds the eigenvalues in order of decreasing modulus.** Let
`A = X * diagonal d * X⁻¹` with `‖d 0‖ > ‖d 1‖ > ⋯`, and let the leading principal minors of `X⁻¹`
of orders less than `n` be nonzero. Then for every QR iteration started at `A` the diagonal
entries `B k i i` tend to `d i` and the entries `B k i j` below the diagonal, `j < i`, tend to `0`.
No phases are needed, and the smallest eigenvalue may be `0`. -/
theorem tendsto_diag_and_tendsto_below (h : IsQRIteration A B Q R) {d : Fin n → 𝕜}
    (hd : StrictAnti fun i ↦ ‖d i‖) {X : Matrix (Fin n) (Fin n) 𝕜} (hX : X.det ≠ 0)
    (hA : A = X * diagonal d * X⁻¹)
    (hminor : ∀ k (hk : k < n), (X⁻¹.leadingBlock k hk.le).det ≠ 0) :
    (∀ i, Tendsto (fun k ↦ B k i i) atTop (𝓝 (d i))) ∧
      ∀ i j, j < i → Tendsto (fun k ↦ B k i j) atTop (𝓝 0) := by
  obtain ⟨U, T, hUT⟩ := exists_isReducedQR X le_rfl
  obtain ⟨s, hs, -, -, hB⟩ := h.exists_tendsto_conjTranspose_mul hd hX hA hminor
    (mem_unitaryGroup_iff'.mpr hUT.conjTranspose_mul_self_eq_one) hUT.isUpperTriangular hUT.eq_mul
  have hTd : IsUnit T.det := by
    rw [hUT.eq_mul, det_mul] at hX
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hX)
  have hentry (i j : Fin n) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hB i) j
  simp only [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply] at hentry
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hi := hentry i i
    rw [← diag_apply (T * _ * _),
      hUT.isUpperTriangular.diag_mul_mul_inv (blockTriangular_diagonal d) hTd, diag_diagonal] at hi
    refine hi.congr fun k ↦ ?_
    rw [mul_right_comm, RCLike.star_def, RCLike.conj_mul, hs]
    simp
  · have hi := (hentry i j).norm
    rw [hUT.isUpperTriangular.mul_mul_inv (blockTriangular_diagonal d) hij, norm_zero] at hi
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [hs] using hi)

end IsQRIteration

end TauCeti
