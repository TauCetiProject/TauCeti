/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.QRIteration
public import TauCeti.LinearAlgebra.Matrix.LU
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.QR
import TauCeti.LinearAlgebra.Matrix.Triangular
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

* `Matrix.IsLowerTriangular.exists_tendsto_one_diagonal_pow_mul`: `D ^ k * L = M k * D ^ k` with
  `M k → 1`, for `L` lower unitriangular.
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

/-- Let `L` be lower triangular with ones on the diagonal, and let the moduli of the entries of `d`
be strictly decreasing. Then `D ^ k * L = M k * D ^ k` for `D = diagonal d` and matrices `M k` that
tend to the identity. For nonsingular `D` these are `M k = D ^ k * L * (D ^ k)⁻¹`; the last entry
of `d` may be `0`. -/
theorem Matrix.IsLowerTriangular.exists_tendsto_one_diagonal_pow_mul {n K : Type*} [Fintype n]
    [LinearOrder n] [NormedField K] {L : Matrix n n K} (hL : L.IsLowerTriangular)
    (hL1 : ∀ i, L i i = 1) {d : n → K} (hd : StrictAnti fun i ↦ ‖d i‖) :
    ∃ M : ℕ → Matrix n n K, (∀ k, diagonal d ^ k * L = M k * diagonal d ^ k) ∧
      Tendsto M atTop (𝓝 1) := by
  have hL0 {i j : n} (hij : i < j) : L i j = 0 := hL (OrderDual.toDual_lt_toDual.mpr hij)
  refine ⟨fun k ↦ of fun i j ↦ if i = j then 1 else (d i / d j) ^ k * L i j, fun k ↦ ?_, ?_⟩
  · ext i j
    simp only [diagonal_pow, diagonal_mul, mul_diagonal, of_apply, Pi.pow_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hL0 hij, hij.ne]
    · simp [hL1]
    · have hj : d j ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hd hij))
      rw [ite_eq_right hij.ne', div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero k hj)]
  · refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, hL0 hij]
    · simp
    · have hlt : ‖d i / d j‖ < 1 := by
        rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt (hd hij))]
        exact hd hij
      simpa [hij.ne'] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const (L i j)

namespace TauCeti

namespace IsQRIteration

variable {𝕜 : Type*} [RCLike 𝕜]

section LinearOrder

variable {n : Type*} [Fintype n] [LinearOrder n] {A : Matrix n n 𝕜} {B Q R : ℕ → Matrix n n 𝕜}

/-- The matrix `V` with `P k * V = X * M` is upper triangular when `D ^ k * L = M * D ^ k`, since
`V * (D ^ k * Y)` is the accumulated triangular factor. -/
private theorem isUpperTriangular_conjTranspose_accumulatedQ_mul (h : IsQRIteration A B Q R)
    {d : n → 𝕜} (hd : StrictAnti fun i ↦ ‖d i‖) {X : Matrix n n 𝕜} (hX : IsUnit X.det)
    (hA : A = X * diagonal d * X⁻¹) {L Y : Matrix n n 𝕜} (hLU : IsLU X⁻¹ L Y) {k : ℕ}
    {M : Matrix n n 𝕜} (hM : diagonal d ^ k * L = M * diagonal d ^ k) :
    ((accumulatedQ Q k)ᴴ * (X * M)).IsUpperTriangular := by
  have hPP : (accumulatedQ Q k)ᴴ * accumulatedQ Q k = 1 :=
    Unitary.star_mul_self_of_mem (h.accumulatedQ_mem_unitary k)
  have hApow : A ^ k = X * diagonal d ^ k * X⁻¹ := by
    let _ := invertibleOfIsUnitDet X hX
    rw [hA, ← invOf_eq_nonsing_inv]
    exact (Units.conj_pow (unitOfInvertible X) (diagonal d) k)
  have hY (i : n) : Y i i ≠ 0 := by
    refine hLU.isUpperTriangular.det_ne_zero_iff.mp (right_ne_zero_of_mul (a := L.det) ?_) i
    rw [← det_mul, hLU.mul_eq]
    exact (isUnit_nonsing_inv_det X hX).ne_zero
  have hDY : (diagonal d ^ k * Y).IsUpperTriangular := by
    rw [diagonal_pow]
    exact (blockTriangular_diagonal _).mul hLU.isUpperTriangular
  refine hDY.of_mul_right (fun j hj ↦ ?_) ?_
  · -- only the entry of `d` at the largest index may vanish
    obtain ⟨i, hi⟩ := not_isMax_iff.1 hj
    rw [diagonal_pow, diagonal_mul]
    exact mul_ne_zero (pow_ne_zero k (norm_pos_iff.1 ((norm_nonneg _).trans_lt (hd hi)))) (hY j)
  · have hacc : (accumulatedQ Q k)ᴴ * (X * M) * (diagonal d ^ k * Y) = accumulatedR R k :=
      calc (accumulatedQ Q k)ᴴ * (X * M) * (diagonal d ^ k * Y)
          = (accumulatedQ Q k)ᴴ * (X * (M * diagonal d ^ k) * Y) := by
            simp only [Matrix.mul_assoc]
        _ = (accumulatedQ Q k)ᴴ * A ^ k := by
            rw [← hM, hApow, ← hLU.mul_eq]
            simp only [Matrix.mul_assoc]
        _ = accumulatedR R k := by
            rw [h.pow_eq_accumulatedQ_mul_accumulatedR, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
    rw [hacc]
    exact h.isUpperTriangular_accumulatedR k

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
  obtain ⟨M, hM, hM1⟩ :=
    hLU.isLowerTriangular.exists_tendsto_one_diagonal_pow_mul hLU.left_apply_self hd
  have hTd : T.det ≠ 0 := by
    rw [hUT, det_mul] at hX
    exact right_ne_zero_of_mul hX
  have hlim : Tendsto (fun k ↦ accumulatedQ Q k * ((accumulatedQ Q k)ᴴ * (X * M k))) atTop
      (𝓝 (U * T)) := by
    rw [← hUT]
    have hXM := hM1.const_mul X
    rw [Matrix.mul_one] at hXM
    refine hXM.congr fun k ↦ ?_
    rw [← Matrix.mul_assoc (accumulatedQ Q k), ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem (h.accumulatedQ_mem_unitary k), Matrix.one_mul]
  obtain ⟨s, hs, hsU, -⟩ := exists_phase_tendsto_of_tendsto_mul h.accumulatedQ_mem_unitary
    (fun k ↦ h.isUpperTriangular_conjTranspose_accumulatedQ_mul hd (isUnit_iff_ne_zero.mpr hX) hA
      hLU (hM k)) hU hT hTd hlim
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
      Unitary.mem_iff_self_mul_star.mpr (by simp [RCLike.mul_conj, hs]))
  have hP (k : ℕ) (N : Matrix n n 𝕜) : (accumulatedQ Q k)ᴴ * (accumulatedQ Q k * N) = N := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem (h.accumulatedQ_mem_unitary k), Matrix.one_mul]
  have hstar : Tendsto (fun k ↦ (accumulatedQ Q k * diagonal (s k))ᴴ) atTop (𝓝 Uᴴ) :=
    (continuous_id.matrix_conjTranspose.tendsto U).comp hU
  have hUU : Uᴴ * U = 1 :=
    tendsto_nhds_unique (hstar.mul hU) <| tendsto_const_nhds.congr fun k ↦
      (Unitary.star_mul_self_of_mem (mul_mem (h.accumulatedQ_mem_unitary k) (hSu k))).symm
  have hQ : Tendsto (fun k ↦ (diagonal (s k))ᴴ * Q k * diagonal (s (k + 1))) atTop (𝓝 1) := by
    refine hUU ▸ (hstar.mul (hU.comp (tendsto_add_atTop_nat 1))).congr fun k ↦ ?_
    simp only [Function.comp_apply, accumulatedQ_succ, conjTranspose_mul, Matrix.mul_assoc, hP]
  have hB : Tendsto (fun k ↦ (diagonal (s k))ᴴ * B k * diagonal (s k)) atTop
      (𝓝 (Uᴴ * A * U)) :=
    ((hstar.mul_const A).mul hU).congr fun k ↦ by
      simp only [h.eq_conjTranspose_mul_mul k, conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨hQ, ?_, hB⟩
  -- `R k = (Q k)ᴴ * B k`, so the third limit is a product of the other two
  have hR := ((continuous_id.matrix_conjTranspose.tendsto 1).comp hQ).mul hB
  rw [id, conjTranspose_one, Matrix.one_mul] at hR
  refine hR.congr fun k ↦ ?_
  have hS (N : Matrix n n 𝕜) : diagonal (s k) * ((diagonal (s k))ᴴ * N) = N := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem (hSu k),
      Matrix.one_mul]
  have hQQ (N : Matrix n n 𝕜) : (Q k)ᴴ * (Q k * N) = N := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem (h.mem_unitary k), Matrix.one_mul]
  simp only [Function.comp_apply, id, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, hS, h.eq_mul k, hQQ]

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
    calc Uᴴ * (U * T * diagonal d * (T⁻¹ * Uᴴ)) * U
        = (Uᴴ * U) * T * diagonal d * T⁻¹ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = T * diagonal d * T⁻¹ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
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
