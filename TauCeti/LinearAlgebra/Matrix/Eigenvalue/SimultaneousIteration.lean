/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Analysis.Matrix.QR
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.QRIteration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.Basic

/-!
# Phases of QR factorizations, the normalized QR iteration and simultaneous iteration

A QR factorization `M = Q R` of a square matrix over `𝕜 = ℝ` or `ℂ`, with `Q` unitary and `R`
upper triangular, is determined by `M` only up to *phases*: for a diagonal matrix `S = diagonal s`
with `‖s i‖ = 1`, the product `(Q S) (Sᴴ R)` is again a QR factorization of `M`. When `M` is
nonsingular this is the only freedom (proved over any normed field with a `C⋆` star
structure), and requiring the diagonal of `R` to be real and positive fixes the factorization.

Accordingly, a nonsingular matrix `A` has exactly one QR iteration (`TauCeti.IsQRIteration`)
whose triangular factors have positive real diagonals. This normalized iteration is
*simultaneous iteration* started from the identity: `Qh 0 = 1` and
`A Qh k = Qh (k + 1) Rh (k + 1)`, each step a QR factorization with positive real diagonal. Its
accumulated factors are `P k = Qh k` and `U k = Rh k ⋯ Rh 1`.

## Main definitions

* `TauCeti.IsSimultaneousIteration A Qh Rh`: `Qh 0 = 1`, and `A * Qh k = Qh (k + 1) * Rh (k + 1)`
  with `Qh (k + 1)` unitary and `Rh (k + 1)` upper triangular with positive real diagonal.

## Main results

* `Matrix.exists_phase_of_mul_eq_mul`: two QR factorizations `Q₁ R₁ = Q₂ R₂` of a nonsingular
  matrix differ by a phase matrix: `Q₂ = Q₁ S` and `R₂ = Sᴴ R₁` with `S = diagonal s`,
  `‖s i‖ = 1`.
* `TauCeti.IsQRIteration.eq_of_pos`: two QR iterations of the same matrix whose triangular
  factors have positive real diagonals coincide.
* `TauCeti.existsUnique_isQRIteration_pos`: a nonsingular matrix has exactly one QR iteration
  whose triangular factors have positive real diagonals.
* `TauCeti.IsQRIteration.eq_simultaneousIteration`: for a QR iteration with positive real
  diagonals and a simultaneous iteration of the same matrix, `P k = Qh k` and
  `U k = Rh k ⋯ Rh 1`.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, §6.6.4,
  pp. 418 and 423, and (6.6.4.5)–(6.6.4.6).
* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorems 28.2–28.3,
  pp. 215–216.
-/

public section

open Matrix

/-! ### Phases of QR factorizations -/

namespace Matrix

variable {𝕜 : Type*} [NormedField 𝕜] [StarRing 𝕜] [CStarRing 𝕜] {n : Type*} [Fintype n]
  [LinearOrder n]

/-- **QR factorizations are unique up to phases.** Two QR factorizations `M = Q₁ R₁ = Q₂ R₂` of a
nonsingular square matrix over a normed field with a `C⋆` star structure (such as `ℝ` or `ℂ`),
with `Q₁`, `Q₂` unitary and `R₁`, `R₂` upper triangular, differ by a phase matrix
`S = diagonal s` with `‖s i‖ = 1` for every `i`: `Q₂ = Q₁ S` and `R₂ = Sᴴ R₁`. -/
theorem exists_phase_of_mul_eq_mul {M Q₁ Q₂ R₁ R₂ : Matrix n n 𝕜} (hM : M.det ≠ 0)
    (hQ₁ : Q₁ ∈ unitary (Matrix n n 𝕜)) (hQ₂ : Q₂ ∈ unitary (Matrix n n 𝕜))
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular) (h₁ : M = Q₁ * R₁)
    (h₂ : M = Q₂ * R₂) :
    ∃ s : n → 𝕜, (∀ i, ‖s i‖ = 1) ∧ Q₂ = Q₁ * diagonal s ∧ R₂ = (diagonal s)ᴴ * R₁ := by
  have h₁' : Q₁ᴴ * M = R₁ := by
    rw [h₁, ← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hQ₁,
      Matrix.one_mul]
  have h₂' : Q₂ᴴ * M = R₂ := by
    rw [h₂, ← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hQ₂,
      Matrix.one_mul]
  have hd : IsUnit R₂.det := by
    rw [h₂, det_mul] at hM
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hM)
  let _ := invertibleOfIsUnitDet R₂ hd
  -- `W = Q₁ᴴ Q₂ = R₁ R₂⁻¹` is unitary and upper triangular, hence a diagonal matrix
  set W := Q₁ᴴ * Q₂ with hW
  have hWu : W ∈ unitary (Matrix n n 𝕜) := mul_mem (Unitary.star_mem hQ₁) hQ₂
  have hWt : W.IsUpperTriangular := by
    have hQ : Q₂ = M * R₂⁻¹ := by rw [h₂, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
    rw [hW, hQ, ← Matrix.mul_assoc, h₁']
    exact hR₁.mul (blockTriangular_inv_of_blockTriangular hR₂)
  have hWd : diagonal W.diag = W := by
    refine ((TauCeti.mem_comap_toUnits_upperTriangularGroup_iff (U := ⟨W, hWu⟩)).1
      ?_).diagonal_diag
    rw [Subgroup.mem_comap, TauCeti.UpperTriangularGroup.mem_iff, Unitary.val_toUnits_apply]
    exact hWt
  refine ⟨W.diag, fun i ↦ ?_, ?_, ?_⟩
  · rw [← hWd, diagonal_mem_unitary, Pi.mem_unitary_iff] at hWu
    exact CStarRing.norm_of_mem_unitary (hWu i)
  · rw [hWd, hW, ← Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hQ₁,
      Matrix.one_mul]
  · rw [hWd, hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← h₁', ←
      Matrix.mul_assoc Q₁, ← star_eq_conjTranspose Q₁, Unitary.mul_star_self_of_mem hQ₁,
      Matrix.one_mul, h₂']

end Matrix

namespace TauCeti

/-! ### Simultaneous iteration -/

section Defs

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] [LT n]

/-- `IsSimultaneousIteration A Qh Rh`: the matrices `Qh k` and `Rh k` are the iterates and
triangular factors of simultaneous iteration for `A` started from the identity. That is,
`Qh 0 = 1`, and for every `k` the matrix `A * Qh k` factors as `Qh (k + 1) * Rh (k + 1)` with
`Qh (k + 1)` unitary and `Rh (k + 1)` upper triangular with positive real diagonal. The value
`Rh 0` is not constrained. -/
structure IsSimultaneousIteration (A : Matrix n n 𝕜) (Qh Rh : ℕ → Matrix n n 𝕜) : Prop where
  /-- The iteration starts from the identity. -/
  zero : Qh 0 = 1
  /-- The orthogonal factors are unitary. -/
  mem_unitary (k : ℕ) : Qh (k + 1) ∈ unitary (Matrix n n 𝕜)
  /-- The triangular factors are upper triangular. -/
  isUpperTriangular (k : ℕ) : (Rh (k + 1)).IsUpperTriangular
  /-- The triangular factors have positive real parts on the diagonal. -/
  re_pos (k : ℕ) (i : n) : 0 < RCLike.re (Rh (k + 1) i i)
  /-- The triangular factors have real diagonals. -/
  im_eq_zero (k : ℕ) (i : n) : RCLike.im (Rh (k + 1) i i) = 0
  /-- Each step is a QR factorization of `A` times the previous orthogonal factor. -/
  mul_eq (k : ℕ) : A * Qh k = Qh (k + 1) * Rh (k + 1)

/-- Simultaneous iteration, unfolded into its defining conditions. -/
theorem isSimultaneousIteration_iff {A : Matrix n n 𝕜} {Qh Rh : ℕ → Matrix n n 𝕜} :
    IsSimultaneousIteration A Qh Rh ↔
      Qh 0 = 1 ∧ ∀ k, Qh (k + 1) ∈ unitary (Matrix n n 𝕜) ∧
        (Rh (k + 1)).IsUpperTriangular ∧
        (∀ i, 0 < RCLike.re (Rh (k + 1) i i) ∧ RCLike.im (Rh (k + 1) i i) = 0) ∧
        A * Qh k = Qh (k + 1) * Rh (k + 1) :=
  ⟨fun h ↦ ⟨h.zero, fun k ↦ ⟨h.mem_unitary k, h.isUpperTriangular k,
      fun i ↦ ⟨h.re_pos k i, h.im_eq_zero k i⟩, h.mul_eq k⟩⟩,
    fun h ↦ ⟨h.1, fun k ↦ (h.2 k).1, fun k ↦ (h.2 k).2.1, fun k i ↦ ((h.2 k).2.2.1 i).1,
      fun k i ↦ ((h.2 k).2.2.1 i).2, fun k ↦ (h.2 k).2.2.2⟩⟩

end Defs

/-! ### The normalized QR iteration -/

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Two QR factorizations `Q₁ R₁ = Q₂ R₂` of the same square matrix, with unitary `Q₁`, `Q₂` and
upper triangular `R₁`, `R₂` with positive real diagonals, coincide. -/
private theorem eq_and_eq_of_mul_eq_mul_of_pos {Q₁ Q₂ R₁ R₂ : Matrix (Fin n) (Fin n) 𝕜}
    (hQ₁ : Q₁ ∈ unitary (Matrix (Fin n) (Fin n) 𝕜))
    (hQ₂ : Q₂ ∈ unitary (Matrix (Fin n) (Fin n) 𝕜)) (hR₁ : R₁.IsUpperTriangular)
    (hR₂ : R₂.IsUpperTriangular) (hp₁ : ∀ i, 0 < RCLike.re (R₁ i i) ∧ RCLike.im (R₁ i i) = 0)
    (hp₂ : ∀ i, 0 < RCLike.re (R₂ i i) ∧ RCLike.im (R₂ i i) = 0) (h : Q₁ * R₁ = Q₂ * R₂) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hqr₁ : IsReducedQR (Q₁ * R₁) Q₁ R₁ := .mk' (Unitary.star_mul_self_of_mem hQ₁) hR₁ rfl
  have hqr₂ : IsReducedQR (Q₁ * R₁) Q₂ R₂ := .mk' (Unitary.star_mul_self_of_mem hQ₂) hR₂ h
  obtain ⟨hQ, hR⟩ := hqr₁.eq_of_pos hqr₂ (fun i ↦ RCLike.pos_iff.mpr (hp₁ i))
    (fun i ↦ RCLike.pos_iff.mpr (hp₂ i))
  exact ⟨hQ.symm, hR.symm⟩

/-- **Uniqueness of the normalized QR iteration.** Two QR iterations of the same square matrix
whose triangular factors have positive real diagonals have the same iterates and the same
factors. No nonsingularity hypothesis is needed. -/
theorem IsQRIteration.eq_of_pos {A : Matrix (Fin n) (Fin n) 𝕜}
    {B Q R B' Q' R' : ℕ → Matrix (Fin n) (Fin n) 𝕜} (h : IsQRIteration A B Q R)
    (h' : IsQRIteration A B' Q' R')
    (hR : ∀ k i, 0 < RCLike.re (R k i i) ∧ RCLike.im (R k i i) = 0)
    (hR' : ∀ k i, 0 < RCLike.re (R' k i i) ∧ RCLike.im (R' k i i) = 0) :
    B = B' ∧ Q = Q' ∧ R = R' := by
  have key : ∀ k, B k = B' k ∧ Q k = Q' k ∧ R k = R' k := by
    intro k
    induction k with
    | zero =>
      have hB : B 0 = B' 0 := h.zero.trans h'.zero.symm
      refine ⟨hB, eq_and_eq_of_mul_eq_mul_of_pos (h.mem_unitary 0) (h'.mem_unitary 0)
        (h.isUpperTriangular 0) (h'.isUpperTriangular 0) (hR 0) (hR' 0) ?_⟩
      rw [← h.eq_mul, ← h'.eq_mul, hB]
    | succ k ih =>
      obtain ⟨-, hQk, hRk⟩ := ih
      have hB : B (k + 1) = B' (k + 1) := by rw [h.succ, h'.succ, hQk, hRk]
      refine ⟨hB, eq_and_eq_of_mul_eq_mul_of_pos (h.mem_unitary _) (h'.mem_unitary _)
        (h.isUpperTriangular _) (h'.isUpperTriangular _) (hR _) (hR' _) ?_⟩
      rw [← h.eq_mul, ← h'.eq_mul, hB]
  exact ⟨funext fun k ↦ (key k).1, funext fun k ↦ (key k).2.1, funext fun k ↦ (key k).2.2⟩

/-- **The normalized QR iteration.** A nonsingular square matrix has exactly one QR iteration
whose triangular factors have positive real diagonals. -/
theorem existsUnique_isQRIteration_pos (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.det ≠ 0) :
    ∃! BQR : (ℕ → Matrix (Fin n) (Fin n) 𝕜) × (ℕ → Matrix (Fin n) (Fin n) 𝕜) ×
        (ℕ → Matrix (Fin n) (Fin n) 𝕜),
      IsQRIteration A BQR.1 BQR.2.1 BQR.2.2 ∧
        ∀ k i, 0 < RCLike.re (BQR.2.2 k i i) ∧ RCLike.im (BQR.2.2 k i i) = 0 := by
  -- a choice of the QR factorization with positive real diagonal of every nonsingular matrix
  have hqr (M : Matrix (Fin n) (Fin n) 𝕜) : ∃ QR : Matrix (Fin n) (Fin n) 𝕜 ×
      Matrix (Fin n) (Fin n) 𝕜, M.det ≠ 0 → IsReducedQR M QR.1 QR.2 ∧
        ∀ i, 0 < RCLike.re (QR.2 i i) ∧ RCLike.im (QR.2 i i) = 0 := by
    by_cases hM : M.det = 0
    · exact ⟨(1, 1), fun h ↦ absurd hM h⟩
    · have hrk : M.rank = n := by
        simpa using rank_of_isUnit M ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
      exact ((existsUnique_isReducedQR M hrk).exists).imp fun _ h _ ↦ h
  choose f hf using hqr
  -- the iterates, defined by recursion; `B 0 = A` and `hB` hold by the recursion equations
  let B : ℕ → Matrix (Fin n) (Fin n) 𝕜 := fun k ↦ Nat.rec A (fun _ M ↦ (f M).2 * (f M).1) k
  have hB (k : ℕ) : B (k + 1) = (f (B k)).2 * (f (B k)).1 := rfl
  have hdet (k : ℕ) : (B k).det ≠ 0 ∧ IsReducedQR (B k) (f (B k)).1 (f (B k)).2 ∧
      ∀ i, 0 < RCLike.re ((f (B k)).2 i i) ∧ RCLike.im ((f (B k)).2 i i) = 0 := by
    induction k with
    | zero => exact ⟨hA, hf A hA⟩
    | succ k ih =>
      obtain ⟨hk, hqr, -⟩ := ih
      have hk' : (B (k + 1)).det ≠ 0 := by
        rw [hB, det_mul, mul_comm, ← det_mul, ← hqr.eq_mul]
        exact hk
      exact ⟨hk', hf _ hk'⟩
  have hit : IsQRIteration A B (fun k ↦ (f (B k)).1) (fun k ↦ (f (B k)).2) :=
    { zero := rfl
      mem_unitary := fun k ↦ mem_unitaryGroup_iff'.mpr (hdet k).2.1.conjTranspose_mul_self_eq_one
      isUpperTriangular := fun k ↦ (hdet k).2.1.isUpperTriangular
      eq_mul := fun k ↦ (hdet k).2.1.eq_mul
      succ := hB }
  refine ⟨(B, fun k ↦ (f (B k)).1, fun k ↦ (f (B k)).2), ⟨hit, fun k ↦ (hdet k).2.2⟩, ?_⟩
  rintro ⟨B', Q', R'⟩ ⟨h', hR'⟩
  obtain ⟨h₁, h₂, h₃⟩ := h'.eq_of_pos hit hR' fun k ↦ (hdet k).2.2
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- One step of the comparison between the normalized QR iteration and simultaneous iteration:
if `P k = Qh k`, then `P (k + 1) = Qh (k + 1)` and `R k = Rh (k + 1)`. -/
private theorem IsQRIteration.simultaneousIteration_step {A : Matrix (Fin n) (Fin n) 𝕜}
    {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜} (h : IsQRIteration A B Q R)
    (hR : ∀ k i, 0 < RCLike.re (R k i i) ∧ RCLike.im (R k i i) = 0)
    {Qh Rh : ℕ → Matrix (Fin n) (Fin n) 𝕜} (hS : IsSimultaneousIteration A Qh Rh) {k : ℕ}
    (hk : accumulatedQ Q k = Qh k) :
    accumulatedQ Q (k + 1) = Qh (k + 1) ∧ R k = Rh (k + 1) := by
  refine eq_and_eq_of_mul_eq_mul_of_pos (h.accumulatedQ_mem_unitary (k + 1)) (hS.mem_unitary k)
    (h.isUpperTriangular k) (hS.isUpperTriangular k) (hR k)
    (fun i ↦ ⟨hS.re_pos k i, hS.im_eq_zero k i⟩) ?_
  rw [← hS.mul_eq, ← hk, h.mul_accumulatedQ, h.eq_mul, accumulatedQ_succ, Matrix.mul_assoc]

/-- **The QR algorithm is simultaneous iteration.** For a QR iteration of `A` whose triangular
factors have positive real diagonals, and a simultaneous iteration of `A` started from the
identity, the accumulated factors are `P k = Qh k` and `U k = Rh k ⋯ Rh 1` for every `k`. The
matrix `A` is nonsingular by the positivity of the diagonal of `R 0`, so no separate hypothesis
is needed. -/
theorem IsQRIteration.eq_simultaneousIteration {A : Matrix (Fin n) (Fin n) 𝕜}
    {B Q R : ℕ → Matrix (Fin n) (Fin n) 𝕜} (h : IsQRIteration A B Q R)
    (hR : ∀ k i, 0 < RCLike.re (R k i i) ∧ RCLike.im (R k i i) = 0)
    {Qh Rh : ℕ → Matrix (Fin n) (Fin n) 𝕜} (hS : IsSimultaneousIteration A Qh Rh) (k : ℕ) :
    accumulatedQ Q k = Qh k ∧ accumulatedR R k = accumulatedR (fun j ↦ Rh (j + 1)) k := by
  have hQ (k : ℕ) : accumulatedQ Q k = Qh k := by
    induction k with
    | zero => exact (accumulatedQ_zero Q).trans hS.zero.symm
    | succ k ih => exact (h.simultaneousIteration_step hR hS ih).1
  have hR' : R = fun j ↦ Rh (j + 1) := funext fun j ↦ (h.simultaneousIteration_step hR hS (hQ j)).2
  exact ⟨hQ k, by rw [hR']⟩

end TauCeti
