/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.WeierstrassForm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# The differentiation index of a linear differential-algebraic equation

Differentiating the equation `B u' + A u = d` with square matrices `B`, `A` up to `ℓ` times
gives the *derivative array* `B u⁽ᵏ⁺¹⁾ + A u⁽ᵏ⁾ = d⁽ᵏ⁾`, `k ≤ ℓ`. Read as a linear system for
the unknowns `(u', …, u⁽ℓ⁺¹⁾)` given `u`, its matrix is the *inflated matrix* `M_ℓ`, with `B` on
the block diagonal and `A` on the block subdiagonal, and the coefficient of `u` is the matrix
`N_ℓ` with `-A` in the first block row. Over a field, the array determines `u'` from `u` and the
data exactly when `M_ℓ` is *1-full*: some invertible row operation `R` brings the first block
row of `M_ℓ` to `(1, 0, …, 0)` and its first block column to `(1, 0, …, 0)ᵀ`. The
*differentiation index* is the least level `ℓ` at which `M_ℓ` is 1-full and `(M_ℓ, N_ℓ)` has
full row rank.

Over a field, 1-fullness depends only on the kernel (`Matrix.isOneFull_iff`). In fact, `M_ℓ` is
1-full exactly when `M_ℓ z = 0` forces the first block `z₀` to vanish. For a pencil in
Weierstrass form, with `P B Q = diag (1, N)` and `P A Q = diag (C, 1)`, a kernel vector has no
component in the differential block and its nilpotent components satisfy `N w₀ = 0`,
`N wₖ₊₁ = -wₖ`, so `w₀ = (-N)ᵏ wₖ`. Hence `M_ℓ` is 1-full exactly when `N^ℓ = 0`,
and `(M_ℓ, N_ℓ)` has full row rank at every level (the same computation for the transposed form).
The differentiation index of a regular pencil exists and is the nilpotency index of `N`.

## Main definitions

* `Matrix.inflatedMatrix B A ℓ`, `Matrix.inflatedRhsMatrix A ℓ`: the matrices `M_ℓ` and `N_ℓ` of
  the derivative array.
* `Matrix.IsOneFull M`: 1-fullness of a block matrix.
* `Matrix.diffIndexSet B A`, `Matrix.diffIndex B A`: the levels satisfying 1-fullness
  and full row rank, and the least of them.

## Main results

* `Matrix.isOneFull_iff`: 1-fullness in terms of the kernel over a field.
* `TauCeti.WeierstrassForm.isOneFull_inflatedMatrix_iff`: for a pencil with a Weierstrass form,
  `M_ℓ` is 1-full exactly when `ℓ` is at least the nilpotency index of `N`.
* `TauCeti.WeierstrassForm.rank_fromCols_inflatedMatrix`: `(M_ℓ, N_ℓ)` has full row rank.
* `TauCeti.WeierstrassForm.diffIndexSet_eq`: the levels of the differentiation index are those
  from the nilpotency index of `N` on.
* `TauCeti.diffIndex_eq_nilpotencyClass`: the differentiation index of a pencil with a Weierstrass
  form exists and equals the nilpotency index of `N`.

## References

* P. Kunkel, V. Mehrmann, *Differential-Algebraic Equations: Analysis and Numerical Solution*,
  EMS, 2006, Definition 3.37 and Lemma 3.38 (derivative arrays and 1-fullness), and Theorem 3.50.
* E. Hairer, G. Wanner, *Solving Ordinary Differential Equations II*, 2nd ed., Springer, 1996,
  Section VII.1.
-/

public section

noncomputable section

open Matrix Module

variable {K : Type*} {n : ℕ}

namespace Matrix

/-- The inflated matrix `M_ℓ` of the derivative array of `B u' + A u = d`: `B` on the block
diagonal and `A` on the block subdiagonal. -/
def inflatedMatrix [Zero K] (B A : Matrix (Fin n) (Fin n) K) (ℓ : ℕ) :
    Matrix (Fin (ℓ + 1) × Fin n) (Fin (ℓ + 1) × Fin n) K :=
  fun x y ↦ if x.1 = y.1 then B x.2 y.2 else if (x.1 : ℕ) = (y.1 : ℕ) + 1 then A x.2 y.2 else 0

/-- The matrix `N_ℓ` of the derivative array, the coefficient of `u`: `-A` in the first block
row. -/
def inflatedRhsMatrix [Zero K] [Neg K] (A : Matrix (Fin n) (Fin n) K) (ℓ : ℕ) :
    Matrix (Fin (ℓ + 1) × Fin n) (Fin n) K :=
  fun x b ↦ if (x.1 : ℕ) = 0 then -A x.2 b else 0

/-- 1-fullness of a block matrix: an invertible `R` such that the first block row of `R M` is
`(1, 0)` and the first block column of `R M` vanishes below it. -/
def IsOneFull [CommRing K] {ℓ : ℕ} (M : Matrix (Fin (ℓ + 1) × Fin n) (Fin (ℓ + 1) × Fin n) K) :
    Prop :=
  ∃ R : Matrix (Fin (ℓ + 1) × Fin n) (Fin (ℓ + 1) × Fin n) K, IsUnit R.det ∧
    ∀ x y, ((x.1 : ℕ) = 0 ∨ (y.1 : ℕ) = 0) → (R * M) x y = if x = y then 1 else 0

/-- The levels `ℓ` at which the inflated matrix `M_ℓ` is 1-full and `(M_ℓ, N_ℓ)` has full row
rank. -/
def diffIndexSet [CommRing K] (B A : Matrix (Fin n) (Fin n) K) : Set ℕ :=
  {ℓ | IsOneFull (inflatedMatrix B A ℓ) ∧
    (fromCols (inflatedMatrix B A ℓ) (inflatedRhsMatrix A ℓ)).rank = (ℓ + 1) * n}

/-- The differentiation index of `B u' + A u = d`: the least level of `Matrix.diffIndexSet`, and
`0` if there is none. -/
def diffIndex [CommRing K] (B A : Matrix (Fin n) (Fin n) K) : ℕ :=
  sInf (diffIndexSet B A)

/-- Entries of the block bidiagonal matrix of the derivative array. -/
theorem inflatedMatrix_apply [Zero K] (B A : Matrix (Fin n) (Fin n) K) (ℓ : ℕ)
    (x y : Fin (ℓ + 1) × Fin n) :
    inflatedMatrix B A ℓ x y =
      if x.1 = y.1 then B x.2 y.2 else if (x.1 : ℕ) = (y.1 : ℕ) + 1 then A x.2 y.2 else 0 := by
  rfl

/-- Only the first block row of the right-hand side can be nonzero. -/
theorem inflatedRhsMatrix_apply [Zero K] [Neg K] (A : Matrix (Fin n) (Fin n) K) (ℓ : ℕ)
    (x : Fin (ℓ + 1) × Fin n) (b : Fin n) :
    inflatedRhsMatrix A ℓ x b = if (x.1 : ℕ) = 0 then -A x.2 b else 0 := by
  rfl

/-- Row operation criterion for 1-fullness over a commutative ring. -/
theorem isOneFull_def [CommRing K] {ℓ : ℕ}
    (M : Matrix (Fin (ℓ + 1) × Fin n) (Fin (ℓ + 1) × Fin n) K) :
    M.IsOneFull ↔ ∃ R : Matrix (Fin (ℓ + 1) × Fin n) (Fin (ℓ + 1) × Fin n) K, IsUnit R.det ∧
      ∀ x y, ((x.1 : ℕ) = 0 ∨ (y.1 : ℕ) = 0) → (R * M) x y = if x = y then 1 else 0 := by
  rfl

section Index

variable [CommRing K] (B A : Matrix (Fin n) (Fin n) K)

/-- An admissible level satisfies both 1-fullness and full row rank. -/
theorem mem_diffIndexSet_iff {ℓ : ℕ} :
    ℓ ∈ diffIndexSet B A ↔ IsOneFull (inflatedMatrix B A ℓ) ∧
      (fromCols (inflatedMatrix B A ℓ) (inflatedRhsMatrix A ℓ)).rank = (ℓ + 1) * n := by
  rfl

/-- The differentiation index is the infimum of the admissible levels. -/
theorem diffIndex_def : diffIndex B A = sInf (diffIndexSet B A) := by rfl

/-- When an admissible level exists, the differentiation index is the least one. -/
theorem isLeast_diffIndex (h : (diffIndexSet B A).Nonempty) :
    IsLeast (diffIndexSet B A) (diffIndex B A) :=
  isLeast_csInf h

/-- The index defaults to zero when there is no admissible level. -/
theorem diffIndex_eq_zero_of_empty (h : diffIndexSet B A = ∅) : diffIndex B A = 0 := by
  rw [diffIndex_def, h, Nat.sInf_empty]

end Index

section MulVec

variable [NonUnitalNonAssocSemiring K] (B A : Matrix (Fin n) (Fin n) K) {ℓ : ℕ}
  (z : Fin (ℓ + 1) × Fin n → K)

/-- The first block row of the derivative array: `(M_ℓ z)₀ = B z₀`. -/
@[simp] theorem inflatedMatrix_mulVec_apply_zero (i : Fin n) :
    (inflatedMatrix B A ℓ *ᵥ z) (0, i) = (B *ᵥ fun j ↦ z (0, j)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, inflatedMatrix]
  rw [Fintype.sum_eq_single 0 fun k hk ↦ ?_]
  · simp
  · simp [Ne.symm hk]

/-- The later block rows of the derivative array: `(M_ℓ z)ₖ₊₁ = B zₖ₊₁ + A zₖ`. -/
@[simp] theorem inflatedMatrix_mulVec_apply_succ (k : Fin ℓ) (i : Fin n) :
    (inflatedMatrix B A ℓ *ᵥ z) (k.succ, i) =
      (B *ᵥ fun j ↦ z (k.succ, j)) i + (A *ᵥ fun j ↦ z (k.castSucc, j)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, inflatedMatrix]
  have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne'
  rw [Fintype.sum_eq_add k.succ k.castSucc hne fun k' hk' ↦ ?_]
  · simp [hne]
  · have h : ¬(k : ℕ) = k' := fun h ↦ hk'.2 (Fin.ext (by simp [h]))
    simp [Ne.symm hk'.1, h]

/-- The first block of the right-hand side is the action of `-A`. -/
@[simp] theorem inflatedRhsMatrix_mulVec_apply_zero [Neg K] (ℓ : ℕ) (v : Fin n → K) (i : Fin n) :
    (inflatedRhsMatrix A ℓ *ᵥ v) (0, i) = ((-A) *ᵥ v) i := by
  rfl

/-- All later blocks of the right-hand side vanish. -/
@[simp] theorem inflatedRhsMatrix_mulVec_apply_succ [Neg K] (v : Fin n → K)
    (k : Fin ℓ) (i : Fin n) : (inflatedRhsMatrix A ℓ *ᵥ v) (k.succ, i) = 0 := by
  simp [mulVec, dotProduct, inflatedRhsMatrix_apply]

end MulVec

/-- The transpose of the inflated matrix is the inflated matrix of the transposed pencil with the
order of the blocks reversed. -/
theorem inflatedMatrix_transpose [Zero K] (B A : Matrix (Fin n) (Fin n) K) (ℓ : ℕ) :
    (inflatedMatrix B A ℓ)ᵀ = (inflatedMatrix Bᵀ Aᵀ ℓ).submatrix
      (Fin.revPerm.prodCongr (Equiv.refl _)) (Fin.revPerm.prodCongr (Equiv.refl _)) := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [transpose_apply, submatrix_apply, inflatedMatrix, Equiv.prodCongr_apply,
    Fin.revPerm_apply, Equiv.refl_apply, Fin.rev_inj, Prod.map]
  by_cases h : k' = k
  · simp [h]
  · have h' : (k' : ℕ) = k + 1 ↔ (Fin.rev k : ℕ) = Fin.rev k' + 1 := by
      simp only [Fin.val_rev]
      omega
    simp [h, Ne.symm h, h']

section OneFull

variable [Field K] {ℓ : ℕ}

/-- The first block `z ↦ z₀` of a vector of the derivative array. -/
private def firstBlock (K : Type*) [Field K] (ℓ n : ℕ) :
    (Fin (ℓ + 1) × Fin n → K) →ₗ[K] (Fin n → K) :=
  LinearMap.funLeft K K fun i ↦ (0, i)

/-- The embedding `a ↦ (a, 0, …, 0)` of the first block. -/
private def firstBlockIncl (K : Type*) [Field K] (ℓ n : ℕ) :
    (Fin n → K) →ₗ[K] (Fin (ℓ + 1) × Fin n → K) :=
  LinearMap.pi fun x ↦ if (x.1 : ℕ) = 0 then LinearMap.proj x.2 else 0

/-- The entries of `(a, 0, …, 0)`. -/
private theorem firstBlockIncl_apply (a : Fin n → K) (x : Fin (ℓ + 1) × Fin n) :
    firstBlockIncl K ℓ n a x = if (x.1 : ℕ) = 0 then a x.2 else 0 := by
  simp only [firstBlockIncl, LinearMap.pi_apply]
  split_ifs <;> simp

/-- The first block of `(a, 0, …, 0)` is `a`. -/
private theorem firstBlock_firstBlockIncl (a : Fin n → K) :
    firstBlock K ℓ n (firstBlockIncl K ℓ n a) = a := by
  ext i
  simp [firstBlock, firstBlockIncl_apply]

/-- The linear-algebra core of `Matrix.isOneFull_iff`: if `f z = 0` forces `z₀ = 0`, then some
injective `R` sends `f z` to a vector with first block `z₀` and `f (a, 0, …, 0)` to
`(a, 0, …, 0)`. -/
private theorem exists_injective_of_ker
    (f : (Fin (ℓ + 1) × Fin n → K) →ₗ[K] (Fin (ℓ + 1) × Fin n → K))
    (hf : ∀ z, f z = 0 → ∀ i, z (0, i) = 0) :
    ∃ R : (Fin (ℓ + 1) × Fin n → K) →ₗ[K] (Fin (ℓ + 1) × Fin n → K), Function.Injective R ∧
      (∀ z, firstBlock K ℓ n (R (f z)) = firstBlock K ℓ n z) ∧
      ∀ a, R (f (firstBlockIncl K ℓ n a)) = firstBlockIncl K ℓ n a := by
  set p := firstBlock K ℓ n
  set E := firstBlockIncl K ℓ n
  have hpE (a) : p (E a) = a := firstBlock_firstBlockIncl a
  -- A left inverse `Y` of `f` up to `p`: `Y (f z) = p z`.
  have hker : LinearMap.ker f ≤ LinearMap.ker p := fun z hz ↦ funext (hf z hz)
  obtain ⟨Y, hY⟩ := (LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule f p).2 hker
  have hYf (z) : Y (f z) = p z := LinearMap.congr_fun hY z
  have hYc (a) : Y (f (E a)) = a := by rw [hYf, hpE]
  -- The kernels of `Y` and of `p` have the same dimension, since both maps are onto.
  have hrank : finrank K (LinearMap.ker Y) = finrank K (LinearMap.ker p) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y
    have h2 := LinearMap.finrank_range_add_finrank_ker p
    rw [LinearMap.range_eq_top.2 fun a ↦ ⟨f (E a), hYc a⟩, finrank_top] at h1
    rw [LinearMap.range_eq_top.2 fun a ↦ ⟨E a, hpE a⟩, finrank_top] at h2
    omega
  let L := LinearEquiv.ofFinrankEq _ _ hrank
  let π : (Fin (ℓ + 1) × Fin n → K) →ₗ[K] LinearMap.ker Y :=
    LinearMap.codRestrict _ (LinearMap.id - (f ∘ₗ E) ∘ₗ Y) fun x ↦ by simp [hYc]
  have hπ (a) : π (f (E a)) = 0 := Subtype.ext (by simp [π, hYc])
  have hpL (x) : p (L x) = 0 := (L x).property
  refine ⟨E ∘ₗ Y + (LinearMap.ker p).subtype ∘ₗ L.toLinearMap ∘ₗ π, ?_, fun z ↦ ?_, fun a ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have hY0 : Y x = 0 := by
      simpa [hpE, hpL] using congr(p $hx)
    have hπx : π x = ⟨x, hY0⟩ := Subtype.ext (by simp [π, hY0])
    have h : (⟨x, hY0⟩ : LinearMap.ker Y) = 0 := by simpa [hY0, hπx] using hx
    exact congr_arg Subtype.val h
  · simp [hpE, hpL, hYf]
  · simp [hπ, hYc]

/-- **1-fullness in terms of the kernel**: over a field, a block matrix `M` is 1-full exactly
when `M z = 0` forces the first block `z₀` of `z` to vanish. -/
theorem isOneFull_iff {M : Matrix (Fin (ℓ + 1) × Fin n) (Fin (ℓ + 1) × Fin n) K} :
    IsOneFull M ↔ ∀ z, M *ᵥ z = 0 → ∀ i, z (0, i) = 0 := by
  constructor
  · rintro ⟨R, -, hR⟩ z hz i
    have h := congrFun (congrArg (R *ᵥ ·) hz) (0, i)
    simp only [mulVec_mulVec, mulVec_zero, Pi.zero_apply] at h
    rw [← h, mulVec, dotProduct]
    simp [hR (0, i) _ (Or.inl rfl), ite_mul]
  · intro hker
    obtain ⟨R, hRinj, hR0, hRE⟩ := exists_injective_of_ker M.mulVecLin hker
    have hRm : (LinearMap.toMatrix' R).mulVec = R := funext (LinearMap.toMatrix'_mulVec R)
    refine ⟨LinearMap.toMatrix' R, (isUnit_iff_isUnit_det _).1
      (mulVec_injective_iff_isUnit.1 (hRm ▸ hRinj)), fun ⟨x1, x2⟩ ⟨y1, y2⟩ hxy ↦ ?_⟩
    have key : (LinearMap.toMatrix' R * M) (x1, x2) (y1, y2) =
        R (M *ᵥ Pi.single (y1, y2) 1) (x1, x2) := by
      rw [← LinearMap.toMatrix'_mulVec, mulVec_mulVec, mulVec_single_one, col_apply]
    rcases hxy with hx | hy
    · obtain rfl : x1 = 0 := Fin.ext hx
      rw [key]
      have h := congrFun (hR0 (Pi.single (y1, y2) 1)) x2
      simp only [firstBlock, LinearMap.funLeft_apply, mulVecLin_apply] at h
      rw [h, Pi.single_apply]
    · obtain rfl : y1 = 0 := Fin.ext hy
      have hs : Pi.single ((0 : Fin (ℓ + 1)), y2) (1 : K) =
          firstBlockIncl K ℓ n (Pi.single y2 1) := by
        ext ⟨k, j⟩
        rw [firstBlockIncl_apply, Pi.single_apply, Pi.single_apply]
        by_cases hk : (k : ℕ) = 0
        · simp [hk, Fin.ext_iff]
        · simp [hk, Fin.ext_iff]
      rw [key, hs, ← mulVecLin_apply, hRE, firstBlockIncl_apply]
      by_cases hk : (x1 : ℕ) = 0
      · simp [hk, Pi.single_apply, Fin.ext_iff]
      · simp [hk, Fin.ext_iff]

end OneFull

end Matrix

namespace TauCeti

namespace WeierstrassForm

section CommRing

variable [CommRing K] {B A : Matrix (Fin n) (Fin n) K} (W : WeierstrassForm B A) {ℓ : ℕ}

/-- **The kernel of the inflated matrix** in the coordinates of a Weierstrass form: a vector `z`
with `M_ℓ z = 0` has blocks `zₖ = Q (0 ⊕ wₖ)` with `N w₀ = 0` and `N wₖ₊₁ = -wₖ`. -/
theorem exists_of_inflatedMatrix_mulVec_eq_zero {z : Fin (ℓ + 1) × Fin n → K}
    (hz : inflatedMatrix B A ℓ *ᵥ z = 0) :
    ∃ w : Fin (ℓ + 1) → Fin W.q → K,
      (∀ k, (fun i ↦ z (k, i)) = W.Q *ᵥ (Sum.elim 0 (w k) ∘ W.e.symm)) ∧
      W.N *ᵥ w 0 = 0 ∧ ∀ k : Fin ℓ, W.N *ᵥ w k.succ = -w k.castSucc := by
  choose y w hyw using fun k ↦ W.exists_eq_Q_mulVec (fun i ↦ z (k, i))
  have h0 : B *ᵥ W.Q *ᵥ (Sum.elim (y 0) (w 0) ∘ W.e.symm) =
      A *ᵥ W.Q *ᵥ (Sum.elim 0 0 ∘ W.e.symm) := by
    rw [← hyw]
    ext i
    rw [← inflatedMatrix_mulVec_apply_zero B A z i, hz]
    simp
  have hs (k : Fin ℓ) : B *ᵥ W.Q *ᵥ (Sum.elim (y k.succ) (w k.succ) ∘ W.e.symm) =
      A *ᵥ W.Q *ᵥ (Sum.elim (-y k.castSucc) (-w k.castSucc) ∘ W.e.symm) := by
    erw [← Sum.comp_elim Neg.neg (y k.castSucc) (w k.castSucc),
      mulVec_neg, mulVec_neg, ← hyw, ← hyw]
    ext i
    have h := congrFun hz (k.succ, i)
    rw [inflatedMatrix_mulVec_apply_succ, Pi.zero_apply] at h
    rw [Pi.neg_apply]
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨hy0, hw0⟩ := W.B_mulVec_eq_A_mulVec_iff.1 h0
  have hsucc (k : Fin ℓ) := W.B_mulVec_eq_A_mulVec_iff.1 (hs k)
  have hy (k : Fin (ℓ + 1)) : y k = 0 := by
    induction k using Fin.induction with
    | zero => rw [hy0, mulVec_zero]
    | succ k ih => rw [(hsucc k).1, ih, neg_zero, mulVec_zero]
  exact ⟨w, fun k ↦ by rw [hyw k, hy k], hw0, fun k ↦ (hsucc k).2⟩

/-- From the nilpotency index on, the kernel of the inflated matrix has vanishing first block. -/
theorem inflatedMatrix_mulVec_eq_zero_apply_zero (hℓ : nilpotencyClass W.N ≤ ℓ)
    {z : Fin (ℓ + 1) × Fin n → K} (hz : inflatedMatrix B A ℓ *ᵥ z = 0) (i : Fin n) :
    z (0, i) = 0 := by
  obtain ⟨w, hzw, -, hw⟩ := W.exists_of_inflatedMatrix_mulVec_eq_zero hz
  -- `w₀ = (-N)ᵏ wₖ` for every `k ≤ ℓ`.
  have key (k : ℕ) (hk : k < ℓ + 1) : w 0 = (-W.N) ^ k *ᵥ w ⟨k, hk⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hw ⟨k, by omega⟩
      rw [ih (by omega), pow_succ, ← mulVec_mulVec, neg_mulVec]
      simp only [Fin.succ_mk, Fin.castSucc_mk] at h
      rw [h, neg_neg]
  have hN : (-W.N) ^ nilpotencyClass W.N = 0 := by
    rw [neg_pow, pow_nilpotencyClass W.isNilpotent_N, mul_zero]
  have hw0 := key _ (Nat.lt_succ_of_le hℓ)
  rw [hN, zero_mulVec] at hw0
  simp [congrFun (hzw 0) i, hw0]

/-- Below the nilpotency index, the kernel of the inflated matrix contains a vector with nonzero
first block: `zₖ = Q (0 ⊕ (-N)^(ν - 1 - k) v)` with `N^(ν - 1) v ≠ 0`. -/
theorem exists_inflatedMatrix_mulVec_eq_zero (hℓ : ℓ < nilpotencyClass W.N) :
    ∃ z : Fin (ℓ + 1) × Fin n → K, inflatedMatrix B A ℓ *ᵥ z = 0 ∧ ∃ i, z (0, i) ≠ 0 := by
  set ν := nilpotencyClass W.N
  have hneg (k : ℕ) : (-W.N) ^ k = 0 ↔ W.N ^ k = 0 :=
    ⟨fun h ↦ by rw [← neg_neg W.N, neg_pow, h, mul_zero], fun h ↦ by rw [neg_pow, h, mul_zero]⟩
  have : Nontrivial (Matrix (Fin W.q) (Fin W.q) K) := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    simp [ν] at hℓ
  obtain ⟨v, hv⟩ : ∃ v, (-W.N) ^ (ν - 1) *ᵥ v ≠ 0 := by
    by_contra! h
    refine pow_pred_nilpotencyClass W.isNilpotent_N ((hneg _).1 ?_)
    exact Matrix.ext_iff_mulVec.mpr fun v ↦ by rw [h v, zero_mulVec]
  have hstep (m : ℕ) : W.N *ᵥ ((-W.N) ^ m *ᵥ v) = -((-W.N) ^ (m + 1) *ᵥ v) := by
    rw [pow_succ', ← mulVec_mulVec, neg_mulVec, neg_neg]
  let w : Fin (ℓ + 1) → Fin W.q → K := fun k ↦ (-W.N) ^ (ν - 1 - k) *ᵥ v
  have hw0 : W.N *ᵥ w 0 = 0 := by
    simp only [w, Fin.val_zero, Nat.sub_zero, hstep, Nat.sub_add_cancel (by omega : 1 ≤ ν),
      (hneg ν).2 (pow_nilpotencyClass W.isNilpotent_N), zero_mulVec, neg_zero]
  have hw (k : Fin ℓ) : W.N *ᵥ w k.succ = -w k.castSucc := by
    simp only [w, Fin.val_succ, Fin.val_castSucc, hstep]
    congr 3
    omega
  refine ⟨fun x ↦ (W.Q *ᵥ (Sum.elim 0 (w x.1) ∘ W.e.symm)) x.2, ?_, ?_⟩
  · ext ⟨k, i⟩
    induction k using Fin.cases with
    | zero =>
      have h : B *ᵥ W.Q *ᵥ (Sum.elim 0 (w 0) ∘ W.e.symm) =
          A *ᵥ W.Q *ᵥ (Sum.elim 0 0 ∘ W.e.symm) :=
        W.B_mulVec_eq_A_mulVec_iff.2 ⟨by simp, hw0⟩
      rw [inflatedMatrix_mulVec_apply_zero]
      simpa using congrFun h i
    | succ k =>
      have h : B *ᵥ W.Q *ᵥ (Sum.elim 0 (w k.succ) ∘ W.e.symm) =
          A *ᵥ W.Q *ᵥ (Sum.elim (-(0 : Fin W.r → K)) (-w k.castSucc) ∘ W.e.symm) :=
        W.B_mulVec_eq_A_mulVec_iff.2 ⟨by simp, hw k⟩
      erw [← Sum.comp_elim Neg.neg (0 : Fin W.r → K) (w k.castSucc),
        mulVec_neg, mulVec_neg] at h
      rw [inflatedMatrix_mulVec_apply_succ, Pi.zero_apply]
      simp only [h, Pi.neg_apply]
      exact neg_add_cancel _
  · by_contra! h
    have hQ : Function.Injective W.Q.mulVec :=
      mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 W.isUnit_det_Q)
    have h0 : Sum.elim (0 : Fin W.r → K) (w 0) ∘ W.e.symm = 0 :=
      hQ (by rw [mulVec_zero]; exact funext h)
    refine hv (funext fun j ↦ ?_)
    simpa [w] using congrFun h0 (W.e (Sum.inr j))

/-- **1-fullness of the inflated matrix**: for a pencil with a Weierstrass form, `M_ℓ` is 1-full
exactly when `ℓ` is at least the nilpotency index of `N`. -/
theorem isOneFull_inflatedMatrix_iff {K : Type*} [Field K] {B A : Matrix (Fin n) (Fin n) K}
    (W : WeierstrassForm B A) {ℓ : ℕ} :
    IsOneFull (inflatedMatrix B A ℓ) ↔ nilpotencyClass W.N ≤ ℓ := by
  rw [isOneFull_iff]
  refine ⟨fun h ↦ ?_, fun hℓ z hz ↦ W.inflatedMatrix_mulVec_eq_zero_apply_zero hℓ hz⟩
  by_contra! hℓ
  obtain ⟨z, hz, i, hi⟩ := W.exists_inflatedMatrix_mulVec_eq_zero hℓ
  exact hi (h z hz i)

/-- The left kernel of `(M_ℓ, N_ℓ)` is trivial: a vector with `vᵀ M_ℓ = 0` and `vᵀ N_ℓ = 0`
vanishes. -/
theorem eq_zero_of_vecMul_fromCols_inflatedMatrix_eq_zero (W : WeierstrassForm B A) {ℓ : ℕ}
    {v : Fin (ℓ + 1) × Fin n → K}
    (hv : v ᵥ* fromCols (inflatedMatrix B A ℓ) (inflatedRhsMatrix A ℓ) = 0) : v = 0 := by
  set e : Fin (ℓ + 1) × Fin n ≃ Fin (ℓ + 1) × Fin n := Fin.revPerm.prodCongr (Equiv.refl _)
  rw [vecMul_fromCols] at hv
  have hM : inflatedMatrix Bᵀ Aᵀ ℓ *ᵥ (v ∘ e.symm) = 0 := by
    have h : v ᵥ* inflatedMatrix B A ℓ = 0 := funext fun x ↦ by simpa using congrFun hv (.inl x)
    rw [← mulVec_transpose, inflatedMatrix_transpose, submatrix_mulVec_equiv] at h
    refine funext fun x ↦ ?_
    have hx := congrFun h (e.symm x)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at hx
  have hA : Aᵀ *ᵥ (fun i ↦ v (0, i)) = 0 := by
    ext b
    have h := congrFun hv (.inr b)
    simp only [Sum.elim_inr, vecMul, dotProduct, Fintype.sum_prod_type, inflatedRhsMatrix,
      mul_ite, mul_zero, Pi.zero_apply] at h
    rw [Fintype.sum_eq_single 0 fun k hk ↦ by simp [Fin.val_eq_zero_iff, hk]] at h
    simpa [mulVec, dotProduct, Finset.sum_neg_distrib, mul_comm] using h
  obtain ⟨w, hzw, -, hw⟩ := W.transpose.exists_of_inflatedMatrix_mulVec_eq_zero hM
  -- The last block of `w` vanishes, because `Aᵀ v₀ = 0`.
  have hlast : w (Fin.last ℓ) = 0 := by
    have h := W.transpose.mulVec_A_mulVec_Q 0 (w (Fin.last ℓ))
    rw [← hzw] at h
    have hv0 : (fun i ↦ (v ∘ e.symm) (Fin.last ℓ, i)) = fun i ↦ v (0, i) := by
      ext i
      simp [e, Equiv.prodCongr_symm, Fin.revPerm_symm]
    rw [hv0, hA, mulVec_zero] at h
    exact funext fun j ↦ by
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply] using
        congrFun h.symm (W.transpose.e (.inr j))
  -- Hence every block of `w` vanishes, by `Nᵀ wₖ₊₁ = -wₖ`.
  have hw0 (k : Fin (ℓ + 1)) : w k = 0 := by
    induction k using Fin.reverseInduction with
    | last => exact hlast
    | cast k ih =>
      have h := hw k
      rw [ih, mulVec_zero, zero_eq_neg] at h
      exact h
  have hu : v ∘ e.symm = 0 := by
    ext ⟨k, i⟩
    have h := hzw k
    erw [hw0, Sum.elim_zero_zero, mulVec_zero] at h
    exact congrFun h i
  ext x
  simpa using congrFun hu (e x)

end CommRing

section Field

variable [Field K] {B A : Matrix (Fin n) (Fin n) K}

/-- **Full row rank of the derivative array**: for a pencil with a Weierstrass form, `(M_ℓ, N_ℓ)`
has full row rank `(ℓ + 1) n` at every level `ℓ`. -/
theorem rank_fromCols_inflatedMatrix (W : WeierstrassForm B A) (ℓ : ℕ) :
    (fromCols (inflatedMatrix B A ℓ) (inflatedRhsMatrix A ℓ)).rank = (ℓ + 1) * n := by
  rw [LinearIndependent.rank_matrix, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [← vecMul_injective_iff, ← coe_vecMulLinear, injective_iff_map_eq_zero]
  exact fun _ h ↦ W.eq_zero_of_vecMul_fromCols_inflatedMatrix_eq_zero h

/-- The levels of the differentiation index of a pencil with a Weierstrass form are those from the
nilpotency index of `N` on. -/
theorem diffIndexSet_eq (W : WeierstrassForm B A) :
    diffIndexSet B A = Set.Ici (nilpotencyClass W.N) := by
  ext ℓ
  simp [diffIndexSet, W.isOneFull_inflatedMatrix_iff, W.rank_fromCols_inflatedMatrix]

end Field


end WeierstrassForm

/-- **The differentiation index of a regular pencil**: for a pencil with a Weierstrass form, the
differentiation index exists and equals the nilpotency index of `N`. -/
theorem diffIndex_eq_nilpotencyClass [Field K] {B A : Matrix (Fin n) (Fin n) K}
    (W : WeierstrassForm B A) :
    (diffIndexSet B A).Nonempty ∧ diffIndex B A = nilpotencyClass W.N := by
  rw [diffIndex, W.diffIndexSet_eq]
  exact ⟨Set.nonempty_Ici, csInf_Ici⟩

end TauCeti
