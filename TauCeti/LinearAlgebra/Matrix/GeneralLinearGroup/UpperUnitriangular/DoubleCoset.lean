/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Antitranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent

/-!
# Double cosets of the upper unitriangular subgroup of `GLₙ`

Let `N` be the group of upper unitriangular matrices in `GLₙ(k)`, for a field `k`. By the Bruhat
decomposition every `g ∈ GLₙ(k)` has the form `u P_w D u'` with `u, u' ∈ N`, a permutation matrix
`P_w` and an invertible diagonal matrix `D`. This file shows how to read off `w` and `D` from `g`:

* `w` is determined by the ranks of the lower left corners of `g`, the submatrices formed by the
  rows from some index on and the columns before some index;
* once `w` is known, the leading principal minors of `P_w⁻¹ g` are the partial products of the
  diagonal entries of `D`.

Both are algebraic expressions in the entries of `g`, and so they are suited to topological
arguments over a topological field.

## Main definitions

* `Matrix.cornerRank A i j`: the rank of the submatrix of `A` formed by the rows `a ≥ i` and the
  columns `b < j`.

## Main results

* `Matrix.cornerRank_antitranspose`: the corner ranks of the antitranspose.
* `TauCeti.exists_eq_mul_permutationGL_mul_diagonal_mul`: the normal form `g = u P_w D u'`.
* `TauCeti.cornerRank_mul_mul`: corner ranks are invariant under multiplication on both sides by
  invertible upper triangular matrices.
* `TauCeti.perm_eq_of_cornerRank_eq`: the corner ranks determine the permutation `w`.
* `TauCeti.principalMinor_permutationGL_inv_mul`: the leading principal minors of
  `P_w⁻¹ (u P_w D u')` are the products of the leading entries of `D`.
-/

public section

open Finset Matrix

namespace Matrix

/-! ### The ranks of the lower left corners -/

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The rank of the lower left corner of `A` formed by the rows `a ≥ i` and the columns `b < j`. The
bounds `i` and `j` range over `Fin (n + 1)`, so that a corner may be empty or all of `A`. The corner
is filled up by zeros to a square matrix; see `Matrix.cornerRank_def`. -/
noncomputable def cornerRank (A : Matrix (Fin n) (Fin n) R) (i j : Fin (n + 1)) : ℕ :=
  (diagonal (fun a : Fin n ↦ if i ≤ a.castSucc then (1 : R) else 0) * A *
    diagonal (fun b : Fin n ↦ if b.castSucc < j then (1 : R) else 0)).rank

/-- The corner rank of `A` is the rank of `A` with all entries outside the corner replaced by
zero. -/
theorem cornerRank_def (A : Matrix (Fin n) (Fin n) R) (i j : Fin (n + 1)) :
    A.cornerRank i j =
      (of fun a b : Fin n ↦ if i ≤ a.castSucc ∧ b.castSucc < j then A a b else 0).rank := by
  rw [cornerRank]
  congr 1
  ext a b
  by_cases h₁ : i ≤ a.castSucc <;> by_cases h₂ : b.castSucc < j <;> simp [h₁, h₂]

/-- The corner ranks of an `n × n` matrix are at most `n`. -/
theorem cornerRank_le [Nontrivial R] (A : Matrix (Fin n) (Fin n) R) (i j : Fin (n + 1)) :
    A.cornerRank i j ≤ n :=
  (rank_le_card_width _).trans_eq (Fintype.card_fin n)

/-- Multiplication by upper triangular matrices does not increase the corner ranks. -/
private theorem cornerRank_mul_mul_le {A B C : Matrix (Fin n) (Fin n) R} [StrongRankCondition R]
    (hB : B.IsUpperTriangular) (hC : C.IsUpperTriangular) (i j : Fin (n + 1)) :
    (B * A * C).cornerRank i j ≤ A.cornerRank i j := by
  let P : Matrix (Fin n) (Fin n) R := diagonal fun a ↦ if i ≤ a.castSucc then 1 else 0
  let Q : Matrix (Fin n) (Fin n) R := diagonal fun b ↦ if b.castSucc < j then 1 else 0
  have hP : P * B = P * B * P := by
    ext a b
    simp only [P, diagonal_mul, mul_diagonal]
    by_cases hb : i ≤ b.castSucc
    · simp [hb]
    · by_cases ha : i ≤ a.castSucc
      · simp [hB (show b < a from Fin.castSucc_lt_castSucc_iff.1 ((not_le.1 hb).trans_le ha))]
      · simp [ha]
  have hQ : C * Q = Q * C * Q := by
    ext a b
    simp only [Q, diagonal_mul, mul_diagonal]
    by_cases ha : a.castSucc < j
    · simp [ha]
    · by_cases hb : b.castSucc < j
      · simp [hC (show b < a from Fin.castSucc_lt_castSucc_iff.1 (hb.trans_le (not_lt.1 ha)))]
      · simp [hb]
  have h : P * (B * A * C) * Q = P * B * (P * A * Q) * (C * Q) := calc
    _ = P * B * A * (C * Q) := by simp only [Matrix.mul_assoc]
    _ = P * B * P * A * (Q * C * Q) := by rw [← hP, ← hQ]
    _ = _ := by simp only [Matrix.mul_assoc]
  exact (congrArg rank h).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- The reflection in the antidiagonal maps lower left corners to lower left corners, and the corner
ranks change accordingly. -/
theorem cornerRank_antitranspose {k : Type*} [Field k] (A : Matrix (Fin n) (Fin n) k)
    (i j : Fin (n + 1)) : A.antitranspose.cornerRank i j = A.cornerRank j.rev i.rev := by
  rw [cornerRank_def, cornerRank_def, ← rank_transpose, ← rank_submatrix _ Fin.revPerm Fin.revPerm]
  congr 1
  ext a b
  have h₁ : i ≤ b.rev.castSucc ↔ b.castSucc < i.rev := by
    simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_rev]; omega
  have h₂ : a.rev.castSucc < j ↔ j.rev ≤ a.castSucc := by
    simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_rev]; omega
  simp only [transpose_apply, submatrix_apply, of_apply, Fin.revPerm_apply, antitranspose_apply,
    Fin.rev_rev, h₁, h₂, and_comm]

end Matrix

namespace TauCeti

section CommRing

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]

/-- For `u, u'` upper unitriangular and `D = diag(d)`, the leading principal minors of
`P_w⁻¹ (u P_w D u')` are the products of the leading entries of `d`. -/
theorem principalMinor_permutationGL_inv_mul [LocallyFiniteOrderBot ι] (w : Equiv.Perm ι)
    (d : ι → Rˣ) {u u' : GL ι R} (hu : u ∈ upperUnitriangularGroup ι R)
    (hu' : u' ∈ upperUnitriangularGroup ι R) (j : ι) :
    (((permutationGL w)⁻¹ * (u * (permutationGL w * GeneralLinearGroup.diagonal d) * u') :
      GL ι R) : Matrix ι ι R).principalMinor (Iic j) = ∏ i ∈ Iic j, (d i : R) := by
  rw [← SetLike.mem_coe,
    ← coe_unitriangularInversionGroup_mul_coe_unitriangularStabilizerGroup w] at hu
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  obtain ⟨haU, ha'⟩ := mem_unitriangularInversionGroup_iff.1 ha
  obtain ⟨hbU, hb'⟩ := mem_unitriangularStabilizerGroup_iff.1 hb
  let P := permutationGL (k := R) w
  -- `P⁻¹ a P` is lower unitriangular and `P⁻¹ b P` is upper unitriangular
  let L : Matrix ι ι R := ((P⁻¹ * a * P : GL ι R) : Matrix ι ι R)
  let U : Matrix ι ι R := ((P⁻¹ * b * P : GL ι R) : Matrix ι ι R)
  have hL (i l : ι) : L i l = (a : Matrix ι ι R) (w i) (w l) :=
    coe_permutationGL_inv_mul_mul_permutationGL_apply w a i l
  have hU (i l : ι) : U i l = (b : Matrix ι ι R) (w i) (w l) :=
    coe_permutationGL_inv_mul_mul_permutationGL_apply w b i l
  have hL₀ {i l : ι} (h : i < l) : L i l = 0 := by
    rw [hL]
    rcases (w.injective.ne h.ne).lt_or_gt with h' | h'
    · exact ha' _ _ h' (by simpa using h)
    · exact haU.isUpperTriangular h'
  have hLt : Lᵀ.IsUpperTriangular := fun i l h ↦ hL₀ h
  have hU₀ : U.IsUpperTriangular := fun i l (h : l < i) ↦ by
    rw [hU]
    rcases (w.injective.ne h.ne').lt_or_gt with h' | h'
    · exact hb' _ _ h' (by simpa using h)
    · exact hbU.isUpperTriangular h'
  have hu'U := UpperUnitriangularGroup.mem_iff.1 hu'
  have key {A B : Matrix ι ι R} (hB : B.IsUpperTriangular) :
      (A * B).principalMinor (Iic j) = A.principalMinor (Iic j) * B.principalMinor (Iic j) :=
    principalMinor_mul_of_apply_eq_zero_right A B fun i hi l hl ↦
      hB ((mem_Iic.1 hl).trans_lt (not_le.1 fun h ↦ hi (mem_Iic.2 h)))
  have hD : (diagonal fun i ↦ (d i : R)).IsUpperTriangular := blockTriangular_diagonal _
  have : ((P⁻¹ * (a * b * (P * GeneralLinearGroup.diagonal d) * u') : GL ι R) : Matrix ι ι R) =
      L * (U * diagonal (fun i ↦ (d i : R)) * (u' : Matrix ι ι R)) := by
    rw [← GeneralLinearGroup.coe_diagonal_apply]
    simp only [L, U, ← Units.val_mul]
    congr 1
    group
  rw [this, principalMinor_mul_of_apply_eq_zero_left _ _ fun i hi l hl ↦
      hL₀ ((mem_Iic.1 hi).trans_lt (not_le.1 fun h ↦ hl (mem_Iic.2 h))),
    key hu'U.isUpperTriangular, key hD, principalMinor_diagonal,
    ← principalMinor_transpose L, hLt.principalMinor_eq_prod_diag Function.injective_id,
    hU₀.principalMinor_eq_prod_diag Function.injective_id,
    hu'U.isUpperTriangular.principalMinor_eq_prod_diag Function.injective_id]
  simp [hL, hU, haU.apply_diag, hbU.apply_diag, hu'U.apply_diag]

end CommRing

section Field

variable {k : Type*} [Field k] {n : ℕ}

/-- **Bruhat normal form.** Every invertible matrix over a field is a product `u P_w D u'` with `u`
and `u'` upper unitriangular, `P_w` a permutation matrix and `D` diagonal. -/
theorem exists_eq_mul_permutationGL_mul_diagonal_mul (g : GL (Fin n) k) :
    ∃ (w : Equiv.Perm (Fin n)) (d : Fin n → kˣ), ∃ u ∈ upperUnitriangularGroup (Fin n) k,
      ∃ u' ∈ upperUnitriangularGroup (Fin n) k,
        g = u * (permutationGL w * GeneralLinearGroup.diagonal d) * u' := by
  obtain ⟨w, hw⟩ := exists_mem_doubleCoset_permutationGL g
  obtain ⟨u, hu, b, hb, rfl⟩ := (mem_doubleCoset_permutationGL_iff w).1 hw
  let t := UpperTriangularGroup.diag ⟨b, hb⟩
  refine ⟨w, t, u, unitriangularInversionGroup_le_upperUnitriangularGroup w hu,
    (GeneralLinearGroup.diagonal t)⁻¹ * b, ?_, by group⟩
  have := (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨b, hb⟩ t).mpr rfl
  have := (Subgroup.mem_normalizer_iff.1
    (inv_mem (UpperUnitriangularGroup.diagGL_mem_normalizer t)) _).1 this
  simpa [mul_assoc] using this

end Field

section CornerRank

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The corner ranks are constant on the double cosets of the group of invertible upper triangular
matrices. -/
theorem cornerRank_mul_mul {b b' : GL (Fin n) k} (hb : b ∈ upperTriangularGroup (Fin n) k)
    (hb' : b' ∈ upperTriangularGroup (Fin n) k) (g : GL (Fin n) k) (i j : Fin (n + 1)) :
    ((b * g * b' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).cornerRank i j =
      (g : Matrix (Fin n) (Fin n) k).cornerRank i j := by
  have hB {b : GL (Fin n) k} (hb : b ∈ upperTriangularGroup (Fin n) k) :=
    UpperTriangularGroup.mem_iff.1 hb
  rcases subsingleton_or_nontrivial k with _ | _
  · rw [Subsingleton.elim ((b * g * b' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) g]
  refine le_antisymm ?_ ?_
  · simpa only [Units.val_mul] using cornerRank_mul_mul_le (hB hb) (hB hb') i j
  · have := cornerRank_mul_mul_le (A := ((b * g * b' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
      (hB (inv_mem hb)) (hB (inv_mem hb')) i j
    simpa only [← Units.val_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using this

/-- The corner ranks of the permutation matrix `P_w` count the `a ≥ i` with `w⁻¹ a < j`. -/
theorem cornerRank_permutationGL [Nontrivial k] (w : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k).cornerRank i j =
      #{a : Fin n | i ≤ a.castSucc ∧ (w.symm a).castSucc < j} := by
  classical
  let q (b : Fin n) : k := if b.castSucc < j then 1 else 0
  have h : (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k) * diagonal q =
      diagonal (fun a ↦ q (w.symm a)) * (permutationGL (k := k) w : Matrix (Fin n) (Fin n) k) := by
    ext a b
    by_cases hab : w.symm a = b <;>
      simp [mul_diagonal, diagonal_mul, PEquiv.toMatrix_apply, hab]
  rw [cornerRank, Matrix.mul_assoc, h, ← Matrix.mul_assoc, diagonal_mul_diagonal,
    rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (permutationGL w).isUnit)]
  refine Eq.trans ?_ ((rank_diagonal_indicator_one (K := k)
    {a : Fin n | i ≤ a.castSucc ∧ (w.symm a).castSucc < j}).trans (Fintype.card_subtype _))
  congr 2
  ext a
  by_cases h₁ : i ≤ a.castSucc <;> by_cases h₂ : (w.symm a).castSucc < j <;> simp [q, h₁, h₂]

/-- A permutation `w` is determined by the numbers of `a ≥ i` with `w⁻¹ a < j`. -/
private theorem perm_eq_of_card_eq {w w' : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin (n + 1), #{a : Fin n | i ≤ a.castSucc ∧ (w.symm a).castSucc < j} =
      #{a : Fin n | i ≤ a.castSucc ∧ (w'.symm a).castSucc < j}) : w = w' := by
  -- `w⁻¹ a < j` says that the count drops when the threshold `i` passes `a`
  have key (w : Equiv.Perm (Fin n)) (a : Fin n) (j : Fin (n + 1)) :
      #{b : Fin n | a.castSucc ≤ b.castSucc ∧ (w.symm b).castSucc < j} =
        #{b : Fin n | a.succ ≤ b.castSucc ∧ (w.symm b).castSucc < j} +
          if (w.symm a).castSucc < j then 1 else 0 := by
    have hite := Finset.sum_ite_eq' univ a fun b ↦ if (w.symm b).castSucc < j then 1 else 0
    rw [ite_eq_left (mem_univ a)] at hite
    rw [card_filter, card_filter, ← hite, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [hab, hab.le, hab.ne']
    · simp
    · simp [hab.not_ge, hab.not_gt, hab.ne]
  have hiff (a : Fin n) (j : Fin (n + 1)) :
      (w.symm a).castSucc < j ↔ (w'.symm a).castSucc < j := by
    have := h a.castSucc j
    rw [key w, key w', h a.succ j] at this
    split_ifs at this <;> omega
  refine Equiv.symm_bijective.injective (Equiv.ext fun a ↦ le_antisymm ?_ ?_)
  · exact Fin.castSucc_lt_succ_iff.1 ((hiff a _).2 Fin.castSucc_lt_succ)
  · exact Fin.castSucc_lt_succ_iff.1 ((hiff a _).1 Fin.castSucc_lt_succ)

/-- If `b₁ P_w b₂` and `b₁' P_w' b₂'`, with upper triangular `b₁, b₂, b₁', b₂'`, have the same
corner ranks, then `w = w'`. -/
theorem perm_eq_of_cornerRank_eq [Nontrivial k] {w w' : Equiv.Perm (Fin n)}
    {b₁ b₂ b₁' b₂' : GL (Fin n) k}
    (hb₁ : b₁ ∈ upperTriangularGroup (Fin n) k) (hb₂ : b₂ ∈ upperTriangularGroup (Fin n) k)
    (hb₁' : b₁' ∈ upperTriangularGroup (Fin n) k) (hb₂' : b₂' ∈ upperTriangularGroup (Fin n) k)
    (h : ∀ i j, ((b₁ * permutationGL w * b₂ : GL (Fin n) k) :
        Matrix (Fin n) (Fin n) k).cornerRank i j =
      ((b₁' * permutationGL w' * b₂' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).cornerRank i j) :
    w = w' :=
  perm_eq_of_card_eq fun i j ↦ by
    simpa only [cornerRank_mul_mul hb₁ hb₂, cornerRank_mul_mul hb₁' hb₂',
      cornerRank_permutationGL] using h i j

end CornerRank

end TauCeti
