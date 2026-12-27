/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Multiplicity
public import TauCeti.LinearAlgebra.Matrix.EntryFiltration
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence

/-!
# The radical filtration of the standard Iwahori order

Let `R` be a commutative ring and `ϖ` an element of `R`. The matrices in `M_m(R)` which are upper
triangular modulo `ϖ` form a ring, the standard Iwahori order. When `R` is a discrete valuation
ring with uniformizer `ϖ`, the powers of its Jacobson radical are the subgroups

`J_k = {x | ϖ ^ ⌈(k + i - j) / m⌉ ∣ x i j for all i, j}`,

and `J_m = ϖ J_0`. This file defines the subgroups `J_k = Matrix.iwahoriFiltration ϖ m k` for all
integers `k` and any `ϖ`, together with the largest level `Matrix.iwahoriOrder ϖ x` containing a
matrix `x`, which is the minimum of the numbers `m v(x i j) + j - i`, for `v` the multiplicity
of `ϖ`.

For `m = 2` the filtration starts with the matrices of the forms

`(R, R; ϖR, R) ⊇ (ϖR, R; ϖR, ϖR) ⊇ (ϖR, ϖR; ϖ²R, ϖR) ⊇ ⋯`.

The invertible matrices congruent to `1` modulo `J_1` are those which are upper unitriangular
modulo `ϖ`. For `R` the ring of integers of a local field they form the pro-`p` Iwahori subgroup
of `GL_m(R)`, and the filtration measures the depth of its elements.

## Main results

* `Matrix.mem_iwahoriFiltration_iff`, `Matrix.mem_iwahoriFiltration_iff_le_emultiplicity`:
  membership in terms of the entries.
* `Matrix.mul_mem_iwahoriFiltration`: `J_k J_l ⊆ J_(k + l)`.
* `Matrix.smul_mem_iwahoriFiltration_add_iff`, `Matrix.exists_smul_eq_of_mem_iwahoriFiltration`:
  multiplication by `ϖ` identifies `J_k` with `J_(k + m)`.
* `Matrix.natCast_le_iwahoriOrder_iff`: `k ≤ iwahoriOrder ϖ x` exactly when `x ∈ J_k`, for `k ≠ 0`.
* `TauCeti.coe_sub_one_mem_iwahoriFiltration_one_iff`: the invertible matrices congruent to `1`
  modulo `J_1` are those which are upper unitriangular modulo `ϖ`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §12.
* M. Lazard, *Groupes analytiques p-adiques*, III.3.2.7.
-/

public section

open Ideal

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The filtration `d ↦ ϖ ^ ⌈d / m⌉ R` of `R` indexed by the integers, equal to `R` for `d ≤ 0`. -/
private def iwahoriLevel (ϖ : R) (m : ℕ) (d : ℤ) : AddSubgroup R :=
  (span {ϖ ^ ((d + m - 1) / m).toNat}).toAddSubgroup

private theorem mem_iwahoriLevel {ϖ : R} {m : ℕ} {d : ℤ} {x : R} :
    x ∈ iwahoriLevel ϖ m d ↔ ϖ ^ ((d + m - 1) / m).toNat ∣ x :=
  mem_span_singleton

private theorem toNat_ediv_le_iff {m : ℕ} (hm : 0 < m) {d : ℤ} {n : ℕ} :
    ((d + m - 1) / m).toNat ≤ n ↔ d ≤ m * n := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  rw [Int.toNat_le, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hm']
  constructor <;> intro h <;> linarith

private theorem toNat_ediv_mono {m : ℕ} {d e : ℤ} (h : d ≤ e) :
    ((d + m - 1) / m).toNat ≤ ((e + m - 1) / m).toNat := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · exact Int.toNat_le_toNat (Int.ediv_le_ediv (by exact_mod_cast hm) (by linarith))

private theorem toNat_ediv_of_pos {m : ℕ} {d : ℤ} (h0 : 0 < d) (hd : d ≤ m) :
    ((d + m - 1) / m).toNat = 1 := by
  have hm : 0 < m := by omega
  refine le_antisymm ((toNat_ediv_le_iff hm).mpr (by simpa using hd)) ?_
  by_contra! h
  exact h0.not_ge (by simpa using (toNat_ediv_le_iff (n := 0) hm).mp (Nat.lt_succ_iff.mp h))

private theorem toNat_ediv_of_nonpos {m : ℕ} (hm : 0 < m) {d : ℤ} (hd : d ≤ 0) :
    ((d + m - 1) / m).toNat = 0 :=
  Nat.le_zero.mp ((toNat_ediv_le_iff hm).mpr (by simpa using hd))

private theorem iwahoriLevel_antitone (ϖ : R) (m : ℕ) : Antitone (iwahoriLevel ϖ m) :=
  fun _ _ h _ hx ↦ mem_iwahoriLevel.mpr
    ((pow_dvd_pow ϖ (toNat_ediv_mono h)).trans (mem_iwahoriLevel.mp hx))

private instance (ϖ : R) (m : ℕ) : SetLike.GradedOne (iwahoriLevel ϖ m) where
  one_mem := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [mem_iwahoriLevel]
    · rw [mem_iwahoriLevel, Nat.le_zero.mp ((toNat_ediv_le_iff hm).mpr (by simp)), pow_zero]

private instance (ϖ : R) (m : ℕ) : SetLike.GradedMul (iwahoriLevel ϖ m) where
  mul_mem d e x y hx hy := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [mem_iwahoriLevel]
    rw [mem_iwahoriLevel] at hx hy ⊢
    refine (pow_dvd_pow ϖ ((toNat_ediv_le_iff hm).mpr ?_)).trans
      ((pow_add ϖ _ _).symm ▸ mul_dvd_mul hx hy)
    have hd := (toNat_ediv_le_iff (d := d) hm).mp le_rfl
    have he := (toNat_ediv_le_iff (d := e) hm).mp le_rfl
    push_cast at hd he ⊢
    linarith

/-- The `k`-th term `J_k` of the radical filtration of the standard Iwahori order in `M_m(R)`:
the matrices `x` with `ϖ ^ ⌈(k + i - j) / m⌉ ∣ x i j` for all `i` and `j`. -/
def iwahoriFiltration (ϖ : R) (m : ℕ) (k : ℤ) : AddSubgroup (Matrix (Fin m) (Fin m) R) :=
  entryFiltration (iwahoriLevel ϖ m) (fun i ↦ (i : ℤ)) (fun j ↦ (j : ℤ)) k

variable {ϖ : R} {m : ℕ} {k l : ℤ} {x y : Matrix (Fin m) (Fin m) R}

/-- Entrywise membership in the Iwahori filtration. The exponent is the integer
`⌈(k + i - j) / m⌉`, truncated at `0`. -/
theorem mem_iwahoriFiltration_iff :
    x ∈ iwahoriFiltration ϖ m k ↔
      ∀ i j : Fin m, ϖ ^ ((k + i - j + m - 1) / m).toNat ∣ x i j := by
  simp only [iwahoriFiltration, mem_entryFiltration_iff, mem_iwahoriLevel]

/-- Membership in the Iwahori filtration in terms of the multiplicities of `ϖ` in the entries. -/
theorem mem_iwahoriFiltration_iff_le_emultiplicity {k : ℕ} :
    x ∈ iwahoriFiltration ϖ m k ↔
      ∀ i j : Fin m, (k + i : ℕ∞) ≤ m * emultiplicity ϖ (x i j) + j := by
  rw [mem_iwahoriFiltration_iff]
  refine forall₂_congr fun i j ↦ ?_
  have hm : 0 < m := i.pos
  rw [pow_dvd_iff_le_emultiplicity]
  cases h : emultiplicity ϖ (x i j) with
  | top => simp [ENat.mul_top (by exact_mod_cast hm.ne' : (m : ℕ∞) ≠ 0)]
  | coe n =>
    rw [Nat.cast_le, toNat_ediv_le_iff hm, sub_le_iff_le_add]
    norm_cast

variable (ϖ m) in
theorem iwahoriFiltration_antitone : Antitone (iwahoriFiltration ϖ m) :=
  antitone_entryFiltration (iwahoriLevel_antitone ϖ m) _ _

variable (ϖ m) in
theorem one_mem_iwahoriFiltration_zero : (1 : Matrix (Fin m) (Fin m) R) ∈
    iwahoriFiltration ϖ m 0 :=
  one_mem_entryFiltration _

/-- The levels of the Iwahori filtration add under multiplication. -/
theorem mul_mem_iwahoriFiltration (hx : x ∈ iwahoriFiltration ϖ m k)
    (hy : y ∈ iwahoriFiltration ϖ m l) : x * y ∈ iwahoriFiltration ϖ m (k + l) :=
  mul_mem_entryFiltration hx hy

theorem pow_mem_iwahoriFiltration (hx : x ∈ iwahoriFiltration ϖ m k) (n : ℕ) :
    x ^ n ∈ iwahoriFiltration ϖ m (n * k) := by
  induction n with
  | zero => simpa using one_mem_iwahoriFiltration_zero ϖ m
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_iwahoriFiltration ih hx

/-- The exponents of consecutive periods differ by one. -/
private theorem toNat_ediv_add {k : ℕ} (i j : Fin m) :
    (((k + m : ℕ) + i - j + m - 1 : ℤ) / m).toNat =
      ((k + i - j + m - 1 : ℤ) / m).toNat + 1 := by
  have hm : (0 : ℤ) < m := by exact_mod_cast i.pos
  have h : ((k + m : ℕ) + i - j + m - 1 : ℤ) = (k + i - j + m - 1) + m := by push_cast; ring
  have h0 : (0 : ℤ) ≤ (k + i - j + m - 1) / m := Int.ediv_nonneg (by omega) hm.le
  rw [h, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hm.ne']
  omega

/-- If `ϖ` is not a zero divisor, multiplication by `ϖ` raises the level by exactly `m`. -/
theorem smul_mem_iwahoriFiltration_add_iff (hϖ : ϖ ∈ nonZeroDivisors R) {k : ℕ} :
    ϖ • x ∈ iwahoriFiltration ϖ m (k + m : ℕ) ↔ x ∈ iwahoriFiltration ϖ m k := by
  simp only [mem_iwahoriFiltration_iff, toNat_ediv_add, Matrix.smul_apply, smul_eq_mul, pow_succ']
  exact forall₂_congr fun _ _ ↦ (isRegular_iff_mem_nonZeroDivisors.mpr hϖ).left.dvd_cancel_left

/-- Multiplication by `ϖ` raises the level by at least `m`. -/
theorem smul_mem_iwahoriFiltration_add {k : ℕ} (hx : x ∈ iwahoriFiltration ϖ m k) :
    ϖ • x ∈ iwahoriFiltration ϖ m (k + m : ℕ) := by
  rw [mem_iwahoriFiltration_iff] at hx ⊢
  intro i j
  rw [toNat_ediv_add, Matrix.smul_apply, smul_eq_mul, pow_succ']
  exact mul_dvd_mul_left ϖ (hx i j)

/-- Every matrix of level `k + m` is `ϖ` times a matrix of level `k`. -/
theorem exists_smul_eq_of_mem_iwahoriFiltration {k : ℕ}
    (hx : x ∈ iwahoriFiltration ϖ m (k + m : ℕ)) :
    ∃ y ∈ iwahoriFiltration ϖ m k, ϖ • y = x := by
  simp only [mem_iwahoriFiltration_iff, toNat_ediv_add, pow_succ'] at hx
  choose y hy using hx
  refine ⟨of fun i j ↦ ϖ ^ ((k + i - j + m - 1 : ℤ) / m).toNat * y i j,
    mem_iwahoriFiltration_iff.mpr fun i j ↦ dvd_mul_right _ _, ?_⟩
  ext i j
  rw [Matrix.smul_apply, of_apply, smul_eq_mul, hy, mul_assoc]

/-- The entries of a matrix of level `m n` are divisible by `ϖ ^ n`. -/
theorem pow_dvd_apply_of_mem_iwahoriFiltration {n : ℕ}
    (hx : x ∈ iwahoriFiltration ϖ m (m * n : ℕ)) (i j : Fin m) : ϖ ^ n ∣ x i j := by
  refine (pow_dvd_pow ϖ ?_).trans (mem_iwahoriFiltration_iff.mp hx i j)
  have h := (toNat_ediv_le_iff i.pos).mp (le_refl (((m * n : ℕ) + i - j + m - 1 : ℤ) / m).toNat)
  have h' : (m : ℤ) * n < m * ((((m * n : ℕ) + i - j + m - 1 : ℤ) / m).toNat + 1 : ℕ) := by
    push_cast at h ⊢
    linarith [show ((j : ℕ) : ℤ) < m by exact_mod_cast j.isLt, show (0 : ℤ) ≤ (i : ℕ) by positivity]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast lt_of_mul_lt_mul_left h' (by positivity))

/-- A matrix with entries divisible by `ϖ ^ (k + 1)` has level `k`. -/
theorem mem_iwahoriFiltration_of_forall_pow_succ_dvd {k : ℕ}
    (hx : ∀ i j, ϖ ^ (k + 1) ∣ x i j) : x ∈ iwahoriFiltration ϖ m k := by
  refine mem_iwahoriFiltration_iff.mpr fun i j ↦ (pow_dvd_pow ϖ ?_).trans (hx i j)
  rw [toNat_ediv_le_iff i.pos]
  have hi : ((i : ℕ) : ℤ) < m := by exact_mod_cast i.isLt
  push_cast
  nlinarith [show (0 : ℤ) ≤ (j : ℕ) by positivity, show (0 : ℤ) ≤ (i : ℕ) by positivity]

/-- The matrices congruent to `1` modulo the first step of the filtration are those which are
upper unitriangular modulo `ϖ`. -/
theorem sub_one_mem_iwahoriFiltration_one_iff :
    x - 1 ∈ iwahoriFiltration ϖ m 1 ↔
      (∀ ⦃i j⦄, j < i → x i j ∈ span {ϖ}) ∧ ∀ i, x i i - 1 ∈ span {ϖ} := by
  simp only [mem_iwahoriFiltration_iff, mem_span_singleton]
  constructor
  · refine fun h ↦ ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · simpa [toNat_ediv_of_pos (m := m) (d := 1 + i - j) (by omega) (by omega),
        Matrix.one_apply_ne hji.ne'] using h i j
    · have hi := h i i
      rw [toNat_ediv_of_pos (by omega) (by omega), pow_one] at hi
      simpa using hi
  · rintro ⟨hlow, hdiag⟩ i j
    rcases lt_trichotomy j i with h | rfl | h
    · rw [toNat_ediv_of_pos (by omega) (by omega), pow_one]
      simpa [Matrix.one_apply_ne h.ne'] using hlow h
    · rw [toNat_ediv_of_pos (by omega) (by omega), pow_one]
      simpa using hdiag j
    · rw [toNat_ediv_of_nonpos (by omega) (by omega), pow_zero]
      exact one_dvd _

/-! ### The order of a matrix -/

/-- The order of a matrix for the Iwahori filtration: the minimum of `m v(x i j) + j - i` over all
entries, where `v` is the multiplicity of `ϖ`. It is the largest level containing `x`
(`Matrix.natCast_le_iwahoriOrder_iff`), and is `0` when `x` is in no positive level. -/
noncomputable def iwahoriOrder (ϖ : R) (x : Matrix (Fin m) (Fin m) R) : ℕ∞ :=
  ⨅ (i : Fin m) (j : Fin m), (m * emultiplicity ϖ (x i j) + j - i)

theorem iwahoriOrder_def (ϖ : R) (x : Matrix (Fin m) (Fin m) R) :
    iwahoriOrder ϖ x =
      ⨅ (i : Fin m) (j : Fin m), (m * emultiplicity ϖ (x i j) + j - i : ℕ∞) :=
  (rfl)

/-- A positive integer is at most the order of `x` exactly when `x` lies in that level. -/
theorem natCast_le_iwahoriOrder_iff {k : ℕ} (hk : k ≠ 0) :
    (k : ℕ∞) ≤ iwahoriOrder ϖ x ↔ x ∈ iwahoriFiltration ϖ m k := by
  rw [iwahoriOrder_def, mem_iwahoriFiltration_iff_le_emultiplicity]
  simp only [le_iInf_iff]
  refine forall₂_congr fun i j ↦ ?_
  cases m * emultiplicity ϖ (x i j) + (j : ℕ∞) with
  | top => simp
  | coe a =>
    norm_cast
    omega

/-- If `R` is `ϖ`-adically separated, only the zero matrix has infinite order. -/
theorem iwahoriOrder_eq_top_iff [IsHausdorff (span {ϖ}) R] : iwahoriOrder ϖ x = ⊤ ↔ x = 0 := by
  constructor
  · intro h
    ext i j
    refine IsHausdorff.haus ‹_› _ fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, span_singleton_pow, mem_span_singleton]
    have hx : x ∈ iwahoriFiltration ϖ m (m * (n + 1) : ℕ) :=
      (natCast_le_iwahoriOrder_iff (mul_ne_zero i.pos.ne' n.succ_ne_zero)).mp (h ▸ le_top)
    exact (pow_dvd_pow ϖ n.le_succ).trans (pow_dvd_apply_of_mem_iwahoriFiltration hx i j)
  · rintro rfl
    exact ENat.eq_top_iff_forall_ge.mpr fun k ↦
      ((Nat.cast_le.mpr k.le_succ).trans
        ((natCast_le_iwahoriOrder_iff k.succ_ne_zero).mpr (zero_mem _)))

end Matrix

namespace TauCeti

open Matrix

variable {R : Type*} [CommRing R] {ϖ : R} {m : ℕ} {g : GL (Fin m) R}

/-- An invertible matrix lies in the Iwahori order exactly when it is upper triangular
modulo `ϖ`. -/
theorem coe_mem_iwahoriFiltration_zero_iff :
    (g : Matrix (Fin m) (Fin m) R) ∈ iwahoriFiltration ϖ m 0 ↔
      g ∈ upperTriangularCongruenceSubgroup (Fin m) (span {ϖ}) := by
  simp only [mem_iwahoriFiltration_iff, mem_upperTriangularCongruenceSubgroup_iff,
    mem_span_singleton]
  refine forall₂_congr fun i j ↦ ?_
  rcases lt_or_ge j i with h | h
  · rw [toNat_ediv_of_pos (by omega) (by omega), pow_one]
    simp [h]
  · rw [toNat_ediv_of_nonpos (by omega) (by omega), pow_zero]
    simp [h.not_gt]

/-- An invertible matrix is congruent to `1` modulo the first step of the Iwahori filtration
exactly when it is upper unitriangular modulo `ϖ`. -/
theorem coe_sub_one_mem_iwahoriFiltration_one_iff :
    (g : Matrix (Fin m) (Fin m) R) - 1 ∈ iwahoriFiltration ϖ m 1 ↔
      g ∈ upperUnitriangularCongruenceSubgroup (Fin m) (span {ϖ}) := by
  rw [sub_one_mem_iwahoriFiltration_one_iff, mem_upperUnitriangularCongruenceSubgroup_iff]

end TauCeti
