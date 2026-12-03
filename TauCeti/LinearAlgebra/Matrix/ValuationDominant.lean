/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Sign

/-!
# Valuation-diagonally dominant matrices

Over a ring `R` with a valuation `v : Valuation R Γ₀`, a matrix `A : Matrix n n R` is **strictly
row-diagonally dominant** if `v (A i j) < v (A i i)` for all `i ≠ j`. At a maximizing index `p` of
`v (x j)`, ultrametric dominance yields `v ((A *ᵥ x) p) = v (A p p) * v (x p)`
(`Valuation.map_mulVec_of_forall_lt`), uniform bounds (`Valuation.mul_le_of_forall_map_mulVec_le`),
kernel vanishing (`Valuation.map_eq_zero_of_map_mulVec_eq_zero`,
`Valuation.mulVec_injective_of_forall_lt_diag`), and the ultrametric Levy–Desplanques identity
`v A.det = ∏ i, v (A i i)` (`Valuation.map_det_of_forall_lt_diag`,
`Valuation.det_ne_zero_of_forall_lt_diag`). For `z • 1 + u` with `v (u i j) < v z`, this gives
shifted-scalar integrality descent (`Valuation.map_mul_le_of_map_mul_add_mulVec_le`,
`Valuation.le_one_of_map_mul_add_mulVec_le_one`,
`Valuation.forall_le_one_of_map_mul_add_mulVec_le_one`) and `Valuation.map_det_smul_one_add`.

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), `src/Lib/GaloisRep/Main/ThetaLift.lean` (`mem_Ô_of_mul_add_sum_mem_Ô`).
-/

public section

open Matrix

namespace Valuation

section ShiftDiag

variable {R Γ₀ n : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] [DecidableEq n]

/-- If `v (u i i) < v z`, then the `(i, i)` entry of `z • 1 + u` has valuation `v z`. -/
theorem map_smul_one_add_diag (v : Valuation R Γ₀) {z : R} {u : Matrix n n R} {i : n}
    (hu : v (u i i) < v z) : v ((z • (1 : Matrix n n R) + u) i i) = v z := by
  simpa [Matrix.one_apply] using v.map_add_eq_of_lt_left hu

/-- If `v (u i j) < v z` for all `i, j`, then `z • 1 + u` is strictly row-diagonally dominant. -/
theorem map_smul_one_add_lt_diag (v : Valuation R Γ₀) {z : R} {u : Matrix n n R}
    (hu : ∀ i j, v (u i j) < v z) {i j : n} (hij : i ≠ j) :
    v ((z • (1 : Matrix n n R) + u) i j) < v ((z • (1 : Matrix n n R) + u) i i) := by
  rw [v.map_smul_one_add_diag (hu i i)]; simpa [Matrix.one_apply, hij] using hu i j

end ShiftDiag

section Ring

variable {R Γ₀ n : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] [Fintype n]

/-- At a row `p` where `A` is strictly diagonally dominant and `x` attains its maximum valuation,
`v ((A *ᵥ x) p) = v (A p p) * v (x p)`. -/
theorem map_mulVec_of_forall_lt (v : Valuation R Γ₀) {A : Matrix n n R} {x : n → R} {p : n}
    (hdom : ∀ j, j ≠ p → v (A p j) < v (A p p)) (hmax : ∀ j, v (x j) ≤ v (x p)) :
    v ((A *ᵥ x) p) = v (A p p) * v (x p) := by
  classical
  rcases eq_or_ne (v (x p)) 0 with hxp | hxp
  · rw [hxp, mul_zero, mulVec, dotProduct]
    exact le_antisymm (v.map_sum_le fun j _ ↦ by
      rw [map_mul, le_antisymm ((hmax j).trans_eq hxp) zero_le, mul_zero]) zero_le
  · rw [mulVec, dotProduct, ← map_mul]
    refine v.map_sum_eq_of_lt (Finset.mem_univ p) fun j hj ↦ ?_
    rw [map_mul, map_mul]
    exact (mul_le_mul_right (hmax j) _).trans_lt
      (mul_lt_mul_of_pos_right (hdom j (by simpa using hj)) (pos_iff_ne_zero.mpr hxp))

/-- If `A` is strictly row-diagonally dominant with `c ≤ v (A i i)` and `v ((A *ᵥ x) i) ≤ b`,
then `c * v (x i) ≤ b` for all `i`. -/
theorem mul_le_of_forall_map_mulVec_le (v : Valuation R Γ₀) {A : Matrix n n R} {x : n → R}
    {c b : Γ₀} (hdom : ∀ i j, i ≠ j → v (A i j) < v (A i i)) (hc : ∀ i, c ≤ v (A i i))
    (hb : ∀ i, v ((A *ᵥ x) i) ≤ b) (i : n) : c * v (x i) ≤ b := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v (x j)) ⟨i, Finset.mem_univ i⟩
  exact ((mul_le_mul_right (hp i (Finset.mem_univ i)) c).trans (mul_le_mul_left (hc p) _)).trans
    ((v.map_mulVec_of_forall_lt (fun j hj ↦ hdom p j hj.symm)
      (fun j ↦ hp j (Finset.mem_univ j))).symm.trans_le (hb p))

/-- If `A` is strictly row-diagonally dominant with `v (A i i) ≠ 0` and `v ((A *ᵥ x) i) = 0`,
then `v (x i) = 0` for all `i`. -/
theorem map_eq_zero_of_map_mulVec_eq_zero (v : Valuation R Γ₀) {A : Matrix n n R} {x : n → R}
    (hdom : ∀ i j, i ≠ j → v (A i j) < v (A i i)) (hpos : ∀ i, v (A i i) ≠ 0)
    (hx : ∀ i, v ((A *ᵥ x) i) = 0) (i : n) : v (x i) = 0 := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v (x j)) ⟨i, Finset.mem_univ i⟩
  have hmul : v (A p p) * v (x p) = 0 := (v.map_mulVec_of_forall_lt (fun j hj ↦ hdom p j hj.symm)
    (fun j ↦ hp j (Finset.mem_univ j))).symm.trans (hx p)
  exact le_antisymm ((hp i (Finset.mem_univ i)).trans_eq
    ((mul_eq_zero.mp hmul).resolve_left (hpos p))) zero_le

/-- Over a division ring, a strictly row-diagonally dominant matrix with nonzero diagonal entries
induces an injective map `A.mulVec`. -/
theorem mulVec_injective_of_forall_lt_diag {K : Type*} [DivisionRing K] (v : Valuation K Γ₀)
    {A : Matrix n n K} (hdom : ∀ i j, i ≠ j → v (A i j) < v (A i i)) (hpos : ∀ i, A i i ≠ 0) :
    Function.Injective A.mulVec := fun x y hxy ↦ funext fun i ↦ by
  rw [← sub_eq_zero, ← v.zero_iff]
  exact v.map_eq_zero_of_map_mulVec_eq_zero (x := x - y) hdom
    (fun j ↦ v.ne_zero_iff.mpr (hpos j)) (fun j ↦ by simp [mulVec_sub, hxy]) i

/-- If `v (u i j) < v z` and `v (z * x i + (u *ᵥ x) i) ≤ b`, then `v (z * x i) ≤ b`. -/
theorem map_mul_le_of_map_mul_add_mulVec_le (v : Valuation R Γ₀) {z : R} {u : Matrix n n R}
    {x : n → R} {b : Γ₀} (hu : ∀ i j, v (u i j) < v z)
    (hb : ∀ i, v (z * x i + (u *ᵥ x) i) ≤ b) (i : n) : v (z * x i) ≤ b := by
  classical
  rw [map_mul]
  exact v.mul_le_of_forall_map_mulVec_le (A := z • 1 + u)
    (fun _ _ hjk ↦ v.map_smul_one_add_lt_diag hu hjk)
    (fun j ↦ (v.map_smul_one_add_diag (hu j j)).ge)
    (fun j ↦ by simpa [add_mulVec, smul_mulVec, one_mulVec] using hb j) i

/-- If `1 < v z`, `v (u i j) ≤ 1`, and `v (z * x i + (u *ᵥ x) i) ≤ 1`, then `v (x i) ≤ 1`. -/
theorem le_one_of_map_mul_add_mulVec_le_one (v : Valuation R Γ₀) {z : R} {u : Matrix n n R}
    {x : n → R} (hz : 1 < v z) (hu : ∀ i j, v (u i j) ≤ 1)
    (hb : ∀ i, v (z * x i + (u *ᵥ x) i) ≤ 1) (i : n) : v (x i) ≤ 1 :=
  ((one_mul _).symm.trans_le (mul_le_mul_left hz.le _)).trans
    ((map_mul v z (x i)).symm.trans_le
      (v.map_mul_le_of_map_mul_add_mulVec_le (fun j k ↦ (hu j k).trans_lt hz) hb i))

/-- Family-of-valuations integrality descent: if `v w (x i) ≤ 1` whenever `v w z ≤ 1`, and at every
`w` both `u` and `z * x i + (u *ᵥ x) i` have valuation `≤ 1`, then `v w (x i) ≤ 1` everywhere. -/
theorem forall_le_one_of_map_mul_add_mulVec_le_one {ι : Type*} (v : ι → Valuation R Γ₀) {z : R}
    {u : Matrix n n R} {x : n → R} (hsmall : ∀ w, v w z ≤ 1 → ∀ i, v w (x i) ≤ 1)
    (hu : ∀ w i j, v w (u i j) ≤ 1) (hb : ∀ w i, v w (z * x i + (u *ᵥ x) i) ≤ 1)
    (w : ι) (i : n) : v w (x i) ≤ 1 :=
  (le_or_gt (v w z) 1).elim (fun hw ↦ hsmall w hw i)
    (fun hw ↦ (v w).le_one_of_map_mul_add_mulVec_le_one hw (hu w) (hb w) i)

end Ring

section CommRing

variable {R Γ₀ n : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] [Fintype n]
  [DecidableEq n]

/-- **Ultrametric Levy–Desplanques theorem**: for a strictly row-diagonally dominant matrix `A`
under a valuation `v`, `v A.det = ∏ i, v (A i i)`. -/
theorem map_det_of_forall_lt_diag (v : Valuation R Γ₀) {A : Matrix n n R}
    (hdom : ∀ i j, i ≠ j → v (A i j) < v (A i i)) : v A.det = ∏ i, v (A i i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp_rw [Matrix.transpose_apply]
  have hterm (σ : Equiv.Perm n) : v (Equiv.Perm.sign σ • ∏ i, A i (σ i)) = ∏ i, v (A i (σ i)) := by
    rw [← map_prod]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h1 : v (Equiv.Perm.sign (1 : Equiv.Perm n) • ∏ i, A i ((1 : Equiv.Perm n) i)) =
      ∏ i, v (A i i) := by simp
  rw [← h1]
  refine v.map_sum_eq_of_lt (Finset.mem_univ (1 : Equiv.Perm n)) fun σ hσ ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i, σ i ≠ i :=
    Function.ne_iff.mp (Equiv.coe_fn_injective.ne (by simpa using hσ))
  have hpos (i : n) : 0 < v (A i i) := (eq_or_ne i i₀).elim
    (fun hi ↦ hi ▸ zero_le.trans_lt (hdom i₀ (σ i₀) hi₀.symm))
    (fun hi ↦ zero_le.trans_lt (hdom i i₀ hi))
  have hle (i : n) : v (A i (σ i)) ≤ v (A i i) :=
    (eq_or_ne (σ i) i).elim (fun h ↦ by rw [h]) (fun h ↦ (hdom i (σ i) h.symm).le)
  rw [hterm σ, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  exact (mul_le_mul_right (Finset.prod_le_prod fun i _ ↦ hle i) _).trans_lt
    (mul_lt_mul_of_pos_right (hdom i₀ (σ i₀) hi₀.symm)
      (pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne')))

/-- If `v (u i j) < v z` for all `i, j`, then `v (z • 1 + u).det = v z ^ Fintype.card n`. -/
theorem map_det_smul_one_add (v : Valuation R Γ₀) {z : R} {u : Matrix n n R}
    (hu : ∀ i j, v (u i j) < v z) : v (z • 1 + u).det = v z ^ Fintype.card n := by
  rw [v.map_det_of_forall_lt_diag (A := z • 1 + u) fun _ _ ↦ v.map_smul_one_add_lt_diag hu]
  simp_rw [v.map_smul_one_add_diag (hu _ _)]; simp

/-- A strictly row-diagonally dominant matrix with nonzero diagonal valuations has `A.det ≠ 0`. -/
theorem det_ne_zero_of_forall_lt_diag (v : Valuation R Γ₀) {A : Matrix n n R}
    (hdom : ∀ i j, i ≠ j → v (A i j) < v (A i i)) (hpos : ∀ i, v (A i i) ≠ 0) : A.det ≠ 0 :=
  fun hdet ↦ Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hpos i) <| by
    rw [← v.map_det_of_forall_lt_diag hdom, hdet, map_zero]

end CommRing

end Valuation
