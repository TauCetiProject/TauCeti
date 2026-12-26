/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.VolterraCollocation
public import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Graded meshes for Volterra collocation

A solution with a weakly singular kernel of exponent `-α` typically varies like
`t^(1 - α)` near zero. The power mesh `tᵢ = T (i / N)^r` shortens the first few cells to
compensate for this loss of smoothness. The global width bound gives unique solvability
for all sufficiently large `N`. The local width bound controls the interpolation remainder
even when the highest derivative grows at the origin.

`ContDiffOn.exists_abs_sub_eval_le_gradedMesh` combines the inexact interpolation estimate
`ContDiffOn.abs_sub_eval_le_of_nodal_error_le` away from zero with the Lebesgue constant
bound on the first cell. The latter only needs a bound on variation from the initial value.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, (2.2.2), p. 83, and (6.2.31), p. 370.
-/

public section

noncomputable section

open Filter Set Polynomial

namespace TauCeti

/-- The power mesh with exponent `r` and `N` cells on `[0, T]`. -/
def gradedMesh (T r : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  T * ((j : ℝ) / N) ^ r

variable {T r : ℝ} {N : ℕ}

/-- The node with index `j` on a power mesh. -/
theorem gradedMesh_apply (T r : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    gradedMesh T r N j = T * ((j : ℝ) / N) ^ r := (rfl)

@[simp]
theorem gradedMesh_zero (T : ℝ) (hr : r ≠ 0) (N : ℕ) : gradedMesh T r N 0 = 0 := by
  simp [gradedMesh_apply, Real.zero_rpow hr]

@[simp]
theorem gradedMesh_last (T r : ℝ) (hN : N ≠ 0) : gradedMesh T r N (Fin.last N) = T := by
  simp [gradedMesh_apply, hN]

@[simp]
theorem gradedMesh_one (T : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    gradedMesh T 1 N j = T * (j / (N : ℝ)) := by
  simp [gradedMesh_apply]

/-- The width of each cell is bounded by the derivative of the grading map at the
right endpoint of the corresponding uniform cell, times the uniform step. -/
theorem gradedMesh_sub_le (hT : 0 ≤ T) (hr : 1 ≤ r) (i : Fin N) :
    gradedMesh T r N i.succ - gradedMesh T r N i.castSucc ≤
      T * r * (((i : ℝ) + 1) / N) ^ (r - 1) / N := by
  have h := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hr
    (u := (i : ℝ) / N) (v := ((i : ℝ) + 1) / N) (by positivity) (by positivity)
  simp only [gradedMesh_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  rw [← mul_sub, mul_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hT
  rw [← sub_div, sub_add_cancel_left] at h
  simp only [neg_div, mul_neg, ← mul_div_assoc, mul_one] at h
  linarith

/-- For `r ≥ 1` the graded mesh has maximum step at most `Tr/N`. -/
theorem isVolterraMesh_gradedMesh (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N) :
    IsVolterraMesh T (T * r / N) (gradedMesh T r N) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  refine isVolterraMesh_iff.mpr ⟨?_, gradedMesh_zero T hr₀.ne' N,
    gradedMesh_last T r hN.ne', fun i ↦ (gradedMesh_sub_le hT.le hr i).trans ?_⟩
  · intro i j hij
    simp only [gradedMesh_apply]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity)
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN₀) hr₀) hT
  · have hi : ((i : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN₀]
      exact_mod_cast i.isLt
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (by positivity) hi (sub_nonneg.mpr hr))) hN₀.le

/-- For fixed grading, sufficiently many cells ensure unique solvability of the weakly
singular collocation equations, uniformly in the right-hand side. -/
theorem eventually_existsUnique_volterraCollocation_gradedMesh {m : ℕ} (hm : 0 < m)
    (hT : 0 < T) (hr : 1 ≤ r) {α : ℝ} (hα : α < 1) {c : Fin m → ℝ}
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    {K : ℝ → ℝ → ℝ} (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∀ᶠ N : ℕ in atTop, ∀ g : ℝ → ℝ, ∃! p : Fin N → ℝ[X],
      IsVolterraCollocation (gradedMesh T r N) c (fun t s ↦ (t - s) ^ (-α) * K t s) g p := by
  obtain ⟨δ, hδ, hsol⟩ := existsUnique_volterraCollocation hm hα hc hc01 hK
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (T * r)).eventually_lt_const hδ] with N hN hstep g
  exact hsol g N _ _ (isVolterraMesh_gradedMesh hT hr hN) hstep

/-- Beyond the first cell, the relative step is at most `r 2^(r-1) / i`. -/
theorem gradedMesh_sub_le_mul_div (hT : 0 ≤ T) (hr : 1 ≤ r) (i : Fin N) (hi : 0 < i.val) :
    gradedMesh T r N i.succ - gradedMesh T r N i.castSucc ≤
      r * 2 ^ (r - 1) * gradedMesh T r N i.castSucc / i.val := by
  have hN : 0 < N := hi.trans i.isLt
  have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  have hbase : ((i : ℝ) + 1) / N ≤ 2 * (i.val / (N : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine (gradedMesh_sub_le hT hr i).trans ?_
  calc
    _ ≤ T * r * (2 * (i.val / (N : ℝ))) ^ (r - 1) / N := by
      have : 0 ≤ r := zero_le_one.trans hr
      have : 0 ≤ r - 1 := sub_nonneg.mpr hr
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_sub_one (by positivity :
        i.val / (N : ℝ) ≠ 0), gradedMesh_apply, Fin.val_castSucc]
      field_simp

/-- The step to the power `m` absorbs a derivative singularity of order `m - β` on every
cell with positive left endpoint. The resulting order is `min (rβ) m`, uniformly in the cell. -/
theorem gradedMesh_rpow_mul_sub_pow_le (hT : 0 < T) (hr : 1 ≤ r) (i : Fin N) (hi : 0 < i.val)
    (β : ℝ) (m : ℕ) :
    gradedMesh T r N i.castSucc ^ (β - m) *
        (gradedMesh T r N i.succ - gradedMesh T r N i.castSucc) ^ m ≤
      (r * 2 ^ (r - 1)) ^ m * T ^ β * (1 / N : ℝ) ^ min (r * β) m := by
  have hN := hi.trans i.isLt
  have ht := isVolterraMesh_gradedMesh hT hr hN
  have ha : 0 < gradedMesh T r N i.castSucc := by
    rw [gradedMesh_apply, Fin.val_castSucc]
    positivity
  have hbase : i.val / (N : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr i.isLt.le)
  have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  let A := r * 2 ^ (r - 1)
  let d := min (r * β) (m : ℝ)
  have hratio : (i.val / (N : ℝ)) ^ (r * β) / (i.val : ℝ) ^ m ≤ (1 / N : ℝ) ^ d := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (i.val / (N : ℝ)) ^ d :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase (min_le_left _ _)
      _ = (1 / N : ℝ) ^ d * (i.val : ℝ) ^ d := by
        rw [← Real.mul_rpow (by positivity) (by positivity), one_div, inv_mul_eq_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hi' (min_le_right _ _)).trans_eq
          (Real.rpow_natCast _ _)) (by positivity)
  calc
    _ ≤ gradedMesh T r N i.castSucc ^ (β - m) *
        (A * gradedMesh T r N i.castSucc / i.val) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht.sub_pos i).le
        (gradedMesh_sub_le_mul_div hT.le hr i hi) m) (by positivity)
    _ = A ^ m * gradedMesh T r N i.castSucc ^ β / (i.val : ℝ) ^ m := by
      rw [Real.rpow_sub ha, Real.rpow_natCast, div_pow, mul_pow]
      field_simp
    _ = A ^ m * T ^ β * ((i.val / (N : ℝ)) ^ (r * β) / (i.val : ℝ) ^ m) := by
      rw [gradedMesh_apply, Fin.val_castSucc, Real.mul_rpow hT.le (by positivity),
        ← Real.rpow_mul (by positivity)]
      ring
    _ ≤ _ := by
      have := zero_lt_one.trans_le hr
      exact mul_le_mul_of_nonneg_left hratio (by unfold A; positivity)

variable {β M B : ℝ} {m : ℕ} {c : Fin m → ℝ} {y : ℝ → ℝ}

open Finset

/-- On the initial cell use the oscillation at zero in place of a derivative bound. -/
private theorem first_cell_error_le (hT : 0 < T) (hr : 1 ≤ r) (hβ : 0 ≤ β)
    (hy : ∀ s ∈ Icc 0 T, |y s - y 0| ≤ B * s ^ β)
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    {i : Fin N} (hi : i.val = 0) {q : ℝ[X]} (hq : q.natDegree < m) {ε : ℝ}
    (he : ∀ j, |y (c j * gradedMesh T r N i.succ) -
      q.eval (c j * gradedMesh T r N i.succ)| ≤ ε)
    {s : ℝ} (hs : s ∈ Icc 0 (gradedMesh T r N i.succ)) :
    |y s - q.eval s| ≤ (1 + m * lebesgueConstant 0 1 univ c) * B *
      (T ^ β * (1 / N : ℝ) ^ min (r * β) m) + m * lebesgueConstant 0 1 univ c * ε := by
  have hN := Nat.zero_lt_of_lt i.isLt
  have ht := isVolterraMesh_gradedMesh hT hr hN
  have hb : 0 < gradedMesh T r N i.succ := by
    rw [gradedMesh_apply, Fin.val_succ]
    positivity
  have hB := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hy T ⟨hT.le, le_rfl⟩))
    (Real.rpow_pos_of_pos hT β)
  let D := B * (T ^ β * (1 / N : ℝ) ^ min (r * β) m)
  have hD (z : ℝ) (hz : z ∈ Icc 0 (gradedMesh T r N i.succ)) : |y z - y 0| ≤ D := by
    refine (hy z ⟨hz.1, hz.2.trans (ht.le _)⟩).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow hz.1 hz.2 hβ).trans ?_) hB)
    rw [gradedMesh_apply, Fin.val_succ, hi, zero_add, Nat.cast_one,
      Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hN)) (min_le_left _ _)) (by positivity)
  have hdeg : (C (y 0) - q).degree < (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]
    exact (degree_sub_le _ _).trans_lt (max_lt
      (degree_C_le.trans_lt (by exact_mod_cast Nat.zero_lt_of_lt hq))
      (degree_le_natDegree.trans_lt (by exact_mod_cast hq)))
  refine (abs_sub_le _ (y 0) _).trans ((add_le_add (hD s hs) ?_).trans_eq
    (show D + lebesgueConstant 0 1 univ c * (m • (D + ε)) = _ by
      rw [nsmul_eq_mul]; unfold D; ring))
  rw [← eval_C (a := y 0) (x := s), ← eval_sub]
  refine (abs_eval_le_lebesgueConstant_mul_sum_abs_eval hc.injOn hb hdeg hs).trans
    (mul_le_mul_of_nonneg_left ?_ lebesgueConstant_nonneg)
  refine (sum_le_card_nsmul _ _ (D + ε) fun j _ ↦ ?_).trans_eq (by simp)
  rw [zero_add, sub_zero, eval_sub, eval_C]
  exact (abs_sub_le _ (y (c j * gradedMesh T r N i.succ)) _).trans
    (add_le_add ((abs_sub_comm _ _).trans_le (hD _ ⟨mul_nonneg (hc01 j).1 hb.le,
      mul_le_of_le_one_left hb.le (hc01 j).2⟩)) (he j))

/-- Interpolation on a graded mesh with inexact nodal data. If the variation from zero
is `O(t^β)` and the `m`-th derivative is `O(t^(β-m))` away from zero, the error on each
closed cell is `O((T/N)^min(rβ,m))` plus the amplified nodal error on that cell.
The constant is independent of the cell, the polynomial, and the nodal tolerance. -/
theorem _root_.ContDiffOn.exists_abs_sub_eval_le_gradedMesh
    (hd : ContDiffOn ℝ m y (Ioc 0 T)) (hT : 0 < T) (hr : 1 ≤ r)
    (hβ : 0 ≤ β) (hβm : β ≤ m)
    (hy : ∀ s ∈ Icc 0 T, |y s - y 0| ≤ B * s ^ β)
    (hM : ∀ s ∈ Ioc 0 T, |iteratedDerivWithin m y (Ioc 0 T) s| ≤ M * s ^ (β - m))
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) :
    ∃ C ≥ 0, ∀ (N : ℕ) (i : Fin N),
      let a := gradedMesh T r N i.castSucc
      let b := gradedMesh T r N i.succ
      ∀ q : ℝ[X], q.natDegree < m → ∀ ε : ℝ,
        (∀ j, |y (a + c j * (b - a)) - q.eval (a + c j * (b - a))| ≤ ε) →
        ∀ s ∈ Icc a b, |y s - q.eval s| ≤
          C * (T / N) ^ min (r * β) m + m * lebesgueConstant 0 1 univ c * ε := by
  let d := min (r * β) (m : ℝ)
  let A := (1 + m * lebesgueConstant 0 1 univ c) * B
  let D := M / (m.factorial : ℝ) * (r * 2 ^ (r - 1)) ^ m
  let F := max A (max D 0)
  have : 0 ≤ F := le_max_of_le_right (le_max_right _ _)
  refine ⟨F * T ^ β / T ^ d, by positivity, ?_⟩
  intro N i a b q hq ε he s hs
  have hN := Nat.zero_lt_of_lt i.isLt
  have ht := isVolterraMesh_gradedMesh hT hr hN
  have hle {X : ℝ} (hX : X ≤ F) :
      X * (T ^ β * (1 / N : ℝ) ^ d) ≤ F * T ^ β / T ^ d * (T / N) ^ d := by
    refine (mul_le_mul_of_nonneg_right hX (by positivity)).trans_eq ?_
    rw [Real.div_rpow hT.le (by positivity), Real.div_rpow one_pos.le (by positivity),
      Real.one_rpow]
    field_simp
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have ha : a = 0 := by
      simp [a, gradedMesh_apply, hi, Real.zero_rpow (zero_lt_one.trans_le hr).ne']
    simp only [ha, zero_add, sub_zero] at he hs
    exact (first_cell_error_le hT hr hβ hy hc hc01 hi hq he hs).trans
      (add_le_add_left (hle (le_max_left _ _)) _)
  have ha : 0 < a := by unfold a; rw [gradedMesh_apply, Fin.val_castSucc]; positivity
  have hab : a < b := sub_pos.mp (ht.sub_pos i)
  have hsub : Icc a b ⊆ Ioc 0 T := fun z hz ↦ ⟨ha.trans_le hz.1, hz.2.trans (ht.le _)⟩
  have hM₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM T ⟨hT, le_rfl⟩))
    (Real.rpow_pos_of_pos hT _)
  have hbound (z : ℝ) (hz : z ∈ Icc a b) :
      |iteratedDerivWithin m y (Icc a b) z| ≤ M * a ^ (β - m) := by
    rw [hd.iteratedDerivWithin_eq_of_subset le_rfl hsub (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Ioc _ _) hz]
    exact (hM z (hsub hz)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hz.1 (sub_nonpos.mpr hβm)) hM₀)
  have herr := ContDiffOn.abs_sub_eval_le_of_nodal_error_le (f := y) (q := q) (s := univ)
    (v := c) (M := M * a ^ (β - m)) (by simpa using hd.mono hsub) (by simpa using hbound)
    hc.injOn (fun j _ ↦ hc01 j) Subset.rfl
    (degree_le_natDegree.trans_lt (by simpa using hq)) (fun j _ ↦ he j) hs
  rw [card_univ, Fintype.card_fin] at herr
  refine herr.trans (add_le_add_left (le_trans ?_ (hle (X := D)
    (le_max_of_le_right (le_max_left _ _)))) _)
  have h := mul_le_mul_of_nonneg_left (gradedMesh_rpow_mul_sub_pow_le hT hr i hi β m)
    (div_nonneg hM₀ (by positivity : 0 ≤ (m.factorial : ℝ)))
  simpa only [D, a, b, d, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

end TauCeti
