/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.VolterraCollocation
public import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Polynomial.TaylorApproximation
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.ForwardDiff
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Graded meshes for Volterra collocation

A solution with a weakly singular kernel of exponent `-α` typically varies like
`t^(1 - α)` near zero. For `r > 1` the power mesh `tᵢ = T (i / N)^r` shortens the first few cells to
compensate for this loss of smoothness. For `r > 0` the global width bound is
`T max(r/N, (1/N)^r)`, which is `Tr/N` for `r ≥ 1`. The local width bound controls the interpolation
remainder even when the highest derivative grows at the origin.

`ContDiffOn.exists_abs_sub_eval_le_gradedMesh` combines the inexact interpolation estimate
`ContDiffOn.abs_sub_eval_le_of_nodal_error_le` away from zero with the near-best approximation
estimate `TauCeti.abs_sub_eval_le_of_abs_sub_eval_le_of_nodal_error_le` on the first cell. There the
solution is compared with a polynomial given by
`ContDiffOn.exists_polynomial_abs_sub_eval_le_rpow`, which only needs continuity at zero.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, (2.2.2), p. 83, and (6.2.31), p. 370.
-/

public section

noncomputable section

open Set Polynomial Filter Topology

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
theorem gradedMesh_exponent_one (T : ℝ) (N : ℕ) (j : Fin (N + 1)) :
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

/-- For `T ≥ 0` and `r ≥ 0` the nodes of the power mesh lie in `[0, T]`. -/
theorem gradedMesh_mem_Icc (hT : 0 ≤ T) (hr : 0 ≤ r) (j : Fin (N + 1)) :
    gradedMesh T r N j ∈ Icc 0 T := by
  rw [gradedMesh_apply]
  refine ⟨by positivity, mul_le_of_le_one_right hT (Real.rpow_le_one (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 j.isLt) (by positivity)) hr)⟩

/-- For `r > 0` the graded mesh has maximum step at most `T max(r/N, (1/N)^r)`. For `r ≥ 1` this
is `T r/N`; for `r ≤ 1` the first cell, of length `T (1/N)^r`, is the longest. -/
theorem isVolterraMesh_gradedMesh (hT : 0 < T) (hr : 0 < r) (hN : 0 < N) :
    IsVolterraMesh T (T * max (r / N) ((1 / N : ℝ) ^ r)) (gradedMesh T r N) := by
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  refine isVolterraMesh_iff.mpr ⟨fun i j hij ↦ ?_, gradedMesh_zero T hr.ne' N,
    gradedMesh_last T r hN.ne', fun i ↦ ?_⟩
  · simp only [gradedMesh_apply]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity)
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN₀) hr) hT
  rcases le_total 1 r with hr₁ | hr₁
  · have hi : ((i : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN₀]
      exact_mod_cast i.isLt
    refine (gradedMesh_sub_le hT.le hr₁ i).trans ?_
    rw [mul_right_comm, mul_div_assoc, mul_right_comm]
    exact (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (by positivity) hi
      (sub_nonneg.mpr hr₁))).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hT.le)
  · simp only [gradedMesh_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [← mul_sub, add_div]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) hT.le
    linarith [Real.rpow_add_le_add_rpow (a := (i : ℝ) / N) (b := 1 / N) (by positivity)
      (by positivity) hr.le hr₁]

/-- For `r > 0` the bound `T max(r/N, (1/N)^r)` of the steps of the power mesh tends to zero as the
number `N` of cells grows. -/
theorem tendsto_mul_max_div_rpow (T : ℝ) (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ T * max (r / N) ((1 / N : ℝ) ^ r)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat r).max
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).rpow_const (.inr hr.le))
  simpa [Real.zero_rpow hr.ne'] using h.const_mul T

/-- Beyond the first cell, the step is at most `r max(1, 2^(r-1)) / i` times the left node. -/
theorem gradedMesh_sub_le_mul_div (hT : 0 ≤ T) (hr : 0 ≤ r) (i : Fin N) (hi : 0 < i.val) :
    gradedMesh T r N i.succ - gradedMesh T r N i.castSucc ≤
      r * max 1 (2 ^ (r - 1)) * gradedMesh T r N i.castSucc / i.val := by
  have hN : 0 < N := hi.trans i.isLt
  have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  have h := Real.abs_rpow_sub_add_one_rpow_le r hi'
  rw [abs_sub_comm, abs_of_nonneg hr, Real.rpow_sub_one (by positivity : (i.val : ℝ) ≠ 0)] at h
  simp only [gradedMesh_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    Real.div_rpow (by positivity : 0 ≤ (i.val : ℝ) + 1) (by positivity : (0 : ℝ) ≤ N),
    Real.div_rpow (by positivity : (0 : ℝ) ≤ i.val) (by positivity : (0 : ℝ) ≤ N)]
  calc
    _ = T / N ^ r * (((i : ℝ) + 1) ^ r - (i : ℝ) ^ r) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
      (by positivity : 0 ≤ T / N ^ r)).trans_eq (by ring)

/-- The step to the power `m` absorbs a derivative singularity of order `m - β` on every
cell with positive left endpoint. The resulting order is `min (rβ) m`, uniformly in the cell. -/
theorem gradedMesh_rpow_mul_sub_pow_le (hT : 0 < T) (hr : 0 ≤ r) (i : Fin N) (hi : 0 < i.val)
    (β : ℝ) (m : ℕ) :
    gradedMesh T r N i.castSucc ^ (β - m) *
        (gradedMesh T r N i.succ - gradedMesh T r N i.castSucc) ^ m ≤
      (r * max 1 (2 ^ (r - 1))) ^ m * T ^ β * (1 / N : ℝ) ^ min (r * β) m := by
  have hN := hi.trans i.isLt
  have hstep : gradedMesh T r N i.castSucc ≤ gradedMesh T r N i.succ := by
    simp only [gradedMesh_apply, Fin.val_succ, Fin.val_castSucc]
    gcongr
    lia
  have ha : 0 < gradedMesh T r N i.castSucc := by
    rw [gradedMesh_apply, Fin.val_castSucc]
    positivity
  have hbase : i.val / (N : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
    (Nat.cast_le.mpr i.isLt.le)
  have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  let A := r * max 1 (2 ^ (r - 1))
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
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.2 hstep)
        (gradedMesh_sub_le_mul_div hT.le hr i hi) m) (by positivity)
    _ = A ^ m * gradedMesh T r N i.castSucc ^ β / (i.val : ℝ) ^ m := by
      rw [Real.rpow_sub ha, Real.rpow_natCast, div_pow, mul_pow]
      field_simp
    _ = A ^ m * T ^ β * ((i.val / (N : ℝ)) ^ (r * β) / (i.val : ℝ) ^ m) := by
      rw [gradedMesh_apply, Fin.val_castSucc, Real.mul_rpow hT.le (by positivity),
        ← Real.rpow_mul (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by unfold A; positivity)

variable {β M : ℝ} {m : ℕ} {c : Fin m → ℝ} {y : ℝ → ℝ}

open Finset

/-- On a cell with positive left endpoint `a`, a bound `M t^(β - m)` of a derivative on `(0, T]` is
at most a constant times `M a^(β - m)`. -/
private theorem abs_le_mul_rpow_of_mem_cell {f : ℝ → ℝ} (hT : 0 < T) (hr : 0 ≤ r)
    (hM : ∀ s ∈ Ioc 0 T, |f s| ≤ M * s ^ (β - m)) {i : Fin N} (hi : 0 < i.val)
    {z : ℝ} (hz : z ∈ Icc (gradedMesh T r N i.castSucc) (gradedMesh T r N i.succ)) :
    |f z| ≤ M * max 1 ((2 ^ r) ^ (β - m)) * gradedMesh T r N i.castSucc ^ (β - m) := by
  have hN : 0 < N := hi.trans i.isLt
  have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  have ha : 0 < gradedMesh T r N i.castSucc := by
    rw [gradedMesh_apply, Fin.val_castSucc]
    positivity
  have hz₀ : 0 < z := ha.trans_le hz.1
  have hM₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM T ⟨hT, le_rfl⟩))
    (Real.rpow_pos_of_pos hT _)
  have hb : gradedMesh T r N i.succ ≤ 2 ^ r * gradedMesh T r N i.castSucc := by
    simp only [gradedMesh_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [mul_left_comm, ← Real.mul_rpow zero_le_two (by positivity), ← mul_div_assoc]
    gcongr
    linarith
  refine (hM z ⟨hz₀, hz.2.trans (gradedMesh_mem_Icc hT.le hr _).2⟩).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM₀
  simpa only [Real.one_rpow] using
    Real.rpow_le_max_mul_rpow one_pos ha.le (by simpa using hz.1) (hz.2.trans hb) (β - m)

/-- On a cell with positive left endpoint use the bound of the `m`-th derivative. -/
private theorem cell_error_le (hd : ContDiffOn ℝ m y (Ioc 0 T)) (hT : 0 < T) (hr : 0 < r)
    (hM : ∀ s ∈ Ioc 0 T, |iteratedDerivWithin m y (Ioc 0 T) s| ≤ M * s ^ (β - m))
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    {i : Fin N} (hi : 0 < i.val) {q : ℝ[X]} (hq : q.natDegree < m) {ε : ℝ}
    (he : ∀ j, |y (gradedMesh T r N i.castSucc +
        c j * (gradedMesh T r N i.succ - gradedMesh T r N i.castSucc)) -
      q.eval (gradedMesh T r N i.castSucc +
        c j * (gradedMesh T r N i.succ - gradedMesh T r N i.castSucc))| ≤ ε)
    {s : ℝ} (hs : s ∈ Icc (gradedMesh T r N i.castSucc) (gradedMesh T r N i.succ)) :
    |y s - q.eval s| ≤ M * max 1 ((2 ^ r) ^ (β - m)) / (m.factorial : ℝ) *
      (r * max 1 (2 ^ (r - 1))) ^ m * (T ^ β * (1 / N : ℝ) ^ min (r * β) m) +
        m * lebesgueConstant 0 1 univ c * ε := by
  have hN := hi.trans i.isLt
  set a := gradedMesh T r N i.castSucc with ha_def
  set b := gradedMesh T r N i.succ
  let G := M * max 1 ((2 ^ r) ^ (β - m))
  have ha : 0 < a := by rw [ha_def, gradedMesh_apply, Fin.val_castSucc]; positivity
  have hab : a < b := sub_pos.mp ((isVolterraMesh_gradedMesh hT hr hN).sub_pos i)
  have hsub : Icc a b ⊆ Ioc 0 T := fun z hz ↦
    ⟨ha.trans_le hz.1, hz.2.trans (gradedMesh_mem_Icc hT.le hr.le _).2⟩
  have hbound (z : ℝ) (hz : z ∈ Icc a b) :
      |iteratedDerivWithin m y (Icc a b) z| ≤ G * a ^ (β - m) := by
    rw [hd.iteratedDerivWithin_eq_of_subset le_rfl hsub (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Ioc _ _) hz]
    exact abs_le_mul_rpow_of_mem_cell hT hr.le hM hi hz
  have herr := ContDiffOn.abs_sub_eval_le_of_nodal_error_le (f := y) (q := q) (s := univ)
    (v := c) (M := G * a ^ (β - m)) (by simpa using hd.mono hsub) (by simpa using hbound)
    hc.injOn (fun j _ ↦ hc01 j) Subset.rfl (degree_le_natDegree.trans_lt (by simpa using hq))
    (fun j _ ↦ he j) hs
  rw [card_univ, Fintype.card_fin] at herr
  have hG : 0 ≤ G := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans
    (hbound a (left_mem_Icc.2 hab.le))) (Real.rpow_pos_of_pos ha _)
  refine herr.trans (add_le_add_left ?_ _)
  calc
    _ = G / (m.factorial : ℝ) * (a ^ (β - m) * (b - a) ^ m) := by ring
    _ ≤ G / (m.factorial : ℝ) * ((r * max 1 (2 ^ (r - 1))) ^ m * T ^ β *
        (1 / N : ℝ) ^ min (r * β) m) :=
      mul_le_mul_of_nonneg_left (gradedMesh_rpow_mul_sub_pow_le hT hr.le i hi β m) (by positivity)
    _ = _ := by unfold G; ring

/-- Interpolation on a power mesh with exponent `r ≥ 0` and inexact nodal data. Take `m` distinct
reference nodes in `[0, 1]` and a polynomial of degree less than `m` on each cell. If `y` is
continuous on `[0, T]`, is `C^m` on `(0, T]` and its `m`-th derivative is `O(t^(β-m))`, the error on
each closed cell is `O((T/N)^min(rβ,m))` plus the amplified nodal error on that cell.
For `β ≤ 0` this bound does not tend to zero.
The constant is independent of the cell, the polynomial, and the nodal tolerance. -/
theorem _root_.ContDiffOn.exists_abs_sub_eval_le_gradedMesh
    (hd : ContDiffOn ℝ m y (Ioc 0 T)) (hr : 0 ≤ r) (hy : ContinuousOn y (Icc 0 T))
    (hM : ∀ s ∈ Ioc 0 T, |iteratedDerivWithin m y (Ioc 0 T) s| ≤ M * s ^ (β - m))
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) :
    ∃ C ≥ 0, ∀ (N : ℕ) (i : Fin N),
      let a := gradedMesh T r N i.castSucc
      let b := gradedMesh T r N i.succ
      ∀ q : ℝ[X], q.natDegree < m → ∀ ε : ℝ,
        (∀ j, |y (a + c j * (b - a)) - q.eval (a + c j * (b - a))| ≤ ε) →
        ∀ s ∈ Icc a b, |y s - q.eval s| ≤
          C * (T / N) ^ min (r * β) m + m * lebesgueConstant 0 1 univ c * ε := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨0, le_rfl, ?_⟩
    intro N i a b q hq ε he s hs
    suffices h : b ≤ a by
      simpa using abs_sub_eval_le_of_nodal_error_le_of_ge hc.injOn
        ⟨⟨0, Nat.zero_lt_of_lt hq⟩, mem_univ _⟩ h (fun j _ ↦ he j) hs
    simp only [a, b, gradedMesh_apply, Fin.val_succ, Fin.val_castSucc]
    exact mul_le_mul_of_nonpos_left (by gcongr; lia) hT
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, le_rfl, fun _ _ q hq ↦ absurd hq q.natDegree.not_lt_zero⟩
  obtain ⟨B, hB, hfirst⟩ := hd.exists_polynomial_abs_sub_eval_le_rpow_Icc hm hy hM
  let d := min (r * β) (m : ℝ)
  let A := (1 + lebesgueConstant 0 1 univ c) * B
  let D := M * max 1 ((2 ^ r) ^ (β - m)) / m.factorial * (r * max 1 (2 ^ (r - 1))) ^ m
  let F := max A (max D 0)
  have : 0 ≤ F := le_max_of_le_right (le_max_right _ _)
  refine ⟨F * T ^ β / T ^ d, by positivity, ?_⟩
  intro N i a b q hq ε he s hs
  have hN := Nat.zero_lt_of_lt i.isLt
  have hle {X : ℝ} (hX : X ≤ F) :
      X * (T ^ β * (1 / N : ℝ) ^ d) ≤ F * T ^ β / T ^ d * (T / N) ^ d := by
    refine (mul_le_mul_of_nonneg_right hX (by positivity)).trans_eq ?_
    rw [Real.div_rpow hT.le (by positivity), Real.div_rpow one_pos.le (by positivity),
      Real.one_rpow]
    field_simp
  rcases hr.eq_or_lt with rfl | hr₀
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    simpa using abs_sub_eval_le_of_nodal_error_le_of_ge hc.injOn
      ⟨⟨0, hm.bot_lt⟩, mem_univ _⟩ (by simp [a, b, gradedMesh_apply]) (fun j _ ↦ he j) hs
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have ha : a = 0 := by simp [a, gradedMesh_apply, hi, Real.zero_rpow hr₀.ne']
    have hb : 0 < b := by simp only [b, gradedMesh_apply, Fin.val_succ]; positivity
    obtain ⟨p, hp, hpy⟩ := hfirst b ⟨hb, (gradedMesh_mem_Icc hT.le hr _).2⟩
    rw [← ha] at hpy
    have herr := abs_sub_eval_le_of_abs_sub_eval_le_of_nodal_error_le (s := univ) hc.injOn
      (fun j _ ↦ hc01 j) (degree_le_natDegree.trans_lt (by simpa using hp)) hpy
      (degree_le_natDegree.trans_lt (by simpa using hq)) (fun j _ ↦ he j) hs
    have hΛ := lebesgueConstant_nonneg (a := 0) (b := 1) (s := univ) (v := c)
    have hε : 0 ≤ ε := (abs_nonneg _).trans (he ⟨0, hm.bot_lt⟩)
    refine herr.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hΛ (by exact_mod_cast hm.bot_lt)) hε))
    refine le_trans ?_ (hle (le_max_left _ _))
    rw [mul_assoc]
    gcongr
    simp only [b, gradedMesh_apply, Fin.val_succ, hi, zero_add, Nat.cast_one]
    rw [Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hN)) (min_le_left _ _)) (by positivity)
  exact (cell_error_le hd hT hr₀ hM hc hc01 hi hq he hs).trans
    (add_le_add_left (hle (X := D) (le_max_of_le_right (le_max_left _ _))) _)

end TauCeti
