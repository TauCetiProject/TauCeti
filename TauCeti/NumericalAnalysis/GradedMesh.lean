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

/-!
# Graded meshes for Volterra collocation

A solution with a weakly singular kernel of exponent `-α` typically varies like
`t^(1 - α)` near zero. For `r > 1` the power mesh `tᵢ = T (i / N)^r` shortens the first few cells to
compensate for this loss of smoothness. For `r > 0` the global width bound is
`T max(r/N, (1/N)^r)`, which is `Tr/N` for `r ≥ 1`. The local width bound controls the interpolation
remainder even when the highest derivative grows at the origin.

`ContDiffOn.exists_abs_sub_eval_le_gradedMesh` combines the inexact interpolation estimate
`ContDiffOn.abs_sub_eval_le_of_nodal_error_le` away from zero with the Lebesgue constant
bound on the first cell. There the solution is compared with a polynomial given by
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
  have hnode := (gradedMesh_mem_Icc (N := N) hT hr i.castSucc).1
  rcases le_total 1 r with hr₁ | hr₁
  · have hbase : ((i : ℝ) + 1) / N ≤ 2 * (i.val / (N : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc
      _ ≤ T * r * (((i : ℝ) + 1) / N) ^ (r - 1) / N := gradedMesh_sub_le hT hr₁ i
      _ ≤ T * r * (2 * (i.val / (N : ℝ))) ^ (r - 1) / N := by
        have : 0 ≤ r - 1 := sub_nonneg.mpr hr₁
        gcongr
      _ = r * 2 ^ (r - 1) * gradedMesh T r N i.castSucc / i.val := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_sub_one (by positivity :
          i.val / (N : ℝ) ≠ 0), gradedMesh_apply, Fin.val_castSucc]
        field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · -- For `r ≤ 1` the power is concave, so `(1 + 1/i)^r ≤ 1 + r/i`.
    have hstep : ((i : ℝ) + 1) / N = i.val / (N : ℝ) * (1 + 1 / i.val) := by field_simp
    have hconc := rpow_one_add_le_one_add_mul_self (s := 1 / (i.val : ℝ)) (p := r)
      (by linarith [show (0 : ℝ) ≤ 1 / i.val by positivity]) hr hr₁
    calc
      _ = gradedMesh T r N i.castSucc * ((1 + 1 / (i.val : ℝ)) ^ r - 1) := by
        simp only [gradedMesh_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        rw [hstep, Real.mul_rpow (by positivity) (by positivity)]
        ring
      _ ≤ gradedMesh T r N i.castSucc * (r * (1 / i.val)) := by gcongr; linarith
      _ = r * 1 * gradedMesh T r N i.castSucc / i.val := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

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

/-- On an initial interval `[0, b]`, a polynomial of degree less than `m` differs from `y` by
`O(b^β)`: for `β > 0` by the bound of the `m`-th derivative, for `β ≤ 0` because `y` is bounded. -/
private theorem exists_polynomial_abs_sub_eval_le (hd : ContDiffOn ℝ m y (Ioc 0 T))
    (hm : m ≠ 0) (hy : ContinuousOn y (Icc 0 T))
    (hM : ∀ s ∈ Ioc 0 T, |iteratedDerivWithin m y (Ioc 0 T) s| ≤ M * s ^ (β - m)) :
    ∃ B ≥ 0, ∀ b ∈ Ioc 0 T, ∃ p : ℝ[X], p.natDegree < m ∧
      ∀ s ∈ Icc 0 b, |y s - p.eval s| ≤ B * b ^ β := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, le_rfl, fun b hb ↦ absurd (hb.1.trans_le hb.2) hT.not_gt⟩
  rcases le_or_gt β 0 with hβ | hβ
  · obtain ⟨Y, hY⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
    have hY₀ : 0 ≤ Y := (norm_nonneg _).trans (hY 0 ⟨le_rfl, hT.le⟩)
    refine ⟨Y / T ^ β, by positivity, fun b hb ↦ ⟨0, by simpa using hm.bot_lt, fun s hs ↦ ?_⟩⟩
    rw [eval_zero, sub_zero]
    calc |y s| ≤ Y / T ^ β * T ^ β := by
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hT β).ne']
          exact hY s ⟨hs.1, hs.2.trans hb.2⟩
      _ ≤ Y / T ^ β * b ^ β := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hb.1 hb.2 hβ) (by positivity)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
    have hM₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM T ⟨hT, le_rfl⟩))
      (Real.rpow_pos_of_pos hT _)
    refine ⟨M / (n.factorial * β), by positivity, fun b hb ↦ ?_⟩
    have hsub : Ioc 0 b ⊆ Ioc 0 T := Ioc_subset_Ioc_right hb.2
    obtain ⟨p, hp, hpy⟩ := (hd.mono hsub).exists_polynomial_abs_sub_eval_le_rpow (M := M)
      (hy.mono (Icc_subset_Icc_right hb.2)) hβ fun t ht ↦ by
        rw [hd.iteratedDerivWithin_eq_of_subset le_rfl hsub (uniqueDiffOn_Ioc _ _)
          (uniqueDiffOn_Ioc _ _) ht, sub_zero]
        exact hM t (hsub ht)
    refine ⟨p, Nat.lt_succ_of_le hp, fun s hs ↦ (hpy s hs).trans_eq ?_⟩
    rw [sub_zero, div_mul_eq_mul_div]

/-- If a polynomial `p` of degree less than `m` differs from `y` by at most `D` on `[0, b]`, then a
polynomial with nodal errors at most `ε` differs from `y` by at most `(1 + mΛ) D + mΛ ε` there. -/
private theorem abs_sub_eval_le_of_approx (hc : Function.Injective c)
    (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) {p q : ℝ[X]} (hp : p.natDegree < m) (hq : q.natDegree < m)
    {b D ε : ℝ} (hD : ∀ s ∈ Icc 0 b, |y s - p.eval s| ≤ D)
    (he : ∀ j, |y (c j * b) - q.eval (c j * b)| ≤ ε) {s : ℝ} (hs : s ∈ Icc 0 b) :
    |y s - q.eval s| ≤ (1 + m * lebesgueConstant 0 1 univ c) * D +
      m * lebesgueConstant 0 1 univ c * ε := by
  have hb : 0 ≤ b := hs.1.trans hs.2
  -- Apply the interpolation estimate to the function `0` and the polynomial `q - p`.
  have herr := ContDiffOn.abs_sub_eval_le_of_nodal_error_le (f := fun _ ↦ 0) (q := q - p)
    (s := univ) (v := c) (M := 0) (ε := D + ε) contDiffOn_const
    (by simp) hc.injOn (fun j _ ↦ hc01 j) Subset.rfl
    (degree_le_natDegree.trans_lt
      (by simpa using (natDegree_sub_le q p).trans_lt (max_lt hq hp)))
    (fun j _ ↦ by
      have h := (abs_sub_le (p.eval (c j * b)) (y (c j * b)) (q.eval (c j * b))).trans
        (add_le_add ((abs_sub_comm _ _).trans_le (hD _ ⟨mul_nonneg (hc01 j).1 hb,
          mul_le_of_le_one_left hb (hc01 j).2⟩)) (he j))
      simpa using h) hs
  rw [card_univ, Fintype.card_fin, zero_div, zero_mul, zero_add, eval_sub, zero_sub,
    neg_sub] at herr
  linarith [(abs_sub_le (y s) (p.eval s) (q.eval s)).trans (add_le_add (hD s hs) herr)]

/-- On a cell that is at most a point, the error is at most the amplified nodal error. -/
private theorem abs_sub_eval_le_of_le (hc : Function.Injective c) {a b : ℝ} (hab : b ≤ a)
    {q : ℝ[X]} (hq : q.natDegree < m) {ε : ℝ}
    (he : ∀ j, |y (a + c j * (b - a)) - q.eval (a + c j * (b - a))| ≤ ε)
    {s : ℝ} (hs : s ∈ Icc a b) :
    |y s - q.eval s| ≤ m * lebesgueConstant 0 1 univ c * ε := by
  obtain rfl : a = b := (hs.1.trans hs.2).antisymm hab
  obtain rfl : s = a := hs.2.antisymm hs.1
  have hm : 0 < m := Nat.zero_lt_of_lt hq
  have hs' : |y s - q.eval s| ≤ ε := by simpa using he ⟨0, hm⟩
  have hΛ : 1 ≤ lebesgueConstant 0 1 univ c :=
    one_le_lebesgueConstant hc.injOn ⟨⟨0, hm⟩, mem_univ _⟩ zero_le_one
  exact hs'.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hs')
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) hΛ))

/-- A cell of the power mesh other than the first is empty for a negative exponent. -/
private theorem nonneg_of_cell_le (hT : 0 < T) {i : Fin N} (hi : 0 < i.val)
    (h : gradedMesh T r N i.castSucc ≤ gradedMesh T r N i.succ) : 0 ≤ r := by
  have hN : 0 < N := hi.trans i.isLt
  by_contra! hr
  simp only [gradedMesh_apply, Fin.val_succ, Fin.val_castSucc] at h
  exact h.not_gt (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg (by positivity) (by gcongr; lia) hr) hT)

/-- On a cell with positive left endpoint `a`, a bound `M t^(β - m)` of a derivative on `(0, T]` is
at most a constant times `M a^(β - m)`. -/
private theorem abs_le_mul_rpow_of_mem_cell {f : ℝ → ℝ} (hT : 0 < T)
    (hM : ∀ s ∈ Ioc 0 T, |f s| ≤ M * s ^ (β - m)) {i : Fin N} (hi : 0 < i.val)
    {z : ℝ} (hz : z ∈ Icc (gradedMesh T r N i.castSucc) (gradedMesh T r N i.succ)) :
    |f z| ≤ M * max 1 ((2 ^ r) ^ (β - m)) * gradedMesh T r N i.castSucc ^ (β - m) := by
  have hN : 0 < N := hi.trans i.isLt
  have hi' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
  have ha : 0 < gradedMesh T r N i.castSucc := by
    rw [gradedMesh_apply, Fin.val_castSucc]
    positivity
  have hz₀ : 0 < z := ha.trans_le hz.1
  have hr : 0 ≤ r := nonneg_of_cell_le hT hi (hz.1.trans hz.2)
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
  rcases le_total β m with hβm | hβm
  · exact (Real.rpow_le_rpow_of_nonpos ha hz.1 (sub_nonpos.mpr hβm)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · refine (Real.rpow_le_rpow hz₀.le (hz.2.trans hb) (sub_nonneg.mpr hβm)).trans ?_
    rw [Real.mul_rpow (by positivity) ha.le]
    gcongr
    exact le_max_right _ _

/-- On a cell with positive left endpoint use the bound of the `m`-th derivative. -/
private theorem cell_error_le (hd : ContDiffOn ℝ m y (Ioc 0 T)) (hT : 0 < T)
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
  have hm := (Nat.zero_lt_of_lt hq).ne'
  rcases (nonneg_of_cell_le hT hi (hs.1.trans hs.2)).eq_or_lt with rfl | hr
  · -- For `r = 0` all nodes are equal to `T`, so the cell is a point.
    refine (abs_sub_eval_le_of_le hc (by simp [gradedMesh_apply]) hq he hs).trans (le_of_eq ?_)
    simp [hm]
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
    exact abs_le_mul_rpow_of_mem_cell hT hM hi hz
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

/-- Interpolation on a power mesh with exponent `r ≥ 0` and inexact nodal data. If `y` is continuous
on `[0, T]` and its `m`-th derivative on `(0, T]` is `O(t^(β-m))`, the error on each closed cell is
`O((T/N)^min(rβ,m))` plus the amplified nodal error on that cell. For `β ≤ 0` this bound does not
tend to zero. The constant is independent of the cell, the polynomial, and the nodal tolerance. -/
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
    rw [zero_mul, zero_add]
    refine abs_sub_eval_le_of_le hc ?_ hq he hs
    simp only [a, b, gradedMesh_apply, Fin.val_succ, Fin.val_castSucc]
    exact mul_le_mul_of_nonpos_left (by gcongr; lia) hT
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, le_rfl, fun _ _ q hq ↦ absurd hq q.natDegree.not_lt_zero⟩
  obtain ⟨B, hB, hfirst⟩ := exists_polynomial_abs_sub_eval_le hd hm hy hM
  let d := min (r * β) (m : ℝ)
  let A := (1 + m * lebesgueConstant 0 1 univ c) * B
  let G := M * max 1 ((2 ^ r) ^ (β - m))
  let D := G / (m.factorial : ℝ) * (r * max 1 (2 ^ (r - 1))) ^ m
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
  · -- For `r = 0` all nodes are equal to `T`, so the cell is a point.
    exact (abs_sub_eval_le_of_le hc (by simp [a, b, gradedMesh_apply]) hq he hs).trans
      (le_add_of_nonneg_left (by positivity))
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have ha : a = 0 := by simp [a, gradedMesh_apply, hi, Real.zero_rpow hr₀.ne']
    simp only [ha, zero_add, sub_zero] at he hs
    have hb : 0 < b := by simp only [b, gradedMesh_apply, Fin.val_succ]; positivity
    obtain ⟨p, hp, hpy⟩ := hfirst b ⟨hb, (gradedMesh_mem_Icc hT.le hr _).2⟩
    refine (abs_sub_eval_le_of_approx hc hc01 hp hq hpy he hs).trans (add_le_add_left ?_ _)
    refine le_trans ?_ (hle (le_max_left _ _))
    rw [mul_assoc]
    have : 0 ≤ 1 + m * lebesgueConstant 0 1 univ c := by
      have := lebesgueConstant_nonneg (a := 0) (b := 1) (s := univ) (v := c)
      positivity
    gcongr
    simp only [b, gradedMesh_apply, Fin.val_succ, hi, zero_add, Nat.cast_one]
    rw [Real.mul_rpow hT.le (by positivity), ← Real.rpow_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hN)) (min_le_left _ _)) (by positivity)
  exact (cell_error_le hd hT hM hc hc01 hi hq he hs).trans
    (add_le_add_left (hle (X := D) (le_max_of_le_right (le_max_left _ _))) _)

end TauCeti
