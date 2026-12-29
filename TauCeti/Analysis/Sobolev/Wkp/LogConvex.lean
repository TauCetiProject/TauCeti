/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.Analysis.Convex.Sequence.LogConvex
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Mollification

/-!
# Interpolation and product estimates in `W^{k,∞}(E)`

Let `E` be a finite-dimensional Euclidean space of dimension `n`, write `W^{k,∞}(E)` for the
Sobolev space `Wkp mu ⊤ ∞ k` of real-valued functions, and write `|u|_{j,∞}` for its `j`-th
seminorm, the `L^∞` norm of the `j`-th weak derivative. This file proves that these seminorms are
logarithmically convex in `j`, up to a factor `4`, and deduces the interpolation and product
estimates which the Gagliardo–Nirenberg inequality gives for finite exponents.

## Main statements

* `TauCeti.Wkp.seminorm_succ_sq_le_four_mul`: `|u|_{j+1,∞} ^ 2 ≤ 4 |u|_{j,∞} |u|_{j+2,∞}`.
* `TauCeti.Wkp.seminorm_le_mul_norm_value_rpow_mul_seminorm_rpow`: the Gagliardo–Nirenberg
  inequality `|u|_{i,∞} ≤ 2 ^ (i (j - i)) ‖u‖_∞ ^ (1 - i / j) |u|_{j,∞} ^ (i / j)` for `i ≤ j`.
* `TauCeti.Wkp.seminorm_le_mul_add_of_value_ae_eq_mul`: the Moser estimate
  `|u w|_{j,∞} ≤ C (‖u‖_∞ |w|_{j,∞} + |u|_{j,∞} ‖w‖_∞)`, with `C` depending on `n` and `j` only.

## The argument

For a smooth function the first inequality is Landau's inequality `‖DU‖² ≤ 4 ‖U‖ ‖D²U‖` for
`U = D^j u` (`ContDiff.norm_fderiv_le_sqrt_four_mul`). Elements of `W^{k,∞}(E)` are not limits of
smooth functions in the norm. Mollification does not increase the seminorms, however, and the
mollifications of a bounded field converge to it almost everywhere, so a bound which holds for all
mollifications passes to the limit (`TauCeti.Wkp.norm_le_of_forall_norm_smoothField_le`).

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3) 13
  (1959), 115–162.
* J. Moser, *A rapidly convergent iteration method and non-linear partial differential
  equations I*, Ann. Scuola Norm. Sup. Pisa (3) 20 (1966), 265–315.
* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, §3.
-/

public section

noncomputable section

namespace TauCeti

namespace Wkp

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Mollifying `u ∈ W^{k,∞}(E)` does not increase its seminorms. -/
private theorem norm_iteratedFDeriv_smoothField_value_le {j k : ℕ} (h : j ≤ k)
    (u : Wkp mu ⊤ ∞ k) (phi : ContDiffBump (0 : E)) (x : E) :
    ‖iteratedFDeriv ℝ j (smoothField phi (value k u)) x‖ ≤ seminorm k j h u := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, seminorm_zero_apply]
    exact norm_smoothField_top_le phi _ x
  | succ j =>
    rw [← norm_iteratedGradientChain, seminorm_succ_apply, ← value_toOrderL h]
    exact norm_iteratedGradientChain_smoothField_value_top_le j _ phi x
      (by simp only [Opens.coe_top, Set.subset_univ])

/-- The derivatives of the mollifications of `u ∈ W^{k,∞}(E)` control its seminorms. -/
private theorem seminorm_le_of_forall_norm_iteratedFDeriv_smoothField_value_le {j k : ℕ}
    (h : j ≤ k) (u : Wkp mu ⊤ ∞ k) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ (phi : ContDiffBump (0 : E)) (x : E),
      ‖iteratedFDeriv ℝ j (smoothField phi (value k u)) x‖ ≤ C) :
    seminorm k j h u ≤ C := by
  cases j with
  | zero =>
    rw [seminorm_zero_apply]
    exact norm_le_of_forall_norm_smoothField_le _ hC fun phi x _ ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hb phi x
  | succ j =>
    rw [seminorm_succ_apply]
    refine norm_le_of_forall_norm_smoothField_le _ hC fun phi x _ ↦ ?_
    rw [← iteratedGradientChain_smoothField_value j _ phi x
        (by simp only [Opens.coe_top, Set.subset_univ]),
      norm_iteratedGradientChain, value_toOrderL]
    exact hb phi x

/-- **The seminorms of `W^{k,∞}(E)` are logarithmically convex** up to the factor `4`: for
`j + 2 ≤ k` and `u ∈ W^{k,∞}(E)`,

`|u|_{j+1,∞} ^ 2 ≤ 4 |u|_{j,∞} |u|_{j+2,∞}`.

The constant does not depend on the dimension. -/
theorem seminorm_succ_sq_le_four_mul {j k : ℕ} (h : j + 2 ≤ k) (u : Wkp mu ⊤ ∞ k) :
    seminorm k (j + 1) (by omega) u ^ 2 ≤
      4 * seminorm k j (by omega) u * seminorm k (j + 2) h u := by
  have : 0 ≤ seminorm k j (by omega) u := apply_nonneg _ _
  have : 0 ≤ seminorm k (j + 2) h u := apply_nonneg _ _
  refine (Real.le_sqrt (apply_nonneg _ _) (by positivity)).1 ?_
  refine seminorm_le_of_forall_norm_iteratedFDeriv_smoothField_value_le _ u (Real.sqrt_nonneg _)
    fun phi x ↦ ?_
  have hf := contDiff_smoothField phi (value k u)
  rw [← norm_fderiv_iteratedFDeriv]
  refine (hf.iteratedFDeriv_right (m := 2) (i := j)
    (by simp)).norm_fderiv_le_sqrt_four_mul
    (norm_iteratedFDeriv_smoothField_value_le _ u phi) (fun y ↦ ?_) x
  rw [norm_iteratedFDeriv_iteratedFDeriv, add_comm 2 j]
  exact norm_iteratedFDeriv_smoothField_value_le h u phi y

/-- **The Gagliardo–Nirenberg inequality in `W^{k,∞}(E)`**, without roots: for `i ≤ j ≤ k` and
`u ∈ W^{k,∞}(E)`,

`|u|_{i,∞} ^ j ≤ (2 ^ (i (j - i))) ^ j ‖u‖_∞ ^ (j - i) |u|_{j,∞} ^ i`. -/
theorem seminorm_pow_le_mul_norm_value_pow_mul_seminorm_pow {i j k : ℕ} (hij : i ≤ j) (hj : j ≤ k)
    (u : Wkp mu ⊤ ∞ k) :
    seminorm k i (hij.trans hj) u ^ j ≤
      (2 ^ (i * (j - i))) ^ j * ‖value k u‖ ^ (j - i) * seminorm k j hj u ^ i := by
  set a : ℕ → ℝ := fun l ↦ if hl : l ≤ k then seminorm k l hl u else 0
  have ha {l : ℕ} (hl : l ≤ k) : a l = seminorm k l hl u := dite_eq_left hl
  have h := pow_le_mul_pow_mul_pow_of_sq_le_mul (a := a) (c := 4) (k := j) (by norm_num)
    (by rw [ha (Nat.zero_le k)]; exact apply_nonneg _ _) (by rw [ha hj]; exact apply_nonneg _ _)
    (fun l hl hlj ↦ by
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [Nat.add_sub_cancel, ha (by omega), ha (by omega), ha (by omega)]
      exact seminorm_succ_sq_le_four_mul (by omega) u) hij
  rw [ha (hij.trans hj), ha hj, ha (Nat.zero_le k), seminorm_zero_apply] at h
  refine h.trans ?_
  have hpow : (4 : ℝ) ^ (i * (j - i) * j / 2) ≤ (2 ^ (i * (j - i))) ^ j := by
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_div_le _ _)
  have := apply_nonneg (seminorm k j hj) u
  gcongr

/-- **The Gagliardo–Nirenberg inequality in `W^{k,∞}(E)`**: for `i ≤ j ≤ k`, `j ≠ 0` and
`u ∈ W^{k,∞}(E)`,

`|u|_{i,∞} ≤ 2 ^ (i (j - i)) ‖u‖_∞ ^ (1 - i / j) |u|_{j,∞} ^ (i / j)`.

The constant does not depend on the dimension, and `u` need not have compact support. -/
theorem seminorm_le_mul_norm_value_rpow_mul_seminorm_rpow {i j k : ℕ} (hj0 : j ≠ 0) (hij : i ≤ j)
    (hj : j ≤ k) (u : Wkp mu ⊤ ∞ k) :
    seminorm k i (hij.trans hj) u ≤
      2 ^ (i * (j - i)) * ‖value k u‖ ^ (1 - (i : ℝ) / j) * seminorm k j hj u ^ ((i : ℝ) / j) :=
  le_mul_rpow_mul_rpow_of_pow_le hj0 hij (norm_nonneg _) (apply_nonneg _ _) (by positivity)
    (seminorm_pow_le_mul_norm_value_pow_mul_seminorm_pow hij hj u)

/-- One term of the Leibniz estimate is controlled by the two extreme ones. -/
private theorem seminorm_mul_seminorm_le {i j k : ℕ} (hij : i ≤ j) (hj : j ≤ k)
    (u w : Wkp mu ⊤ ∞ k) :
    seminorm k i (hij.trans hj) w * seminorm k (j - i) ((Nat.sub_le j i).trans hj) u ≤
      4 ^ (j * j) * (‖value k u‖ * seminorm k j hj w + seminorm k j hj u * ‖value k w‖) := by
  set S := ‖value k u‖ * seminorm k j hj w + seminorm k j hj u * ‖value k w‖ with hS
  have hw := apply_nonneg (seminorm k j hj) w
  have hu := apply_nonneg (seminorm k j hj) u
  have h₁ : ‖value k u‖ * seminorm k j hj w ≤ S := le_add_of_nonneg_right (by positivity)
  have h₂ : seminorm k j hj u * ‖value k w‖ ≤ S := le_add_of_nonneg_left (by positivity)
  have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ _).trans h₁
  rcases eq_or_ne j 0 with rfl | hj0
  · obtain rfl := Nat.le_zero.1 hij
    simpa [mul_comm] using h₂
  refine le_of_pow_le_pow_left₀ hj0 (by positivity) ?_
  have hij' : j - (j - i) = i := Nat.sub_sub_self hij
  have hgw := seminorm_pow_le_mul_norm_value_pow_mul_seminorm_pow hij hj w
  have hgu := seminorm_pow_le_mul_norm_value_pow_mul_seminorm_pow (Nat.sub_le j i) hj u
  rw [hij'] at hgu
  calc _ = seminorm k i (hij.trans hj) w ^ j *
        seminorm k (j - i) ((Nat.sub_le j i).trans hj) u ^ j := mul_pow _ _ _
    _ ≤ (2 ^ (i * (j - i))) ^ j * ‖value k w‖ ^ (j - i) * seminorm k j hj w ^ i *
        ((2 ^ ((j - i) * i)) ^ j * ‖value k u‖ ^ i * seminorm k j hj u ^ (j - i)) := by gcongr
    _ = (4 ^ (i * (j - i))) ^ j * ((‖value k u‖ * seminorm k j hj w) ^ i *
        (seminorm k j hj u * ‖value k w‖) ^ (j - i)) := by
        have h4 : (4 : ℝ) ^ (i * (j - i)) = 2 ^ (i * (j - i)) * 2 ^ ((j - i) * i) := by
          rw [mul_comm (j - i) i, ← mul_pow]
          norm_num
        rw [h4]
        ring
    _ ≤ (4 ^ (j * j)) ^ j * (S ^ i * S ^ (j - i)) := by
        gcongr
        · norm_num
        · exact Nat.sub_le j i
    _ = (4 ^ (j * j) * S) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hij, mul_pow]

/-- **The Moser product estimate for the seminorms of `W^{k,∞}(E)`.** If the value of
`z ∈ W^{k,∞}(E)` is the product of the values of `u, w ∈ W^{k,∞}(E)`, then for `j ≤ k`

`|z|_{j,∞} ≤ (2 n) ^ j 4 ^ (j²) (‖u‖_∞ |w|_{j,∞} + |u|_{j,∞} ‖w‖_∞)`, `n = dim E`.

In the Leibniz estimate
`TauCeti.Wkp.seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul` the seminorms of intermediate
order also appear. -/
theorem seminorm_le_mul_add_of_value_ae_eq_mul {j k : ℕ} (hj : j ≤ k) {u w z : Wkp mu ⊤ ∞ k}
    (hz : (value k z : E → ℝ) =ᵐ[mu] fun x ↦ value k u x * value k w x) :
    seminorm k j hj z ≤ (2 * finrank ℝ E) ^ j * 4 ^ (j * j) *
      (‖value k u‖ * seminorm k j hj w + seminorm k j hj u * ‖value k w‖) := by
  set S := ‖value k u‖ * seminorm k j hj w + seminorm k j hj u * ‖value k w‖
  set A : ℕ → ℝ := fun l ↦ if hl : l ≤ k then seminorm k l hl w else 0
  set B : ℕ → ℝ := fun l ↦ if hl : l ≤ k then seminorm k l hl u else 0
  have hA {l : ℕ} (hl : l ≤ k) : A l = seminorm k l hl w := dite_eq_left hl
  have hB {l : ℕ} (hl : l ≤ k) : B l = seminorm k l hl u := dite_eq_left hl
  refine (seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul hj (A := A) (B := B)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hz)
    (fun i hi ↦ (hA (hi.trans hj)).ge) fun i hi ↦ (hB (hi.trans hj)).ge).trans ?_
  calc _ ≤ (finrank ℝ E : ℝ) ^ j * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        (4 ^ (j * j) * S) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
        have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc, hA (hij.trans hj), hB ((Nat.sub_le j i).trans hj)]
        exact mul_le_mul_of_nonneg_left (seminorm_mul_seminorm_le hij hj u w) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

end Wkp

end TauCeti
