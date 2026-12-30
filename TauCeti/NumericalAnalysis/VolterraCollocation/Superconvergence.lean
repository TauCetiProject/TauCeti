/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.CollocationMoment
public import TauCeti.NumericalAnalysis.VolterraCollocation.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Calculus.Taylor.Directional
import TauCeti.Analysis.Polynomial.CoeffBound
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Partition
import TauCeti.MeasureTheory.Integral.Kernel.Volterra.ContDiff
import TauCeti.Order.Fin.Basic

/-!
# Superconvergence of Volterra collocation at the mesh points

Let `y` solve the Volterra equation `y(t) = g(t) + ∫₀ᵗ K(t, s) y(s) ds` on `[0, T]`, and let `u_h`
be its collocation solution by polynomials of degree less than `m` on the cells of a mesh of width
at most `h`. In general `u_h` has order `m` (`TauCeti.exists_volterraCollocation_error_le`). If the
orthogonality integrals `J(ν)` of the collocation parameters vanish for `ν < κ`, and `K` and `g` are
of class `C^(m + κ)`, then the iterated collocation solution `U(t) = g(t) + ∫₀ᵗ K(t, s) u_h(s) ds`
has order `m + κ` at the mesh points. If `1` is a collocation parameter, then `u_h = U` at the right
end of each cell, so `u_h` has this order there too.

For example the `m` Gauss points have `κ = m`, which gives order `2 m` for `U` at the mesh points,
and the `m` Radau II points have `κ = m - 1` and contain `1`, which gives order `2 m - 1` for `u_h`
at the mesh points.

The error at a mesh point `τ` is `y(τ) - U(τ) = -∫₀^τ R(τ, s) (u_h(s) - U(s)) ds`, where `R` is the
resolvent kernel, which is as smooth as `K`. On each cell the integrand vanishes at the collocation
points, so by `TauCeti.abs_integral_le_of_collocationMoment_eq_zero_of_abs_sub_eval_le` its integral
over a cell of width `w` is `O(w^(m + κ + 1))`, provided that `u_h` and `U` have expansions of order
`m + κ` at the left end of the cell that are uniform over all cells of all meshes. Summation over
the cells gives the result.

The uniform expansions need care because the mesh is arbitrary: a cell can be much narrower than
`h`, so bounds for the derivatives of `u_h` cannot be read off from the error bound `O(h^m)`. They
come from the collocation equations. On a cell with left end `a`, `U` is the sum of a function that
depends on `u_h` only through integrals over `[0, a]`, and of `∫ₐᵗ K(t, s) u_h(s) ds`, which gains a
power of the width. On the cell `u_h` is the interpolant of `U`, so an expansion of `U` of order `j`
bounds the coefficients of `u_h` well enough to give one of order `j + 1`.

## Main results

* `TauCeti.volterraCollocation_nodal_error_le`: order `m + κ` at the mesh points, for the iterated
  collocation solution, and for `u_h` when `1` is a collocation parameter.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Theorem 2.2.6 and Corollaries 2.2.7 and 2.2.8,
  p. 98.
-/

public section

noncomputable section

open Polynomial Set MeasureTheory

namespace TauCeti

/-! ### Uniform expansions at the left end of a cell -/

/-- The functions `f i` have expansions of order `n` at `0`, uniformly in the index `i`: on
`[0, w i]` the function `f i` is `∑_{k < n} c i k r^k` up to an error of at most `M r^n`, with
coefficients bounded by `M`, where `M` does not depend on `i`. -/
private def HasUniformExpansion {ι : Type*} (w : ι → ℝ) (n : ℕ) (f : ι → ℝ → ℝ) : Prop :=
  ∃ (M : ℝ) (c : ι → ℕ → ℝ), (∀ i k, |c i k| ≤ M) ∧ ∀ i, ∀ r ∈ Icc 0 (w i),
    |f i r - ∑ k ∈ Finset.range n, c i k * r ^ k| ≤ M * r ^ n

namespace HasUniformExpansion

variable {ι : Type*} {w : ι → ℝ} {W : ℝ} {n : ℕ} {f g : ι → ℝ → ℝ}

private theorem congr (hf : HasUniformExpansion w n f)
    (h : ∀ i, ∀ r ∈ Icc 0 (w i), g i r = f i r) : HasUniformExpansion w n g := by
  obtain ⟨M, c, hc, hM⟩ := hf
  exact ⟨M, c, hc, fun i r hr ↦ h i r hr ▸ hM i r hr⟩

/-- A function of size `O(r^n)` has the zero expansion. -/
private theorem of_abs_le {A : ℝ} (hA : ∀ i, ∀ r ∈ Icc 0 (w i), |f i r| ≤ A * r ^ n) :
    HasUniformExpansion w n f := by
  refine ⟨max A 0, fun _ _ ↦ 0, fun _ _ ↦ by simp, fun i r hr ↦ ?_⟩
  simpa using (hA i r hr).trans (mul_le_mul_of_nonneg_right (le_max_left A 0) (pow_nonneg hr.1 n))

private theorem add (hf : HasUniformExpansion w n f) (hg : HasUniformExpansion w n g) :
    HasUniformExpansion w n fun i r ↦ f i r + g i r := by
  obtain ⟨M, c, hc, hM⟩ := hf
  obtain ⟨M', c', hc', hM'⟩ := hg
  refine ⟨M + M', fun i k ↦ c i k + c' i k, fun i k ↦ (abs_add_le _ _).trans
    (add_le_add (hc i k) (hc' i k)), fun i r hr ↦ ?_⟩
  simp only [add_mul, Finset.sum_add_distrib, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hM i r hr) (hM' i r hr))

private theorem const_mul {a : ι → ℝ} {A : ℝ} (ha : ∀ i, |a i| ≤ A)
    (hf : HasUniformExpansion w n f) : HasUniformExpansion w n fun i r ↦ a i * f i r := by
  obtain ⟨M, c, hc, hM⟩ := hf
  refine ⟨A * M, fun i k ↦ a i * c i k, fun i k ↦ ?_, fun i r hr ↦ ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (ha i) (hc i k) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  · simp only [mul_assoc, ← Finset.mul_sum, ← mul_sub, abs_mul]
    exact mul_le_mul (ha i) (hM i r hr) (abs_nonneg _) ((abs_nonneg _).trans (ha i))

private theorem sub (hf : HasUniformExpansion w n f) (hg : HasUniformExpansion w n g) :
    HasUniformExpansion w n fun i r ↦ f i r - g i r :=
  (hf.add (hg.const_mul (a := fun _ ↦ -1) (A := 1) (by simp))).congr fun i r _ ↦ by ring

private theorem sum {κ : Type*} (s : Finset κ) {F : κ → ι → ℝ → ℝ}
    (hF : ∀ k ∈ s, HasUniformExpansion w n (F k)) :
    HasUniformExpansion w n fun i r ↦ ∑ k ∈ s, F k i r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_abs_le (A := 0) (by simp)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hF k (by simp)).add (ih fun j hj ↦ hF j (by simp [hj]))

/-- Monomials of every degree have uniform expansions on cells of bounded width. -/
private theorem pow (hW : ∀ i, w i ≤ W) (k : ℕ) :
    HasUniformExpansion w n fun _ r ↦ r ^ k := by
  rcases lt_or_ge k n with hk | hk
  · refine ⟨1, fun _ j ↦ if j = k then 1 else 0, fun i j ↦ ?_, fun i r hr ↦ ?_⟩
    · dsimp only
      split_ifs <;> simp
    · simpa [hk] using pow_nonneg hr.1 n
  · refine of_abs_le (A := W ^ (k - n)) fun i r hr ↦ ?_
    rw [abs_of_nonneg (pow_nonneg hr.1 k), ← pow_sub_mul_pow r hk]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 (hr.2.trans (hW i)) _)
      (pow_nonneg hr.1 n)

/-- Polynomials with bounded coefficients have uniform expansions of every order. -/
private theorem sum_pow (hW : ∀ i, w i ≤ W) (N : ℕ) {c : ι → ℕ → ℝ} {M : ℝ}
    (hc : ∀ i, ∀ k < N, |c i k| ≤ M) :
    HasUniformExpansion w n fun i r ↦ ∑ k ∈ Finset.range N, c i k * r ^ k :=
  sum _ fun k hk ↦ (pow hW k).const_mul fun i ↦ hc i k (Finset.mem_range.1 hk)

/-- On cells of bounded width, an expansion can be truncated to lower order. -/
private theorem mono {n' : ℕ} (hf : HasUniformExpansion w n f) (hW : ∀ i, w i ≤ W) (h : n' ≤ n) :
    HasUniformExpansion w n' f := by
  obtain ⟨M, c, hc, hM⟩ := hf
  refine ((sum_pow hW n fun i k _ ↦ hc i k).add (of_abs_le (A := M * W ^ (n - n'))
    (f := fun i r ↦ f i r - ∑ k ∈ Finset.range n, c i k * r ^ k) fun i r hr ↦ ?_)).congr
    fun i r _ ↦ (add_sub_cancel _ _).symm
  refine (hM i r hr).trans ?_
  rw [← pow_sub_mul_pow r h, mul_assoc]
  have hM0 := (abs_nonneg _).trans (hc i 0)
  gcongr
  exacts [pow_nonneg hr.1 _, hr.1, hr.2.trans (hW i)]

private theorem exists_abs_le (hf : HasUniformExpansion w n f) (hW : ∀ i, w i ≤ W) :
    ∃ B : ℝ, ∀ i, ∀ r ∈ Icc 0 (w i), |f i r| ≤ B := by
  obtain ⟨M, _, _, hM⟩ := hf.mono hW n.zero_le
  exact ⟨M, fun i r hr ↦ by simpa using hM i r hr⟩

/-- On cells of bounded width, products of functions with uniform expansions have them. -/
private theorem mul (hf : HasUniformExpansion w n f) (hg : HasUniformExpansion w n g)
    (hW : ∀ i, w i ≤ W) : HasUniformExpansion w n fun i r ↦ f i r * g i r := by
  obtain ⟨B, hB⟩ := hg.exists_abs_le hW
  obtain ⟨M, c, hc, hM⟩ := hf
  obtain ⟨M', c', hc', hM'⟩ := id hg
  -- Write `f = P + e`; then `f g = P g + e g`, where `P g = ∑ c_k r^k g`.
  have hpow (k : ℕ) : HasUniformExpansion w n fun i r ↦ r ^ k * g i r := by
    refine ((sum (Finset.range n) fun j _ ↦ (pow hW (k + j)).const_mul fun i ↦ hc' i j).add
      (of_abs_le (A := W ^ k * M')
        (f := fun i r ↦ r ^ k * (g i r - ∑ j ∈ Finset.range n, c' i j * r ^ j))
        fun i r hr ↦ ?_)).congr fun i r _ ↦ ?_
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1 k), mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ hr.1 (hr.2.trans (hW i)) k) (hM' i r hr) (abs_nonneg _)
        (pow_nonneg (hr.1.trans (hr.2.trans (hW i))) k)
    · simp only [mul_sub, Finset.mul_sum, pow_add, mul_left_comm (r ^ k)]
      ring
  refine ((sum (Finset.range n) fun k _ ↦ (hpow k).const_mul fun i ↦ hc i k).add
    (of_abs_le (A := M * B) (f := fun i r ↦
      (f i r - ∑ k ∈ Finset.range n, c i k * r ^ k) * g i r) fun i r hr ↦ ?_)).congr
    fun i r _ ↦ ?_
  · rw [abs_mul, mul_right_comm]
    exact mul_le_mul (hM i r hr) (hB i r hr) (abs_nonneg _) ((abs_nonneg _).trans (hM i r hr))
  · simp only [sub_mul, Finset.sum_mul, mul_assoc]
    ring

/-- A `C^n` function on a compact convex set has uniform expansions along the segments in a fixed
direction. -/
private theorem of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {F : E → ℝ} (hF : ContDiffOn ℝ n F S) (hS : IsCompact S) (hconv : Convex ℝ S)
    (huniq : UniqueDiffOn ℝ S) (v : E) {x : ι → E} (hx : ∀ i, x i ∈ S)
    (hxr : ∀ i, ∀ r ∈ Icc 0 (w i), x i + r • v ∈ S) :
    HasUniformExpansion w n fun i r ↦ F (x i + r • v) := by
  obtain ⟨d, -, M, hdM, hM⟩ :=
    hF.exists_continuousOn_norm_sub_sum_pow_smul_le hS hconv huniq v
  refine ⟨M, fun i k ↦ d k (x i), fun i k ↦ hdM k _ (hx i), fun i r hr ↦ ?_⟩
  simpa only [smul_eq_mul, mul_comm, Real.norm_eq_abs] using hM _ (hx i) r hr.1 (hxr i r hr)

end HasUniformExpansion

/-! ### One cell of a collocation solution -/

/-- The data of a collocation solution of degree less than `m` seen from one cell `[a, a + w]`:
the approximate solution `u` on `[0, a]` with integral norm at most `D`, the polynomial `p` on the
cell in the coordinate `r = s - a`, bounded by `D`, and a time `τ ≥ a + w` at which the error is
evaluated. The collocation equations hold at the points `a + c_j w`. -/
private structure CollocationCell {m : ℕ} (T D : ℝ) (c : Fin m → ℝ) (K : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) where
  a : ℝ
  w : ℝ
  τ : ℝ
  u : ℝ → ℝ
  p : ℝ[X]
  a_nonneg : 0 ≤ a
  w_pos : 0 < w
  add_le : a + w ≤ τ
  le_T : τ ≤ T
  integrable : IntervalIntegrable u volume 0 a
  integral_abs_le : ∫ s in (0 : ℝ)..a, |u s| ≤ D
  natDegree_lt : p.natDegree < m
  abs_eval_le : ∀ r ∈ Icc 0 w, |p.eval r| ≤ D
  eval_eq : ∀ j, p.eval (w * c j) = g (a + w * c j) +
    (∫ v in (0 : ℝ)..a, K (a + w * c j) v * u v) +
    ∫ v in a..(a + w * c j), K (a + w * c j) v * p.eval (v - a)

namespace CollocationCell

variable {m n : ℕ} {T D : ℝ} {c : Fin m → ℝ} {K : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

/-- The iterated collocation solution on a cell, in the coordinate `r = s - a`. -/
private def iterate (x : CollocationCell T D c K g) (r : ℝ) : ℝ :=
  g (x.a + r) + (∫ v in (0 : ℝ)..x.a, K (x.a + r) v * x.u v) +
    ∫ v in x.a..(x.a + r), K (x.a + r) v * x.p.eval (v - x.a)

private theorem w_le (x : CollocationCell T D c K g) : x.w ≤ T := by
  linarith [x.a_nonneg, x.add_le, x.le_T]

private theorem mem_triangle (x : CollocationCell T D c K g) {r v : ℝ} (hr : r ∈ Icc 0 x.w)
    (hv : v ∈ Icc 0 (x.a + r)) : (x.a + r, v) ∈ volterraTriangle T :=
  mem_volterraTriangle.2 ⟨hv.1, hv.2, by linarith [hr.2, x.add_le, x.le_T]⟩

private theorem eval_eq_sum (x : CollocationCell T D c K g) (r : ℝ) :
    x.p.eval r = ∑ k ∈ Finset.range m, x.p.coeff k * r ^ k :=
  eval_eq_sum_range' x.natDegree_lt r

/-- Integrals over `[0, a]` of a bounded function against `u` are bounded. -/
private theorem abs_integral_mul_le (x : CollocationCell T D c K g) {φ : ℝ → ℝ} {A : ℝ}
    (hφ : ∀ v ∈ Icc 0 x.a, |φ v| ≤ A) : |∫ v in (0 : ℝ)..x.a, φ v * x.u v| ≤ A * D := by
  have hA := (abs_nonneg _).trans (hφ 0 (left_mem_Icc.2 x.a_nonneg))
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le x.a_nonneg (ae_of_all _ fun v hv ↦ ?_)
    (g := fun v ↦ A * |x.u v|) (x.integrable.abs.const_mul A)).trans ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hφ v (Ioc_subset_Icc_self hv)) (norm_nonneg _)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left x.integral_abs_le hA

/-- The part `g + ∫₀ᵃ K u` of the iterated solution has a uniform expansion: only an integral bound
for `u` is needed. -/
private theorem hasUniformExpansion_history
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ n g (Icc 0 T)) (hT : 0 < T) :
    HasUniformExpansion (CollocationCell.w (T := T) (D := D) (c := c) (K := K) (g := g)) n
      fun x r ↦ g (x.a + r) + ∫ v in (0 : ℝ)..x.a, K (x.a + r) v * x.u v := by
  refine .add ?_ ?_
  · have h := HasUniformExpansion.of_contDiffOn
      (w := CollocationCell.w (T := T) (D := D) (c := c) (K := K) (g := g))
      hg isCompact_Icc (convex_Icc 0 T) (uniqueDiffOn_Icc hT) 1 (x := CollocationCell.a)
      (fun x ↦ ⟨x.a_nonneg, by linarith [x.w_pos, x.add_le, x.le_T]⟩) fun x r hr ↦ by
        simp only [smul_eq_mul, mul_one]
        exact ⟨add_nonneg x.a_nonneg hr.1, by linarith [hr.2, x.add_le, x.le_T]⟩
    simpa only [smul_eq_mul, mul_one] using h
  obtain ⟨d, hdc, M, hdM, hM⟩ := hK.exists_continuousOn_norm_sub_sum_pow_smul_le
    (isCompact_volterraTriangle T) (convex_volterraTriangle T)
    (uniqueDiffOn_volterraTriangle hT.ne') (1, 0)
  have hmem (x : CollocationCell T D c K g) {v : ℝ} (hv : v ∈ Icc 0 x.a) :
      (x.a, v) ∈ volterraTriangle T := by
    simpa using x.mem_triangle (left_mem_Icc.2 x.w_pos.le) (by simpa using hv)
  have hinteg (x : CollocationCell T D c K g) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 x.a)) :
      IntervalIntegrable (fun v ↦ φ v * x.u v) volume 0 x.a :=
    x.integrable.continuousOn_mul (by rwa [uIcc_of_le x.a_nonneg])
  have hdx (x : CollocationCell T D c K g) (k : ℕ) :
      ContinuousOn (fun v ↦ d k (x.a, v)) (Icc 0 x.a) :=
    (hdc k).comp (by fun_prop) fun v hv ↦ hmem x hv
  refine ⟨M * D, fun x k ↦ ∫ v in (0 : ℝ)..x.a, d k (x.a, v) * x.u v,
    fun x k ↦ x.abs_integral_mul_le fun v hv ↦ hdM k _ (hmem x hv), fun x r hr ↦ ?_⟩
  have hKr : ContinuousOn (fun v ↦ K (x.a + r) v) (Icc 0 x.a) :=
    hK.continuousOn.comp (f := fun v ↦ (x.a + r, v)) (by fun_prop) fun v hv ↦
      x.mem_triangle hr ⟨hv.1, by linarith [hv.2, hr.1]⟩
  have hsum : (∫ v in (0 : ℝ)..x.a, K (x.a + r) v * x.u v) -
      ∑ k ∈ Finset.range n, (∫ v in (0 : ℝ)..x.a, d k (x.a, v) * x.u v) * r ^ k =
      ∫ v in (0 : ℝ)..x.a, (K (x.a + r) v - ∑ k ∈ Finset.range n, r ^ k * d k (x.a, v)) *
        x.u v := by
    have hd (k : ℕ) := (hinteg x (hdx x k)).const_mul (r ^ k)
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_sub (hinteg x hKr)
        (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ fun k _ ↦ hd k),
      intervalIntegral.integral_finsetSum fun k _ ↦ hd k]
    simp only [intervalIntegral.integral_const_mul, mul_comm]
  rw [hsum, mul_right_comm]
  refine x.abs_integral_mul_le fun v hv ↦ ?_
  simpa using hM _ (hmem x hv) r hr.1 (by
    simpa using x.mem_triangle hr ⟨hv.1, by linarith [hv.2, hr.1]⟩)

/-- The integral `∫ₐᵃ⁺ʳ K(a + r, v) (v - a)^k dv` of a monomial over the current cell. -/
private def moment (x : CollocationCell T D c K g) (k : ℕ) (r : ℝ) : ℝ :=
  ∫ v in x.a..(x.a + r), K (x.a + r) v * (v - x.a) ^ k

private theorem hasUniformExpansion_moment
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T)) (hT : 0 < T) (k : ℕ) :
    HasUniformExpansion (CollocationCell.w (T := T) (D := D) (c := c) (K := K) (g := g)) n
      fun x ↦ x.moment k := by
  have h := HasUniformExpansion.of_contDiffOn
    (w := CollocationCell.w (T := T) (D := D) (c := c) (K := K) (g := g))
    (hK.integral_volterra_mul_volterra (n := n) (B := fun v s ↦ (v - s) ^ k)
      ((contDiff_fst.sub contDiff_snd).pow k).contDiffOn)
    (isCompact_volterraTriangle T) (convex_volterraTriangle T)
    (uniqueDiffOn_volterraTriangle hT.ne') (1, 0)
    (x := fun x : CollocationCell T D c K g ↦ (x.a, x.a))
    (fun x ↦ mem_volterraTriangle.2 ⟨x.a_nonneg, le_rfl, by linarith [x.w_pos, x.add_le, x.le_T]⟩)
    fun x r hr ↦ by
      simpa using x.mem_triangle hr (v := x.a) ⟨x.a_nonneg, by linarith [hr.1]⟩
  exact h.congr fun x r _ ↦ by simp [moment]

private theorem exists_abs_moment_le
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ B ≥ (0 : ℝ), ∀ (x : CollocationCell T D c K g) (k : ℕ), ∀ r ∈ Icc 0 x.w,
      |x.moment k r| ≤ B * r ^ (k + 1) := by
  obtain ⟨B, hB⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  refine ⟨max B 0, le_max_right _ _, fun x k r hr ↦ ?_⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x.a) (b := x.a + r)
    (f := fun v ↦ K (x.a + r) v * (v - x.a) ^ k) (C := max B 0 * r ^ k) fun v hv ↦ by
      rw [uIoc_of_le (by linarith [hr.1])] at hv
      have hKv := (hB _ (x.mem_triangle hr ⟨x.a_nonneg.trans hv.1.le, hv.2⟩)).trans
        (le_max_left B 0)
      have hv0 : 0 ≤ v - x.a := sub_nonneg.2 hv.1.le
      rw [norm_mul, norm_pow, Real.norm_of_nonneg hv0]
      exact mul_le_mul hKv (pow_le_pow_left₀ hv0 (by linarith [hv.2]) k) (pow_nonneg hv0 k)
        ((norm_nonneg _).trans hKv)
  rwa [add_sub_cancel_left, abs_of_nonneg hr.1, mul_assoc, ← pow_succ] at h

private theorem iterate_eq (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (x : CollocationCell T D c K g) {r : ℝ} (hr : r ∈ Icc 0 x.w) :
    x.iterate r = (g (x.a + r) + ∫ v in (0 : ℝ)..x.a, K (x.a + r) v * x.u v) +
      ∑ k ∈ Finset.range m, x.p.coeff k * x.moment k r := by
  have hKr : ContinuousOn (fun v ↦ K (x.a + r) v) (uIcc x.a (x.a + r)) := by
    rw [uIcc_of_le (by linarith [hr.1])]
    exact hK.comp (f := fun v ↦ (x.a + r, v)) (by fun_prop) fun v hv ↦
      x.mem_triangle hr ⟨x.a_nonneg.trans hv.1, hv.2⟩
  simp only [iterate, moment, x.eval_eq_sum, Finset.mul_sum, mul_left_comm (K _ _)]
  have hint (k : ℕ) : IntervalIntegrable
      (fun v ↦ x.p.coeff k * (K (x.a + r) v * (v - x.a) ^ k)) volume x.a (x.a + r) :=
    (hKr.mul (by fun_prop)).intervalIntegrable.const_mul _
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint k]
  simp only [intervalIntegral.integral_const_mul]

/-- One step of the bootstrap for the cell polynomials. Suppose that the coefficients `α_k` of `p`
satisfy `|α_k| w^(k - j) ≤ M`, with truncated subtraction, uniformly over all cells. The iterated
solution then has a uniform expansion of order `j + 1`, since `|α_k ∫ₐᵃ⁺ʳ K (v - a)^k dv|` is
`O(r^(j + 1))` for `k > j`. -/
private theorem hasUniformExpansion_iterate_succ {j : ℕ} (hjn : j + 1 ≤ n)
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ n g (Icc 0 T)) (hT : 0 < T) {M : ℝ}
    (hM : ∀ (x : CollocationCell T D c K g) (k : ℕ), |x.p.coeff k| * x.w ^ (k - j) ≤ M) :
    HasUniformExpansion (CollocationCell.w (T := T) (D := D) (c := c) (K := K) (g := g)) (j + 1)
      iterate := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_moment_le (D := D) (c := c) (g := g) hK.continuousOn
  refine (((hasUniformExpansion_history hK hg hT).mono w_le hjn).add
    (.sum (Finset.range m) fun k _ ↦ ?_)).congr fun x r hr ↦ x.iterate_eq hK.continuousOn hr
  rcases le_or_gt k j with hk | hk
  · refine ((hasUniformExpansion_moment hK hT k).mono w_le hjn).const_mul (A := M) fun x ↦ ?_
    simpa [Nat.sub_eq_zero_of_le hk] using hM x k
  · refine .of_abs_le (A := M * B) fun x r hr ↦ ?_
    calc |x.p.coeff k * x.moment k r| ≤ |x.p.coeff k| * (B * r ^ (k + 1)) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hB x k r hr) (abs_nonneg _)
      _ = |x.p.coeff k| * r ^ (k - j) * (B * r ^ (j + 1)) := by
          rw [show k + 1 = (k - j) + (j + 1) by omega, pow_add]
          ring
      _ ≤ |x.p.coeff k| * x.w ^ (k - j) * (B * r ^ (j + 1)) := by
          have := hr.1
          gcongr
          exact hr.2
      _ ≤ M * (B * r ^ (j + 1)) :=
          mul_le_mul_of_nonneg_right (hM x k) (mul_nonneg hB0 (pow_nonneg hr.1 _))
      _ = M * B * r ^ (j + 1) := (mul_assoc _ _ _).symm

/-- Values `O(ε)` at the collocation points of a cell of width `w` bound the coefficients of a
polynomial of degree less than `m`, scaled by powers of `w`, by a multiple of `ε`. -/
private theorem exists_abs_coeff_mul_pow_le (hc : Function.Injective c) :
    ∃ A ≥ (0 : ℝ), ∀ {q : ℝ[X]}, q.natDegree < m → ∀ {w ε : ℝ}, 0 ≤ w → 0 ≤ ε →
      (∀ j, |q.eval (w * c j)| ≤ ε) → ∀ k, |q.coeff k| * w ^ k ≤ A * ε := by
  refine ⟨∑ k ∈ Finset.range m, ∑ i, |(Lagrange.basis Finset.univ c i).coeff k|, by positivity,
    fun {q} hq {w ε} hw hε0 hε k ↦ ?_⟩
  rcases lt_or_ge k m with hk | hk
  · have h := norm_coeff_mul_pow_le_of_norm_eval_mul_le (s := Finset.univ) hc.injOn (p := q)
      (degree_le_natDegree.trans_lt (by simpa using hq)) (fun j _ ↦ hε j) k
    rw [Real.norm_of_nonneg hw] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hε0)
    exact Finset.single_le_sum
      (f := fun k ↦ ∑ i, |(Lagrange.basis Finset.univ c i).coeff k|)
      (fun _ _ ↦ by positivity) (Finset.mem_range.2 hk)
  · rw [coeff_eq_zero_of_natDegree_lt (hq.trans_le hk), abs_zero, zero_mul]
    positivity

private theorem mul_mem (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) (x : CollocationCell T D c K g)
    (j : Fin m) : x.w * c j ∈ Icc 0 x.w :=
  ⟨mul_nonneg x.w_pos.le (hc01 j).1, mul_le_of_le_one_right x.w_pos.le (hc01 j).2⟩

/-- The second half of the bootstrap step: the cell polynomial interpolates the iterated solution
at the collocation points, and so differs from the expansion of order `j + 1` of the latter by
`O(w^(j + 1))`. This improves the bounds for its coefficients `α_k` from `|α_k| w^(k - j) = O(1)` to
`|α_k| w^(k - (j + 1)) = O(1)`. -/
private theorem exists_abs_coeff_mul_pow_sub_le_succ (hc : Function.Injective c)
    (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) {j : ℕ} (hj : j + 1 ≤ m) (hmn : m ≤ n)
    (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ n g (Icc 0 T)) (hT : 0 < T) {M : ℝ}
    (hM : ∀ (x : CollocationCell T D c K g) (k : ℕ), |x.p.coeff k| * x.w ^ (k - j) ≤ M) :
    ∃ M' : ℝ, ∀ (x : CollocationCell T D c K g) (k : ℕ),
      |x.p.coeff k| * x.w ^ (k - (j + 1)) ≤ M' := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_coeff_mul_pow_le hc
  obtain ⟨M', b, hb, hM'⟩ := hasUniformExpansion_iterate_succ (hj.trans hmn) hK hg hT hM
  refine ⟨M' + A * M' * max 1 T ^ (j + 1), fun x k ↦ ?_⟩
  have hw := x.w_pos
  have hM0 : 0 ≤ M' := (abs_nonneg _).trans (hb x 0)
  -- `q` is the expansion of order `j + 1` of the iterated solution.
  set q : ℝ[X] := ∑ i ∈ Finset.range (j + 1), C (b x i) * X ^ i
  have hqc : q.coeff k = if k < j + 1 then b x k else 0 := by
    simp [q, coeff_C_mul, coeff_X_pow]
  have hq : q.natDegree < m := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := j) fun i hi ↦ ?_) hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hdiff := hA (q := x.p - q)
    ((natDegree_sub_le _ _).trans_lt (max_lt x.natDegree_lt hq))
    (ε := M' * x.w ^ (j + 1)) hw.le (by positivity) (fun i ↦ by
      rw [eval_sub, x.eval_eq i]
      refine le_trans (le_of_eq ?_) ((hM' x _ (x.mul_mem hc01 i)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (x.mul_mem hc01 i).1 (x.mul_mem hc01 i).2 _) hM0))
      simp [q, iterate, eval_finsetSum]) k
  rw [coeff_sub, hqc] at hdiff
  split_ifs at hdiff with hk
  · rw [Nat.sub_eq_zero_of_le hk.le, pow_zero, mul_one]
    have hle : |x.p.coeff k - b x k| ≤ A * M' * x.w ^ (j + 1 - k) := by
      rw [← pow_sub_mul_pow x.w hk.le, ← mul_assoc, ← mul_assoc] at hdiff
      exact le_of_mul_le_mul_right hdiff (pow_pos hw k)
    have hpow : x.w ^ (j + 1 - k) ≤ max 1 T ^ (j + 1) :=
      (pow_le_pow_left₀ hw.le (x.w_le.trans (le_max_right 1 T)) _).trans
        (pow_le_pow_right₀ (le_max_left 1 T) (Nat.sub_le _ _))
    calc |x.p.coeff k| ≤ |b x k| + |x.p.coeff k - b x k| := by
          simpa using abs_add_le (b x k) (x.p.coeff k - b x k)
      _ ≤ _ := add_le_add (hb x k) (hle.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
  · push Not at hk
    rw [sub_zero, ← pow_sub_mul_pow x.w hk, ← mul_assoc, ← mul_assoc] at hdiff
    refine (le_of_mul_le_mul_right hdiff (pow_pos hw _)).trans ?_
    have h1 : 1 ≤ max 1 T ^ (j + 1) := one_le_pow₀ (le_max_left 1 T)
    nlinarith [mul_nonneg hA0 hM0]

/-- **Bounds for the cell polynomials.** The coefficients of the cell polynomials, in the coordinate
`r = s - a`, are bounded uniformly over all cells, however narrow. -/
private theorem exists_abs_coeff_le (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hmn : m ≤ n) (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ n g (Icc 0 T)) (hT : 0 < T) :
    ∃ M : ℝ, ∀ (x : CollocationCell T D c K g) (k : ℕ), |x.p.coeff k| ≤ M := by
  have h : ∀ j ≤ m, ∃ M : ℝ, ∀ (x : CollocationCell T D c K g) (k : ℕ),
      |x.p.coeff k| * x.w ^ (k - j) ≤ M := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨A, -, hA⟩ := exists_abs_coeff_mul_pow_le hc
      exact ⟨A * D, fun x k ↦ hA x.natDegree_lt x.w_pos.le ((abs_nonneg _).trans
        (x.abs_eval_le 0 (left_mem_Icc.2 x.w_pos.le)))
        (fun j ↦ x.abs_eval_le _ (x.mul_mem hc01 j)) k⟩
    | succ j ih =>
      obtain ⟨M, hM⟩ := ih (Nat.le_of_succ_le hj)
      exact exists_abs_coeff_mul_pow_sub_le_succ hc hc01 hj hmn hK hg hT hM
  obtain ⟨M, hM⟩ := h m le_rfl
  refine ⟨max M 0, fun x k ↦ ?_⟩
  rcases lt_or_ge k m with hk | hk
  · simpa [Nat.sub_eq_zero_of_le hk.le] using (hM x k).trans (le_max_left M 0)
  · simp [coeff_eq_zero_of_natDegree_lt (x.natDegree_lt.trans_le hk)]

/-- **The estimate on one cell.** Let `J(ν) = 0` for `ν < κ`, let `g`, `K` and `R` be of class
`C^(m + κ)`. The integral of `R(τ, s) (p(s) - U(s))` over a cell, with `U` the iterated solution, is
at most `M w^(m + κ + 1)`, uniformly over all cells. -/
private theorem exists_abs_integral_le {κ : ℕ} (hc : Function.Injective c)
    (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) (hJ : ∀ ν < κ, collocationMoment c ν = 0)
    (hK : ContDiffOn ℝ (m + κ : ℕ) (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ (m + κ : ℕ) g (Icc 0 T)) (hT : 0 < T) {R : ℝ → ℝ → ℝ}
    (hR : ContDiffOn ℝ (m + κ : ℕ) (Function.uncurry R) (volterraTriangle T)) :
    ∃ M ≥ (0 : ℝ), ∀ x : CollocationCell T D c K g,
      |∫ s in x.a..(x.a + x.w), R x.τ s * (x.p.eval (s - x.a) - x.iterate (s - x.a))| ≤
        M * x.w ^ (m + κ) * x.w := by
  set n := m + κ
  obtain ⟨M, hM⟩ := exists_abs_coeff_le (D := D) hc hc01 (Nat.le_add_right m κ) hK hg hT
  have hp : HasUniformExpansion (CollocationCell.w (T := T) (D := D) (c := c) (K := K) (g := g)) n
      fun x r ↦ x.p.eval r :=
    (HasUniformExpansion.sum_pow w_le m fun x k _ ↦ hM x k).congr fun x r _ ↦ x.eval_eq_sum r
  have hU : HasUniformExpansion (CollocationCell.w (T := T) (D := D) (c := c) (K := K) (g := g)) n
      iterate :=
    ((hasUniformExpansion_history hK hg hT).add (.sum (Finset.range m) fun k _ ↦
      (hasUniformExpansion_moment hK hT k).const_mul fun x ↦ hM x k)).congr
      fun x r hr ↦ x.iterate_eq hK.continuousOn hr
  have hRτ := HasUniformExpansion.of_contDiffOn
    (w := CollocationCell.w (T := T) (D := D) (c := c) (K := K) (g := g))
    hR (isCompact_volterraTriangle T) (convex_volterraTriangle T)
    (uniqueDiffOn_volterraTriangle hT.ne') (0, 1)
    (x := fun x : CollocationCell T D c K g ↦ (x.τ, x.a))
    (fun x ↦ mem_volterraTriangle.2 ⟨x.a_nonneg, by linarith [x.w_pos, x.add_le], x.le_T⟩)
    fun x r hr ↦ by
      simpa using ⟨add_nonneg x.a_nonneg hr.1, by linarith [hr.2, x.add_le], x.le_T⟩
  obtain ⟨M', b, _, hM'⟩ := hRτ.mul (hp.sub hU) w_le
  refine ⟨(1 + m * lebesgueConstant 0 1 Finset.univ c) * max M' 0, mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg (by positivity) lebesgueConstant_nonneg))
    (le_max_right _ _), fun x ↦ ?_⟩
  have h := abs_integral_le_of_collocationMoment_eq_zero_of_abs_sub_eval_le (a := x.a)
    (b := x.a + x.w) hc hc01 hJ (ε := max M' 0 * x.w ^ n) (by linarith [x.w_pos])
    (F := fun s ↦ R x.τ s * (x.p.eval (s - x.a) - x.iterate (s - x.a)))
    (q := ∑ k ∈ Finset.range n, b x k • (X - C x.a) ^ k) (fun j ↦ ?_) ?_ fun s hs ↦ ?_
  · rwa [add_sub_cancel_left, ← mul_assoc] at h
  · simp only [add_sub_cancel_left, mul_comm (c j)]
    rw [x.eval_eq j, iterate, sub_self, mul_zero]
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2
      fun k hk ↦ ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [degree_pow, degree_X_sub_C, nsmul_one]
    exact Nat.cast_lt.2 (Finset.mem_range.1 hk)
  · have hr : s - x.a ∈ Icc 0 x.w := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h' := hM' x _ hr
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
      add_sub_cancel, Function.uncurry_apply_pair] at h'
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_pow, eval_sub, eval_X, eval_C]
    refine h'.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hr.1 hr.2 n)
      (pow_nonneg hr.1 n) (le_max_right _ _))

end CollocationCell

/-! ### Piecewise functions on a mesh -/

section Mesh

variable {N m : ℕ} {T h : ℝ} {t : Fin (N + 1) → ℝ} {c : Fin m → ℝ} {K : ℝ → ℝ → ℝ} {g y : ℝ → ℝ}
  {p : Fin N → ℝ[X]}

/-- Polynomials on the cells of a mesh are the restrictions of one integrable function. -/
private theorem exists_intervalIntegrable_eq_eval (ht : StrictMono t) (p : Fin N → ℝ[X]) :
    ∃ u : ℝ → ℝ, (∀ a b, IntervalIntegrable u volume a b) ∧
      ∀ k, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = (p k).eval s := by
  refine ⟨fun s ↦ ∑ k, (Ioo (t k.castSucc) (t k.succ)).indicator (fun s ↦ (p k).eval s) s,
    fun a b ↦ ?_, fun k s hs ↦ ?_⟩
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun k _ ↦ by
      have := (p k).continuous.intervalIntegrable (μ := volume) a b
      exact ⟨this.1.indicator measurableSet_Ioo, this.2.indicator measurableSet_Ioo⟩
  · beta_reduce
    rw [Finset.sum_eq_single k (fun j _ hj ↦ indicator_of_notMem (fun hs' ↦ hj ?_) _)
      fun h ↦ (h (Finset.mem_univ k)).elim, indicator_of_mem hs]
    -- Two open cells with a common point are equal.
    have h1 := Fin.castSucc_lt_succ_iff.1 (ht.lt_iff_lt.1 (hs.1.trans hs'.2))
    have h2 := Fin.castSucc_lt_succ_iff.1 (ht.lt_iff_lt.1 (hs'.1.trans hs.2))
    exact le_antisymm h2 h1

/-- An integral over `[0, b]`, with `b` in the cell `i`, of a function given cell by cell. -/
private theorem integral_eq_sum_add_of_eqOn (ht : IsVolterraMesh T h t) {i : Fin N} {b : ℝ}
    (hb : b ∈ Icc (t i.castSucc) (t i.succ)) {f : ℝ → ℝ} {F : Fin N → ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 b)
    (hF : ∀ k ≤ i, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), s < b → f s = F k s) :
    ∫ s in (0 : ℝ)..b, f s = (∑ k ∈ Finset.univ.filter (· < i),
      ∫ s in t k.castSucc..t k.succ, F k s) + ∫ s in t i.castSucc..b, F i s := by
  have hsplit := ht.strictMono.monotone.integral_eq_sum_add hb.1 (f := f) (μ := volume)
    (by rwa [ht.apply_zero])
  rw [ht.apply_zero] at hsplit
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki := (Finset.mem_filter.1 hk).2
    exact intervalIntegral.integral_congr_Ioo_of_le (sub_pos.1 (ht.sub_pos k)).le fun s hs ↦
      hF k hki.le s hs (hs.2.trans_le
        (Monotone.succ_mem_Icc_of_lt ht.strictMono.monotone hki hb.1).2)
  · exact intervalIntegral.integral_congr_Ioo_of_le hb.1 fun s hs ↦
      hF i le_rfl s ⟨hs.1, hs.2.trans_le hb.2⟩ hs.2

private theorem filter_le_eq_insert (n : Fin N) :
    Finset.univ.filter (· ≤ n) = insert n (Finset.univ.filter (· < n)) := by
  ext k
  simp [le_iff_eq_or_lt]

/-- The integral up to the right end of the cell `n`, as a sum over all cells up to `n`. -/
private theorem integral_eq_sum_of_eqOn (ht : IsVolterraMesh T h t) (n : Fin N) {f : ℝ → ℝ}
    {F : Fin N → ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (t n.succ))
    (hF : ∀ k ≤ n, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), f s = F k s) :
    ∫ s in (0 : ℝ)..t n.succ, f s = ∑ k ∈ Finset.univ.filter (· ≤ n),
      ∫ s in t k.castSucc..t k.succ, F k s := by
  rw [integral_eq_sum_add_of_eqOn ht (right_mem_Icc.2 (sub_pos.1 (ht.sub_pos n)).le) hf
    fun k hk s hs _ ↦ hF k hk s hs, add_comm,
    filter_le_eq_insert, Finset.sum_insert (by simp)]

/-- On the closed cell `k`, the Volterra integral of a function `u` that agrees with the
collocation solution in the open cells, as in the collocation equations. -/
private theorem integral_mul_eq_sum_add (ht : IsVolterraMesh T h t)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {u : ℝ → ℝ}
    (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hup : ∀ k, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = (p k).eval s) (k : Fin N) {s : ℝ}
    (hs : s ∈ Icc (t k.castSucc) (t k.succ)) :
    IntervalIntegrable (fun v ↦ K s v * u v) volume 0 s ∧
      ∫ v in (0 : ℝ)..s, K s v * u v = (∑ l ∈ Finset.univ.filter (· < k),
        ∫ v in t l.castSucc..t l.succ, K s v * (p l).eval v) +
          ∫ v in t k.castSucc..s, K s v * (p k).eval v := by
  have hs0 := (ht.nonneg _).trans hs.1
  have hint : IntervalIntegrable (fun v ↦ K s v * u v) volume 0 s := by
    refine (hu 0 s).continuousOn_mul ?_
    rw [uIcc_of_le hs0]
    exact hK.comp (f := fun v ↦ (s, v)) (by fun_prop) fun v hv ↦
      mem_volterraTriangle.2 ⟨hv.1, hv.2, hs.2.trans (ht.le _)⟩
  exact ⟨hint, integral_eq_sum_add_of_eqOn ht hs hint fun l _ v hv _ ↦ by rw [hup l v hv]⟩

/-- The Volterra integral of `integral_mul_eq_sum_add`, split at the left end of the cell `k`. -/
private theorem integral_mul_eq_add (ht : IsVolterraMesh T h t)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {u : ℝ → ℝ}
    (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hup : ∀ k, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = (p k).eval s) (k : Fin N) {s : ℝ}
    (hs : s ∈ Icc (t k.castSucc) (t k.succ)) :
    ∫ v in (0 : ℝ)..s, K s v * u v = (∫ v in (0 : ℝ)..t k.castSucc, K s v * u v) +
      ∫ v in t k.castSucc..s, K s v * (taylor (t k.castSucc) (p k)).eval (v - t k.castSucc) := by
  have hint := (integral_mul_eq_sum_add ht hK hu hup k hs).1
  have hmem : t k.castSucc ∈ uIcc 0 s := mem_uIcc_of_le (ht.nonneg _) hs.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hmem)) (hint.mono_set (uIcc_subset_uIcc_right hmem))]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le hs.1 fun v hv ↦ ?_
  simp only [taylor_eval, sub_add_cancel, hup k v ⟨hv.1, hv.2.trans_le hs.2⟩]

/-- The integral norm of a collocation solution bounded by `D` is at most `D` times the length. -/
private theorem integral_abs_le_of_eval_le (ht : IsVolterraMesh T h t) {D : ℝ}
    (hD : ∀ k, ∀ s ∈ Icc (t k.castSucc) (t k.succ), |(p k).eval s| ≤ D) {u : ℝ → ℝ}
    (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hup : ∀ k, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = (p k).eval s) (k : Fin N) :
    ∫ s in (0 : ℝ)..t k.castSucc, |u s| ≤ t k.castSucc * D := by
  have hk := left_mem_Icc.2 (sub_pos.1 (ht.sub_pos k)).le
  have hconst := integral_eq_sum_add_of_eqOn ht hk (f := fun _ ↦ D) (F := fun _ _ ↦ D)
    intervalIntegrable_const fun _ _ _ _ _ ↦ rfl
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hconst
  rw [integral_eq_sum_add_of_eqOn ht hk (F := fun l s ↦ |(p l).eval s|) (hu _ _).abs
    fun l _ s hs _ ↦ by rw [hup l s hs], hconst]
  simp only [intervalIntegral.integral_same, add_zero]
  exact Finset.sum_le_sum fun l _ ↦ intervalIntegral.integral_mono_on (sub_pos.1 (ht.sub_pos l)).le
    ((p l).continuous.abs.intervalIntegrable _ _) intervalIntegrable_const (hD l)

/-- The cell `k ≤ n` of a collocation solution on a mesh, with the error evaluated at the right end
of the cell `n`. Here `u` agrees with the collocation solution in the open cells, whose polynomials
are bounded by `D` on their closed cells. -/
private def toCell (ht : IsVolterraMesh T h t) (hp : IsVolterraCollocation t c K g p)
    (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {D : ℝ}
    (hD : ∀ k, ∀ s ∈ Icc (t k.castSucc) (t k.succ), |(p k).eval s| ≤ D) {u : ℝ → ℝ}
    (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hup : ∀ k, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = (p k).eval s) {k n : Fin N}
    (hkn : k ≤ n) : CollocationCell T ((1 + T) * D) c K g where
  a := t k.castSucc
  w := t k.succ - t k.castSucc
  τ := t n.succ
  u := u
  p := taylor (t k.castSucc) (p k)
  a_nonneg := ht.nonneg _
  w_pos := ht.sub_pos k
  add_le := by
    rw [add_sub_cancel]
    exact ht.strictMono.monotone (Fin.succ_le_succ_iff.2 hkn)
  le_T := ht.le _
  integrable := hu _ _
  integral_abs_le := by
    have hD0 := (abs_nonneg _).trans (hD k _ (left_mem_Icc.2 (sub_pos.1 (ht.sub_pos k)).le))
    refine (integral_abs_le_of_eval_le ht hD hu hup k).trans (mul_le_mul_of_nonneg_right ?_ hD0)
    linarith [ht.le k.castSucc]
  natDegree_lt := by
    rw [natDegree_taylor]
    exact (isVolterraCollocation_iff.1 hp).1 k
  abs_eval_le r hr := by
    have hD0 := (abs_nonneg _).trans (hD k _ (left_mem_Icc.2 (sub_pos.1 (ht.sub_pos k)).le))
    have hT := (ht.nonneg 0).trans (ht.le 0)
    rw [taylor_eval]
    exact (hD k _ ⟨by linarith [hr.1], by linarith [hr.2]⟩).trans
      (le_mul_of_one_le_left hD0 (by linarith))
  eval_eq j := by
    have hw := ht.sub_pos k
    have hs : t k.castSucc + (t k.succ - t k.castSucc) * c j ∈
        Icc (t k.castSucc) (t k.succ) :=
      ⟨by nlinarith [(hc01 j).1], by nlinarith [(hc01 j).2]⟩
    have h := (isVolterraCollocation_iff.1 hp).2 k j
    rw [mul_comm (c j), add_assoc, ← (integral_mul_eq_sum_add ht hK hu hup k hs).2,
      integral_mul_eq_add ht hK hu hup k hs, ← add_assoc] at h
    rw [taylor_eval, add_comm]
    exact h

/-- **The error through the resolvent.** At the right end `τ` of the cell `n` the error of the
iterated solution `U` is `-∫₀^τ R(τ, s) (u_h(s) - U(s)) ds`. -/
private theorem sub_iterate_eq_neg_sum_integral (ht : IsVolterraMesh T h t)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {R : ℝ → ℝ → ℝ}
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2)
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) {u : ℝ → ℝ}
    (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hup : ∀ k, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = (p k).eval s) (n : Fin N) :
    y (t n.succ) - (g (t n.succ) + ∑ k ∈ Finset.univ.filter (· ≤ n),
      ∫ s in t k.castSucc..t k.succ, K (t n.succ) s * (p k).eval s) =
      -∑ k ∈ Finset.univ.filter (· ≤ n), ∫ s in t k.castSucc..t k.succ,
        R (t n.succ) s * ((p k).eval s - (g s + ∫ v in (0 : ℝ)..s, K s v * u v)) := by
  have hτ : t n.succ ∈ Icc 0 T := ⟨ht.nonneg _, ht.le _⟩
  have hyint {s : ℝ} (hs : s ∈ Icc 0 T) := hK.intervalIntegrable_volterra_mul hy hs
  have hKu (k : Fin N) {s : ℝ} (hs : s ∈ Icc (t k.castSucc) (t k.succ)) :=
    (integral_mul_eq_sum_add ht hK hu hup k hs).1
  have hn := right_mem_Icc.2 (sub_pos.1 (ht.sub_pos n)).le
  have he : IntervalIntegrable (fun s ↦ u s - y s) volume 0 (t n.succ) :=
    (hu 0 _).sub ((hy.mono (Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)
  have hRint : IntervalIntegrable (fun s ↦ R (t n.succ) s *
      ((u s - y s) - ∫ v in (0 : ℝ)..s, K s v * (u v - y v))) volume 0 (t n.succ) := by
    refine (he.sub (intervalIntegrable_integral_volterra_mul hK hτ he)).continuousOn_mul ?_
    rw [uIcc_of_le hτ.1]
    exact hR.comp (f := fun s ↦ (t n.succ, s)) (by fun_prop) fun s hs ↦
      mem_volterraTriangle.2 ⟨hs.1, hs.2, hτ.2⟩
  -- Both sums are integrals over `[0, t n.succ]` of functions of `u`.
  have hsumK := integral_eq_sum_of_eqOn ht n (F := fun k s ↦ K (t n.succ) s * (p k).eval s)
    (hKu n hn) fun k _ s hs ↦ by rw [hup k s hs]
  have hsumR := integral_eq_sum_of_eqOn ht n (F := fun k s ↦ R (t n.succ) s *
    ((p k).eval s - (g s + ∫ v in (0 : ℝ)..s, K s v * u v))) hRint fun k _ s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨(ht.nonneg _).trans hs.1.le, hs.2.le.trans (ht.le _)⟩
      simp only [mul_sub (K s _)]
      rw [intervalIntegral.integral_sub (hKu k (Ioo_subset_Icc_self hs)) (hyint hsT), hup k s hs]
      linear_combination -R (t n.succ) s * heq s hsT
  rw [← hsumK, ← hsumR, integral_volterra_resolvent_mul_sub_integral hK hR hRK hτ he, heq _ hτ]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hKu n hn) (hyint hτ)]
  ring

/-- The error of the iterated collocation solution at the right end of the cell `n`, from the
estimate `hM` on single cells: the cell estimates add up to `M h^(m + κ) T`. -/
private theorem abs_sub_iterate_le {κ : ℕ} (ht : IsVolterraMesh T h t)
    (hp : IsVolterraCollocation t c K g p) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {R : ℝ → ℝ → ℝ}
    (hR : ContinuousOn (Function.uncurry R) (volterraTriangle T))
    (hRK : ∀ p ∈ volterraTriangle T, R p.1 p.2 = K p.1 p.2 + ∫ v in p.2..p.1, K p.1 v * R v p.2)
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) {D : ℝ}
    (hD : ∀ k, ∀ s ∈ Icc (t k.castSucc) (t k.succ), |(p k).eval s| ≤ D) {u : ℝ → ℝ}
    (hu : ∀ a b, IntervalIntegrable u volume a b)
    (hup : ∀ k, ∀ s ∈ Ioo (t k.castSucc) (t k.succ), u s = (p k).eval s) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : CollocationCell T ((1 + T) * D) c K g,
      |∫ s in x.a..(x.a + x.w), R x.τ s * (x.p.eval (s - x.a) - x.iterate (s - x.a))| ≤
        M * x.w ^ (m + κ) * x.w) (n : Fin N) :
    |y (t n.succ) - (g (t n.succ) + ∑ k ∈ Finset.univ.filter (· ≤ n),
      ∫ s in t k.castSucc..t k.succ, K (t n.succ) s * (p k).eval s)| ≤
        M * T * h ^ (m + κ) := by
  let F (k : Fin N) (s : ℝ) :=
    R (t n.succ) s * ((p k).eval s - (g s + ∫ v in (0 : ℝ)..s, K s v * u v))
  rw [sub_iterate_eq_neg_sum_integral ht hK hR hRK hy heq hu hup, abs_neg]
  have hh0 := (ht.sub_pos n).le.trans (ht.sub_le n)
  have hcell (k : Fin N) (hk : k ≤ n) : |∫ s in t k.castSucc..t k.succ, F k s| ≤
      M * h ^ (m + κ) * (t k.succ - t k.castSucc) := by
    have hw := (ht.sub_pos k).le
    refine le_trans (le_of_eq ?_) ((hM (toCell ht hp hc01 hK hD hu hup hk)).trans ?_)
    · simp only [toCell, CollocationCell.iterate, add_sub_cancel, taylor_eval, sub_add_cancel]
      refine congrArg abs (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [uIcc_of_le (sub_pos.1 (ht.sub_pos k)).le] at hs
      have h := integral_mul_eq_add ht hK hu hup k hs
      simp only [taylor_eval, sub_add_cancel] at h
      simp only [F, h, add_assoc]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hw (ht.sub_le k) _) hM0) hw
  calc |∑ k ∈ Finset.univ.filter (· ≤ n), ∫ s in t k.castSucc..t k.succ, F k s|
      ≤ ∑ k ∈ Finset.univ.filter (· ≤ n), M * h ^ (m + κ) * (t k.succ - t k.castSucc) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k hk ↦ hcell k (Finset.mem_filter.1 hk).2)
    _ ≤ ∑ k : Fin N, M * h ^ (m + κ) * (t k.succ - t k.castSucc) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (mul_nonneg hM0 (pow_nonneg hh0 _)) (ht.sub_pos k).le
    _ = M * T * h ^ (m + κ) := by
        rw [← Finset.mul_sum, Fin.sum_univ_succ_sub_castSucc t, ht.apply_last, ht.apply_zero]
        ring

/-- **Nodal superconvergence of Volterra collocation** (Brunner, Theorem 2.2.6). Let the collocation
parameters `c₁, …, cₘ` be distinct and lie in `[0, 1]`, with orthogonality integrals `J(ν) = 0` for
all `ν < κ`, let `K` and `g` be of class `C^(m + κ)` on the triangle `0 ≤ s ≤ t ≤ T` and on
`[0, T]`, and let `y` be a continuous solution of `y(t) = g(t) + ∫₀ᵗ K(t, s) y(s) ds`. There are
`hbar > 0` and `C` such that, on every mesh of width at most `h < hbar`, for every collocation
solution `u_h`:

* the iterated collocation solution `g(t) + ∫₀ᵗ K(t, s) u_h(s) ds` differs from `y` by at most
  `C h^(m + κ)` at every mesh point `t = t₁, …, t_N`;
* if `1` is a collocation parameter, so does `u_h` itself, taken from the left.

The mesh may be nonuniform, with no bound on the ratios of its widths. -/
theorem volterraCollocation_nodal_error_le {κ : ℕ} (hc : Function.Injective c)
    (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) (hJ : ∀ ν < κ, collocationMoment c ν = 0)
    (hK : ContDiffOn ℝ (m + κ : ℕ) (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ (m + κ : ℕ) g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) :
    ∃ hbar > 0, ∃ C : ℝ, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh T h t →
      h < hbar → ∀ p : Fin N → ℝ[X], IsVolterraCollocation t c K g p →
        (∀ n : Fin N, |y (t n.succ) - (g (t n.succ) + ∑ k ∈ Finset.univ.filter (· ≤ n),
            ∫ s in t k.castSucc..t k.succ, K (t n.succ) s * (p k).eval s)| ≤ C * h ^ (m + κ)) ∧
          (1 ∈ Set.range c → ∀ n : Fin N, |y (t n.succ) - (p n).eval (t n.succ)| ≤
            C * h ^ (m + κ)) := by
  by_cases hT : 0 < T
  case neg =>
    refine ⟨1, one_pos, 0, fun N t h ht _ p _ ↦ ?_⟩
    have hN (n : Fin N) : False := by
      linarith [ht.nonneg n.castSucc, ht.sub_pos n, ht.le n.succ]
    exact ⟨fun n ↦ (hN n).elim, fun _ n ↦ (hN n).elim⟩
  have hle : ((m : ℕ) : WithTop ℕ∞) ≤ (m + κ : ℕ) := by exact_mod_cast Nat.le_add_right m κ
  obtain ⟨hbar, hbar0, C₀, hC₀⟩ :=
    exists_volterraCollocation_error_le hc hc01 (hK.of_le hle) (hg.of_le hle) hy heq
  obtain ⟨Y, hY⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  obtain ⟨R, hR, hRK, -, -⟩ := exists_volterra_resolvent hK.continuousOn
  obtain ⟨M, hM0, hM⟩ := CollocationCell.exists_abs_integral_le (D := (1 + T) * (Y + |C₀|))
    hc hc01 hJ hK hg hT (hK.of_volterra_resolvent_eq (n := (m + κ : ℕ)) hR hRK)
  refine ⟨min hbar 1, lt_min hbar0 one_pos, M * T, fun N t h ht hh p hp ↦ ?_⟩
  have hD (k : Fin N) (s : ℝ) (hs : s ∈ Icc (t k.castSucc) (t k.succ)) :
      |(p k).eval s| ≤ Y + |C₀| := by
    have hh0 : 0 ≤ h := (ht.sub_pos k).le.trans (ht.sub_le k)
    have herr := hC₀ N t h ht (hh.trans_le (min_le_left _ _)) p hp k s hs
    have hhm : C₀ * h ^ m ≤ |C₀| := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self C₀) (pow_nonneg hh0 m)).trans ?_
      exact mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ hh0 (hh.le.trans (min_le_right _ _)))
    have hys := hY s ⟨(ht.nonneg _).trans hs.1, hs.2.trans (ht.le _)⟩
    rw [abs_sub_comm] at herr
    calc |(p k).eval s| ≤ |y s| + |(p k).eval s - y s| := by
          simpa using abs_add_le (y s) ((p k).eval s - y s)
      _ ≤ _ := add_le_add hys (herr.trans hhm)
  obtain ⟨u, hu, hup⟩ := exists_intervalIntegrable_eq_eval ht.strictMono p
  have hnodal (n : Fin N) := abs_sub_iterate_le ht hp hc01 hK.continuousOn hR hRK hy heq hD hu hup
    hM0 hM n
  refine ⟨hnodal, ?_⟩
  -- At a mesh point that is a collocation point, `u_h` equals the iterated solution.
  rintro ⟨j, hj⟩ n
  have h := (isVolterraCollocation_iff.1 hp).2 n j
  rw [hj, one_mul, add_sub_cancel, add_assoc] at h
  rw [h]
  convert hnodal n using 4
  rw [filter_le_eq_insert, Finset.sum_insert (by simp), add_comm]

end Mesh

end TauCeti
