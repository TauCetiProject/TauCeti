/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.DualFunctional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Polynomial.Eval.SpanSubPow
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Spline.BSpline.Marsden
import TauCeti.Analysis.Spline.BSpline.Stability
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.BoundedSmul
import TauCeti.MeasureTheory.Integral.Bochner.LinearExtension

/-!
# Quasi-interpolants for B-splines

For nondecreasing knots `t` and nondegenerate B-splines `N_j = bSpline t k j`, `j < n`, there are
linear functionals `λ_j` on all real functions such that

* `λ_i (∑_{j<n} c_j N_j) = c_i`;
* `|λ_i f| ≤ C h_i^(-1/p) ‖f‖_{Lᵖ[t i, t (i+k+1)]}`, with `h_i = t (i+k+1) - t i`, for
  `1 ≤ p ≤ ∞` and every `f` (the right side is `∞` unless `f ∈ Lᵖ` there);
* the quasi-interpolant `Q f = ∑_{j<n} λ_j(f) N_j` satisfies, on every knot interval
  `[t l, t (l+1))` with `k ≤ l < n` and for every polynomial `P` of degree at most `k`,
  `‖f - Q f‖_{Lᵖ[t l, t (l+1))} ≤ C ‖f - P‖_{Lᵖ[t (l-k), t (l+k+1)]}`,

with a constant `C` depending only on `k`. The second bound makes `Q` bounded from
`Lᵖ[t 0, t (n+k)]` to `Lᵖ[t k, t n]` with the same constant, and since `Q` reproduces splines,
Lebesgue's lemma bounds `‖f - Q f‖_{Lᵖ[t k, t n]}` by `(1 + C) ‖f - s‖_{Lᵖ[t 0, t (n+k)]}` for
every spline `s`. For knots clamped on `[t k, t n]` the two intervals coincide, so `Q f` is a
near-best approximation: `‖f - Q f‖_p ≤ (1 + C) dist(f, S)` in `Lᵖ[t k, t n]`, with `S` the span
of the `N_j`, `j < n`.

The functional `λ_j` is integration against a local dual density of `N_j`, extended linearly
from the functions for which the integral exists. The density is taken for the knots extended to
the left by `k` copies of `t 0`; it then maps the power `x ↦ (y - x) ^ k` to the coefficient
`(y - t (j+1)) ⋯ (y - t (j+k))` of Marsden's identity, so that `Q` reproduces polynomials of
degree at most `k` on `[t k, t n)`.

## Main results

* `Monotone.exists_dual_bSpline_sub_pow`: a local dual density of `N_j` that also maps
  `x ↦ (y - x) ^ k` to its Marsden coefficient.
* `Monotone.exists_dual_bSpline_linearMap`: the corresponding linear functional on all functions,
  with its `Lᵖ` bound.
* `TauCeti.exists_quasiInterpolant`: the quasi-interpolant and its local near-best estimate.
* `Monotone.eLpNorm_sub_sum_mul_bSpline_le`: Lebesgue's lemma,
  `‖f - Q f‖_{Lᵖ[t k, t n]} ≤ (1 + C) ‖f - s‖_{Lᵖ[t 0, t (n+k)]}` for every spline `s`.
* `TauCeti.IsClamped.eLpNorm_sub_sum_mul_bSpline_le_mul_iInf`: for clamped knots, `Q f` is a
  near-best approximation of `f` from the spline space in `Lᵖ[t k, t n]`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer (1993), Chapter 5,
  (4.3), p. 144, for Lebesgue's lemma, (4.10)-(4.12), p. 146, Theorem 4.4, (4.15), and
  Theorem 4.5, (4.18), pp. 147-148.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press (2007),
  Theorem 6.18, (6.41), p. 224, for point functionals.
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal NNReal Polynomial

namespace TauCeti

/-- **Local dual densities reproducing Marsden coefficients.** For nondecreasing knots and
`t j < t (j+k+1)` there is a continuous function `g`, zero outside `(t j, t (j+k+1))` and bounded
by `(2k+3) 9^k / (t (j+k+1) - t j)`, such that `∫ g * bSpline t k i` is `1` for `i = j` and `0`
for every other `i`, and `∫ g(x) (y - x) ^ k dx = (y - t (j+1)) ⋯ (y - t (j+k))` for every `y`. -/
theorem _root_.Monotone.exists_dual_bSpline_sub_pow {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ)
    {j : ℕ} (hj : t j < t (j + k + 1)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∉ Ioo (t j) (t (j + k + 1)), g x = 0) ∧
      (∀ x, |g x| ≤ (2 * k + 3) * 9 ^ k / (t (j + k + 1) - t j)) ∧
      (∀ i, ∫ x, g x * bSpline t k i x = if i = j then 1 else 0) ∧
      ∀ y, ∫ x, g x * (y - x) ^ k = ∏ m ∈ Finset.Icc 1 k, (y - t (j + m)) := by
  -- Prepend `k` copies of `t 0`: the B-spline `N_i` becomes `N'_{i+k}`, and the support of the
  -- density lies in the interval `[t' k, ∞)` where Marsden's identity for `t'` holds.
  set t' : ℕ → ℝ := fun m ↦ t (m - k)
  have ht' : Monotone t' := fun a b h ↦ ht (Nat.sub_le_sub_right h k)
  have hshift (m : ℕ) : t' (m + k) = t m := by simp only [t', Nat.add_sub_cancel]
  have hN (i : ℕ) : bSpline t k i = bSpline t' k (i + k) :=
    (bSpline_comp_sub_right t k k i).symm
  have e2 : t' (j + k + k + 1) = t (j + k + 1) := by rw [← hshift]; congr 1; omega
  obtain ⟨g, hg, hg0, hgb, hgd⟩ :=
    ht'.exists_dual_bSpline k (j := j + k) (by rwa [hshift, e2])
  rw [hshift, e2] at hg0 hgb
  have hgn (x : ℝ) : ‖g x‖ ≤ (2 * k + 3) * 9 ^ k / (t (j + k + 1) - t j) := by
    simpa only [Real.norm_eq_abs] using hgb x
  have hint (i : ℕ) : Integrable (fun x ↦ g x * bSpline t' k i x) :=
    (integrable_bSpline t' k i).bdd_mul hg.aestronglyMeasurable (.of_forall hgn)
  refine ⟨g, hg, hg0, hgb, fun i ↦ ?_, fun y ↦ ?_⟩
  · rw [hN, hgd]
    simp only [Nat.add_right_cancel_iff]
  -- On the support of `g`, Marsden's identity for `t'` with `j + k + k + 1` B-splines applies.
  let c (i : ℕ) := ∏ m ∈ Finset.Icc 1 k, (y - t' (i + m))
  have hmars (x : ℝ) : g x * (y - x) ^ k =
      g x * ∑ i : Fin (j + k + k + 1), c i.val * bSpline t' k i.val x := by
    by_cases hx : x ∈ Ioo (t j) (t (j + k + 1))
    · have hx' : x ∈ Ico (t' k) (t' (j + k + k + 1)) := by
        rw [e2, show t' k = t 0 by simp only [t', Nat.sub_self]]
        exact ⟨(ht (Nat.zero_le j)).trans hx.1.le, hx.2⟩
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ c i * bSpline t' k i x), marsden_identity ht' hx' y]
    · rw [hg0 x hx, zero_mul, zero_mul]
  let r : Fin (j + k + k + 1) := ⟨j + k, by omega⟩
  have hd (i : Fin (j + k + k + 1)) :
      ∫ x, g x * bSpline t' k i.val x = if i = r then 1 else 0 := by
    simp only [hgd, ← Fin.val_inj, r]
  have hrec := integral_mul_sum_mul_of_biorthogonal (j := r) (g := g)
    (φ := fun i ↦ bSpline t' k i.val) (fun i ↦ c i.val) (fun i ↦ hint i.val) hd
  rw [integral_congr_ae (.of_forall hmars), hrec]
  dsimp only [c, r]
  refine prod_congr rfl fun m _ ↦ ?_
  rw [← hshift (j + m)]
  congr 2
  omega

/-- **Local dual functionals on all functions.** For nondecreasing knots and
`h = t (j+k+1) - t j > 0` there is a linear functional `L` on all real functions with
`L (bSpline t k i) = 1` for `i = j` and `0` for every other `i`, which maps the power
`x ↦ (y - x) ^ k` to `(y - t (j+1)) ⋯ (y - t (j+k))`, and such that
`|L f| ≤ (2k+3) 9^k h^(-1/p) ‖f‖_p` for `1 ≤ p ≤ ∞` and every `f`, with the `Lᵖ` seminorm on
`[t j, t (j+k+1)]` and `1/∞ = 0`. -/
theorem _root_.Monotone.exists_dual_bSpline_linearMap {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ)
    {j : ℕ} (hj : t j < t (j + k + 1)) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ, (∀ i, L (bSpline t k i) = if i = j then 1 else 0) ∧
      (∀ y, L (fun x ↦ (y - x) ^ k) = ∏ m ∈ Finset.Icc 1 k, (y - t (j + m))) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℝ → ℝ,
        ENNReal.ofReal |L f| ≤ ((2 * k + 3) * 9 ^ k : ℝ≥0∞) *
          ENNReal.ofReal (t (j + k + 1) - t j) ^ (-(p.toReal)⁻¹) *
            eLpNorm f p (volume.restrict (Icc (t j) (t (j + k + 1)))) := by
  obtain ⟨g, hg, hg0, hgb, hgd, hgm⟩ := ht.exists_dual_bSpline_sub_pow k hj
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_eq_integral (𝕜 := ℝ) (volume : Measure ℝ) (E := ℝ)
  set W := Icc (t j) (t (j + k + 1))
  have hgn (x : ℝ) : ‖g x‖ ≤ (2 * k + 3) * 9 ^ k / (t (j + k + 1) - t j) := by
    simpa only [Real.norm_eq_abs] using hgb x
  have hg0' (x : ℝ) (hx : x ∉ W) : g x = 0 := hg0 x fun h ↦ hx (Ioo_subset_Icc_self h)
  have hgc : HasCompactSupport g := HasCompactSupport.intro isCompact_Icc hg0'
  refine ⟨Λ ∘ₗ LinearMap.mulLeft ℝ g, fun i ↦ ?_, fun y ↦ ?_, fun p hp f ↦ ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hΛ (g * bSpline t k i)
      ((integrable_bSpline t k i).bdd_mul hg.aestronglyMeasurable (.of_forall hgn))]
    simp only [Pi.mul_apply]
    exact hgd i
  · rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hΛ (g * fun x ↦ (y - x) ^ k)
      ((hg.mul (by fun_prop)).integrable_of_hasCompactSupport hgc.mul_right)]
    simp only [Pi.mul_apply]
    exact hgm y
  have hC : ENNReal.ofReal ((2 * k + 3) * 9 ^ k) = (2 * k + 3) * 9 ^ k := by
    exact_mod_cast ENNReal.ofReal_natCast ((2 * k + 3) * 9 ^ k)
  have hh := (ENNReal.ofReal_pos.2 (sub_pos.2 hj)).ne'
  have hfac : ((2 * k + 3) * 9 ^ k : ℝ≥0∞) * ENNReal.ofReal (t (j + k + 1) - t j) ^
      (-(p.toReal)⁻¹) ≠ 0 :=
    mul_ne_zero (by positivity) (ENNReal.rpow_pos (pos_iff_ne_zero.2 hh) ENNReal.ofReal_ne_top).ne'
  rcases eq_top_or_lt_top (eLpNorm f p (volume.restrict W)) with htop | hlt
  · rw [htop, ENNReal.mul_top hfac]
    exact le_top
  have hfW : MemLp f p (volume.restrict W) :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 hlt
  have hgf : Integrable (fun x ↦ g x * f x) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ fun x hx ↦ by
      rw [hg0' x hx, zero_mul]
    exact (hfW.integrable hp).bdd_mul hg.aestronglyMeasurable.restrict (.of_forall hgn)
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hΛ (g * f) hgf, ← Real.eNorm_eq_ofReal_abs]
  simp only [Pi.mul_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hg0' x hx, zero_mul]]
  have hA (x : ℝ) : ‖g x • ContinuousLinearMap.id ℝ ℝ‖ ≤
      (2 * k + 3) * 9 ^ k / (t (j + k + 1) - t j) := by
    simpa only [norm_smul, ContinuousLinearMap.norm_id, mul_one] using hgn x
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hC,
    Measure.restrict_apply_univ, Real.volume_Icc, W] using
    eNorm_integral_apply_le_eLpNorm (A := fun x ↦ g x • ContinuousLinearMap.id ℝ ℝ)
      (μ := volume.restrict W) (C := (2 * k + 3) * 9 ^ k) hp (.of_forall fun x ↦ by
        simpa only [measureReal_restrict_apply_univ, W, Real.volume_real_Icc_of_le hj.le]
          using hA x) f

/-- If the functionals `L j`, `j < n`, map `x ↦ (y - x) ^ k` to the Marsden coefficients of
`N_j`, then `∑_{j<n} L j (P) N_j(x) = P(x)` on `[t k, t n)` for every polynomial `P` of degree at
most `k`. -/
private theorem sum_map_eval_mul_bSpline {t : ℕ → ℝ} (ht : Monotone t) {k n : ℕ}
    {L : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ j < n, ∀ y, L j (fun x ↦ (y - x) ^ k) = ∏ m ∈ Finset.Icc 1 k, (y - t (j + m)))
    {x : ℝ} (hx : x ∈ Ico (t k) (t n)) {P : ℝ[X]} (hP : P.natDegree ≤ k) :
    ∑ j ∈ range n, L j (fun x ↦ P.eval x) * bSpline t k j x = P.eval x := by
  let Φ : (ℝ → ℝ) →ₗ[ℝ] ℝ := ∑ j ∈ range n, bSpline t k j x • L j
  have hΦ (u : ℝ → ℝ) : Φ u = ∑ j ∈ range n, L j u * bSpline t k j x := by
    simp only [Φ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      mul_comm (bSpline t k _ x)]
  rw [← hΦ]
  refine LinearMap.eqOn_span (f := Φ) (g := LinearMap.proj x) ?_
    (Polynomial.eval_mem_span_sub_pow hP)
  rintro _ ⟨y, rfl⟩
  simp only [hΦ, LinearMap.proj_apply, marsden_identity ht hx y]
  exact sum_congr rfl fun j hj ↦ by rw [hL j (mem_range.1 hj)]

/-- The triangle inequality behind Lebesgue's lemma. Let the operator `Q f = ∑_{j<n} L j (f) N_j`,
for linear functionals `L j` and functions `N_j`, reproduce `s` on a measurable set `A ⊆ B`, and
let `‖Q (f - s)‖_p ≤ C ‖f - s‖_p` with the `Lᵖ` seminorm on `A` on the left and on `B` on the
right. Then `‖f - Q f‖_p ≤ (1 + C) ‖f - s‖_p` with the same seminorms. -/
private theorem eLpNorm_sub_sum_map_mul_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {L : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ} {N : ℕ → ℝ → ℝ} {A B : Set ℝ} (hA : MeasurableSet A) (hAB : A ⊆ B)
    {C : ℝ≥0∞} {f s : ℝ → ℝ} (hs : ∀ x ∈ A, ∑ j ∈ range n, L j s * N j x = s x)
    (hQ : eLpNorm (fun x ↦ ∑ j ∈ range n, L j (fun y ↦ f y - s y) * N j x) p
      (volume.restrict A) ≤ C * eLpNorm (fun x ↦ f x - s x) p (volume.restrict B)) :
    eLpNorm (fun x ↦ f x - ∑ j ∈ range n, L j f * N j x) p (volume.restrict A) ≤
      (1 + C) * eLpNorm (fun x ↦ f x - s x) p (volume.restrict B) := by
  set g : ℝ → ℝ := fun x ↦ f x - s x
  have hfg : f = g + s := funext fun x ↦ by simp only [g, Pi.add_apply, sub_add_cancel]
  -- `Q` reproduces `s` on `A`, so `f - Q f = g - Q g` there.
  have heq (x : ℝ) (hx : x ∈ A) : f x - ∑ j ∈ range n, L j f * N j x =
      (g - fun x ↦ ∑ j ∈ range n, L j g * N j x) x := by
    conv_lhs => rw [hfg]
    simp only [map_add, add_mul, sum_add_distrib, hs x hx, Pi.sub_apply, Pi.add_apply]
    ring
  rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hA heq), add_mul, one_mul]
  exact (eLpNorm_sub_le hp).trans
    (add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hAB le_rfl)) hQ)

/-- On the knot interval `[t l, t (l+1))` with `k ≤ l < n`, only the B-splines `N_j` with
`l - k ≤ j ≤ l` contribute to `∑_{j<n} a_j N_j`. They are the first `k + 1` B-splines for the
knots shifted by `l - k`. -/
private theorem sum_mul_bSpline_eq_sum_shift {t : ℕ → ℝ} (ht : Monotone t) {k n l : ℕ}
    (hkl : k ≤ l) (hln : l < n) (a : ℕ → ℝ) {x : ℝ} (hx : x ∈ Ico (t l) (t (l + 1))) :
    ∑ j ∈ range n, a j * bSpline t k j x =
      ∑ i ∈ range (k + 1), a (i + (l - k)) * bSpline (fun m ↦ t (m + (l - k))) k i x := by
  simp only [bSpline_comp_add_right]
  refine (sum_of_injOn (· + (l - k)) (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    (fun i hi ↦ ?_) (fun j _ hj ↦ ?_) fun _ _ ↦ rfl).symm
  · simp only [coe_range, Set.mem_Iio] at hi ⊢
    omega
  rw [bSpline_eq_zero_of_notMem ht k j, mul_zero]
  intro hxj
  have hjl : j ≤ l := not_lt.1 fun h ↦ (hxj.1.trans_lt hx.2).not_ge (ht h)
  have hlj : l ≤ j + k := not_lt.1 fun h ↦ (hx.1.trans_lt hxj.2).not_ge (ht h)
  exact hj ⟨j - (l - k), by simp only [coe_range, Set.mem_Iio]; omega, by dsimp only; omega⟩

/-- The local near-best estimate for a quasi-interpolant `Q f = ∑_{j<n} L j (f) N_j` whose
functionals satisfy the conclusions of `Monotone.exists_dual_bSpline_linearMap`: on a knot
interval `[t l, t (l+1))` with `k ≤ l < n`, `‖f - Q f‖_p ≤ (1 + (2k+3) 9^k) ‖f - P‖_p` with the
`Lᵖ` seminorm on `[t (l-k), t (l+k+1)]` on the right, for every polynomial `P` of degree at
most `k`. -/
private theorem eLpNorm_sub_sum_mul_bSpline_Ico_le {t : ℕ → ℝ} (ht : Monotone t) {k n l : ℕ}
    (hkl : k ≤ l) (hln : l < n) {p : ℝ≥0∞} (hp : 1 ≤ p) {L : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ}
    (hrep : ∀ j < n, ∀ y, L j (fun x ↦ (y - x) ^ k) = ∏ m ∈ Finset.Icc 1 k, (y - t (j + m)))
    (hL : ∀ j < n, ∀ f : ℝ → ℝ, ENNReal.ofReal |L j f| ≤
      ((2 * k + 3) * 9 ^ k : ℝ≥0∞) * ENNReal.ofReal (t (j + k + 1) - t j) ^ (-(p.toReal)⁻¹) *
        eLpNorm f p (volume.restrict (Icc (t j) (t (j + k + 1)))))
    (f : ℝ → ℝ) {P : ℝ[X]} (hP : P.natDegree ≤ k) :
    eLpNorm (fun x ↦ f x - ∑ j ∈ range n, L j f * bSpline t k j x) p
        (volume.restrict (Ico (t l) (t (l + 1)))) ≤
      (1 + (2 * k + 3) * 9 ^ k : ℝ≥0∞) * eLpNorm (fun x ↦ f x - P.eval x) p
        (volume.restrict (Icc (t (l - k)) (t (l + k + 1)))) := by
  refine eLpNorm_sub_sum_map_mul_le hp measurableSet_Ico
    (Ico_subset_Icc_self.trans (Icc_subset_Icc (ht (by omega)) (ht (by omega))))
    (fun x hx ↦ sum_map_eval_mul_bSpline ht hrep
      ⟨(ht hkl).trans hx.1, hx.2.trans_le (ht hln)⟩ hP) ?_
  -- Bound `Q (f - P)` by the `Lᵖ` bound for the `k + 1` B-splines of the shifted knots.
  have ht' : Monotone fun m ↦ t (m + (l - k)) := fun _ _ h ↦ ht (Nat.add_le_add_right h _)
  have hQ := ht'.eLpNorm_sum_mul_bSpline_le_mul_eLpNorm (k := k) (n := k + 1) hp
    (C := (2 * k + 3) * 9 ^ k) (a := fun i ↦ L (i + (l - k)) fun x ↦ f x - P.eval x)
    (fun x ↦ f x - P.eval x) fun i hi _ ↦ by
      rw [show i + k + 1 + (l - k) = i + (l - k) + k + 1 by omega]
      exact hL (i + (l - k)) (by omega) _
  rw [show k + (l - k) = l by omega, show k + 1 + (l - k) = l + 1 by omega, Nat.zero_add,
    show k + 1 + k + (l - k) = l + k + 1 by omega] at hQ
  rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦
    sum_mul_bSpline_eq_sum_shift ht hkl hln _ hx)]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)).trans hQ

/-- **Quasi-interpolants for B-splines.** There is a constant `C`, depending only on the degree
`k`, with the following property. For nondecreasing knots `t` and `n` B-splines `N_j` of degree
`k` with `t j < t (j+k+1)` for `j < n`, there are linear functionals `L j` on all real functions
such that

* `L i (∑_{j<n} c_j N_j) = c_i` for `i < n`;
* `|L i f| ≤ C h_i^(-1/p) ‖f‖_p` for `i < n`, `1 ≤ p ≤ ∞` and every `f`, with
  `h_i = t (i+k+1) - t i`, the `Lᵖ` seminorm on `[t i, t (i+k+1)]` and `1/∞ = 0`;
* for `k ≤ l < n`, `1 ≤ p ≤ ∞`, every `f` and every polynomial `P` of degree at most `k`,
  `‖f - ∑_{j<n} L j (f) N_j‖_p ≤ C ‖f - P‖_p`, with the `Lᵖ` seminorm on `[t l, t (l+1))` on the
  left and on `[t (l-k), t (l+k+1)]` on the right.

The bounds hold trivially when the right side is infinite, for instance when `f` is not
a.e. strongly measurable there. -/
theorem exists_quasiInterpolant (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (t : ℕ → ℝ) (n : ℕ), Monotone t → (∀ j < n, t j < t (j + k + 1)) →
      ∃ L : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ,
        (∀ (c : ℕ → ℝ) (i : ℕ), i < n →
          L i (fun x ↦ ∑ j ∈ Finset.range n, c j * bSpline t k j x) = c i) ∧
        (∀ p : ℝ≥0∞, 1 ≤ p → ∀ i < n, ∀ f : ℝ → ℝ,
          ENNReal.ofReal |L i f| ≤
            C * ENNReal.ofReal (t (i + k + 1) - t i) ^ (-(p.toReal)⁻¹) *
              eLpNorm f p (volume.restrict (Icc (t i) (t (i + k + 1))))) ∧
        (∀ p : ℝ≥0∞, 1 ≤ p → ∀ l, k ≤ l → l < n → ∀ f : ℝ → ℝ,
          ∀ P : ℝ[X], P.natDegree ≤ k →
            eLpNorm (fun x ↦ f x - ∑ j ∈ Finset.range n, L j f * bSpline t k j x) p
                (volume.restrict (Ico (t l) (t (l + 1)))) ≤
              C * eLpNorm (fun x ↦ f x - P.eval x) p
                (volume.restrict (Icc (t (l - k)) (t (l + k + 1))))) := by
  refine ⟨1 + (2 * k + 3) * 9 ^ k, fun t n ht hdeg ↦ ?_⟩
  choose! L hL using fun j (hj : j < n) ↦ ht.exists_dual_bSpline_linearMap k (hdeg j hj)
  have hC : (((1 + (2 * k + 3) * 9 ^ k : ℝ≥0)) : ℝ≥0∞) = 1 + (2 * k + 3) * 9 ^ k := by
    norm_cast
  refine ⟨L, fun c i hi ↦ ?_, fun p hp i hi f ↦ ((hL i hi).2.2 p hp f).trans ?_,
    fun p hp l hkl hln f P hP ↦ ?_⟩
  · have hfun : (fun x ↦ ∑ j ∈ range n, c j * bSpline t k j x) =
        ∑ j ∈ range n, c j • bSpline t k j := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [hfun, map_sum, map_smul, (hL i hi).1, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', Finset.mem_range, hi, ite_true]
  · rw [hC]
    gcongr
    exact le_add_self
  · rw [hC]
    exact eLpNorm_sub_sum_mul_bSpline_Ico_le ht hkl hln hp (fun j hj ↦ (hL j hj).2.1)
      (fun j hj ↦ (hL j hj).2.2 p hp) f hP

/-- **Lebesgue's lemma for quasi-interpolants.** For nondecreasing knots and `1 ≤ p ≤ ∞`, let
the linear functionals `L j`, `j < n`, satisfy `|L j f| ≤ C h_j^(-1/p) ‖f‖_p` whenever
`t j < t (j+k+1)`, with `h_j = t (j+k+1) - t j` and the `Lᵖ` seminorm on `[t j, t (j+k+1)]`, and
let them recover the coefficients of the spline `s = ∑_{j<n} c_j N_j`. Then for every function
`f` the quasi-interpolant `Q f = ∑_{j<n} L j (f) N_j` satisfies
`‖f - Q f‖_p ≤ (1 + C) ‖f - s‖_p`, with the `Lᵖ` seminorm on `[t k, t n]` on the left and on
`[t 0, t (n+k)]` on the right. -/
theorem _root_.Monotone.eLpNorm_sub_sum_mul_bSpline_le {t : ℕ → ℝ} (ht : Monotone t) {k n : ℕ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0∞} {L : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ i < n, t i < t (i + k + 1) → ∀ f : ℝ → ℝ, ENNReal.ofReal |L i f| ≤
      C * ENNReal.ofReal (t (i + k + 1) - t i) ^ (-(p.toReal)⁻¹) *
        eLpNorm f p (volume.restrict (Icc (t i) (t (i + k + 1)))))
    {c : ℕ → ℝ} (hrep : ∀ i < n, L i (fun x ↦ ∑ j ∈ range n, c j * bSpline t k j x) = c i)
    (f : ℝ → ℝ) :
    eLpNorm (fun x ↦ f x - ∑ j ∈ range n, L j f * bSpline t k j x) p
        (volume.restrict (Icc (t k) (t n))) ≤
      (1 + C) * eLpNorm (fun x ↦ f x - ∑ j ∈ range n, c j * bSpline t k j x) p
        (volume.restrict (Icc (t 0) (t (n + k)))) := by
  refine eLpNorm_sub_sum_map_mul_le hp measurableSet_Icc
    (Icc_subset_Icc (ht (Nat.zero_le k)) (ht (by omega)))
    (fun x _ ↦ sum_congr rfl fun j hj ↦ by rw [hrep j (mem_range.1 hj)])
    (ht.eLpNorm_sum_mul_bSpline_le_mul_eLpNorm hp _ fun j hj hpos ↦ hL j hj hpos _)

/-- **Near-best approximation by quasi-interpolants.** For knots clamped on `[t k, t n]`,
`1 ≤ p ≤ ∞` and linear functionals `L j`, `j < n`, that recover the coefficients of every spline
`∑_{j<n} c_j N_j` and satisfy `|L j f| ≤ C h_j^(-1/p) ‖f‖_p` as in
`Monotone.eLpNorm_sub_sum_mul_bSpline_le`, the quasi-interpolant `Q f = ∑_{j<n} L j (f) N_j` has
error `‖f - Q f‖_p` at most `1 + C` times the distance from `f` to the splines
`∑_{j<n} c_j N_j`, both in `Lᵖ[t k, t n]`. When the B-splines `N_j`, `j < n`, are
nondegenerate, the functionals of `TauCeti.exists_quasiInterpolant` satisfy these hypotheses, with
a constant depending only on `k`. -/
theorem IsClamped.eLpNorm_sub_sum_mul_bSpline_le_mul_iInf {t : ℕ → ℝ} {k n : ℕ}
    (ht : IsClamped t k n) {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0} {L : ℕ → (ℝ → ℝ) →ₗ[ℝ] ℝ}
    (hrep : ∀ (c : ℕ → ℝ) (i : ℕ), i < n →
      L i (fun x ↦ ∑ j ∈ range n, c j * bSpline t k j x) = c i)
    (hL : ∀ i < n, t i < t (i + k + 1) → ∀ f : ℝ → ℝ, ENNReal.ofReal |L i f| ≤
      C * ENNReal.ofReal (t (i + k + 1) - t i) ^ (-(p.toReal)⁻¹) *
        eLpNorm f p (volume.restrict (Icc (t i) (t (i + k + 1)))))
    (f : ℝ → ℝ) :
    eLpNorm (fun x ↦ f x - ∑ j ∈ range n, L j f * bSpline t k j x) p
        (volume.restrict (Icc (t k) (t n))) ≤
      (1 + C) * ⨅ c : ℕ → ℝ, eLpNorm (fun x ↦ f x - ∑ j ∈ range n, c j * bSpline t k j x) p
        (volume.restrict (Icc (t k) (t n))) := by
  have hI : Icc (t 0) (t (n + k)) = Icc (t k) (t n) := by
    rw [ht.left 0 (Nat.zero_le k), ht.right (n + k) (by omega) le_rfl]
  rw [ENNReal.mul_iInf_of_ne (by positivity) (by simp)]
  refine le_iInf fun c ↦ ?_
  simpa only [hI] using ht.monotone.eLpNorm_sub_sum_mul_bSpline_le hp hL (hrep c) f

end TauCeti
