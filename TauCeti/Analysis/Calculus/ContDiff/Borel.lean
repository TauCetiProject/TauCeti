/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Borel's lemma

Borel's lemma produces a smooth function of a real variable `t` with prescribed derivatives at
`t = 0`. The building block is a cutoff of `t ^ k / k! • A` near `t = 0`: its derivatives at `0`
vanish except for the one of order `k`, which is `A`, and shrinking its support makes its
derivatives of order less than `k` as small as desired
(`TauCeti.exists_contDiff_iteratedDeriv_eq_ite_norm_iteratedFDeriv_le`). The sum of these cutoffs
over all `k` converges together with all its derivatives (`TauCeti.exists_smooth_endpoint_jets`).

This file also proves the version in which the derivatives are smooth compactly supported
functions `a m : E → F` on a normed space. The solution is a series `∑ₘ cₘ(t) • a m x`, where `cₘ`
is a cutoff of `t ^ m / m!` near `t = 0`: its derivatives at `0` vanish except for the one of order
`m`, which is `1`. Shrinking the support of `cₘ` makes the derivatives of order less than `m` of the
`m`-th term as small as desired, so the series converges together with all its derivatives.

## Main results

* `TauCeti.exists_contDiff_iteratedDeriv_eq_ite_norm_iteratedFDeriv_le`: a small function with a
  single prescribed derivative at `0`.
* `TauCeti.exists_smooth_endpoint_jets`: Borel's lemma, any derivatives at `0` are realized by a
  smooth function on `ℝ`.
* `TauCeti.exists_contDiff_norm_iteratedFDeriv_smul_le`: the cutoffs making one term small.
* `TauCeti.exists_contDiff_hasSum_iteratedFDeriv_smul`: the series is smooth and can be
  differentiated term by term. In particular its derivatives in `t` at `t = 0` are the functions
  `a m`, and its derivatives along any curve can be computed term by term.

The version for functions on a manifold, without assumptions on their supports, is
`TauCeti.exists_contMDiff_iteratedDeriv_fst_eq`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 1.2.6.

Public formalization references for the one-variable construction, which comes from the smooth
extension from a closed interval (`TauCeti.exists_smooth_extension_Icc`):
[lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
[PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter
open scoped ContDiff Topology

namespace TauCeti

noncomputable section OneVariable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A fixed smooth compactly supported cutoff equal to one near the origin. -/
private def endpointJetCutoff : ContDiffBump (0 : ℝ) := default

/-- The divided monomial realizing one prescribed derivative at the origin. -/
private def endpointJetPolynomial (k : ℕ) (A : E) (x : ℝ) : E :=
  (x ^ k / (k.factorial : ℝ)) • A

/-- The divided jet monomial is smooth. -/
private theorem endpointJetPolynomial_contDiff (k : ℕ) (A : E) :
    ContDiff ℝ ∞ (endpointJetPolynomial k A) :=
  ((contDiff_id.pow k).div_const _).smul_const A

/-- At the origin, its only nonzero iterated derivative is the prescribed derivative of the
given order. -/
private theorem endpointJetPolynomial_deriv (k m : ℕ) (A : E) :
    iteratedDeriv m (endpointJetPolynomial k A) 0 = if m = k then A else 0 := by
  unfold endpointJetPolynomial
  have hp : ContDiffAt ℝ m (fun x : ℝ ↦ x ^ k / (k.factorial : ℝ)) 0 := by fun_prop
  rw [iteratedDeriv_smul_const hp A, iteratedDeriv_div_const,
    iteratedDeriv_fun_pow_zero]
  by_cases h : m = k <;> simp [h, Nat.factorial_ne_zero]

/-- The compactly supported cutoff of one divided jet monomial. -/
private def endpointJetBase (k : ℕ) (A : E) (x : ℝ) : E :=
  endpointJetCutoff x • endpointJetPolynomial k A x

/-- The cutoff jet monomial is smooth. -/
private theorem endpointJetBase_contDiff (k : ℕ) (A : E) :
    ContDiff ℝ ∞ (endpointJetBase k A) :=
  endpointJetCutoff.contDiff.smul (endpointJetPolynomial_contDiff k A)

/-- The cutoff jet monomial has compact support. -/
private theorem endpointJetBase_hasCompactSupport (k : ℕ) (A : E) :
    HasCompactSupport (endpointJetBase k A) :=
  endpointJetCutoff.hasCompactSupport.smul_right

/-- The cutoff jet agrees with its divided monomial near the origin. -/
private theorem endpointJetBase_eventually_eq (k : ℕ) (A : E) :
    endpointJetBase k A =ᶠ[𝓝 0] endpointJetPolynomial k A := by
  filter_upwards [endpointJetCutoff.eventuallyEq_one] with x hx
  simp only [endpointJetBase, hx, Pi.one_apply, one_smul]

/-- Shrinking the cutoff in the variable leaves the germ at the origin of a jet unchanged. -/
private theorem endpointJetBase_rescale_eventually_eq (k : ℕ) (A : E) {r : ℝ} (hr : r ≠ 0) :
    (fun x : ℝ ↦ r ^ k • endpointJetBase k A (r⁻¹ • x)) =ᶠ[𝓝 0] endpointJetPolynomial k A := by
  have hc : Tendsto (fun x : ℝ ↦ r⁻¹ • x) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, smul_zero] using
      (continuous_const_smul r⁻¹).continuousAt (x := (0 : ℝ))
  filter_upwards [hc.eventually (endpointJetBase_eventually_eq k A)] with x hx
  rw [hx]
  unfold endpointJetPolynomial
  rw [smul_eq_mul, smul_smul, mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hr, one_pow, one_mul]

/-- The rescaling `r ^ k • φ (r⁻¹ • x)` multiplies the derivatives of order less than `k` by at
most `r`. -/
private theorem norm_iteratedFDeriv_rescale_le {φ : ℝ → E} (hφ : ContDiff ℝ ∞ φ) {k m : ℕ}
    (hm : m < k) {C r : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ m φ x‖ ≤ C) (hr : 0 < r) (hr1 : r ≤ 1)
    (x : ℝ) : ‖iteratedFDeriv ℝ m (fun x : ℝ ↦ r ^ k • φ (r⁻¹ • x)) x‖ ≤ r * C := by
  have hm' : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hc : ContDiff ℝ ∞ (fun y : ℝ ↦ φ (r⁻¹ • y)) :=
    hφ.comp ((contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).const_smul r⁻¹)
  have hfactor : r ^ k * (r⁻¹) ^ m = r ^ (k - m) := by
    rw [pow_sub₀ r hr.ne' hm.le, inv_pow]
  have hpow : r ^ (k - m) ≤ r := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hr.le hr1 (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hm))
  rw [iteratedFDeriv_const_smul_apply' (i := m) (a := r ^ k) (hc.of_le hm').contDiffAt,
    iteratedFDeriv_comp_const_smul r⁻¹ (hφ.of_le hm')]
  simp only [smul_smul, smul_eq_mul]
  rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _)]
  exact mul_le_mul hpow (hC _) (norm_nonneg _) hr.le

/-- **A small function with a single prescribed derivative.** For every order `k` there is a smooth
function on `ℝ`, supported in any prescribed neighbourhood of `0`, whose derivatives at `0` vanish
except for that of order `k`, which is `A`, and whose derivatives of orders less than `k` are
uniformly as small as desired. -/
theorem exists_contDiff_iteratedDeriv_eq_ite_norm_iteratedFDeriv_le (k : ℕ) (A : E) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ x, δ ≤ |x| → f x = 0) ∧
      (∀ m < k, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ ε) ∧
      (∀ m, iteratedDeriv m f 0 = if m = k then A else 0) := by
  have hφ : ContDiff ℝ ∞ (endpointJetBase k A) := endpointJetBase_contDiff k A
  have hsupp : HasCompactSupport (endpointJetBase k A) := endpointJetBase_hasCompactSupport k A
  obtain ⟨B, hB0, hB⟩ := hsupp.exists_bound_iteratedFDeriv hφ k
  have hC : 0 < 1 + B := by linarith
  let r := min 1 (min (ε / (1 + B)) (δ / endpointJetCutoff.rOut))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (div_pos hε hC)
    (div_pos hδ endpointJetCutoff.rOut_pos))
  have hrC : r * (1 + B) ≤ ε :=
    (le_div_iff₀ hC).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ : endpointJetCutoff.rOut * r ≤ δ :=
    (le_div_iff₀' endpointJetCutoff.rOut_pos).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun x ↦ r ^ k • endpointJetBase k A (r⁻¹ • x),
    (hφ.comp ((contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).const_smul r⁻¹)).const_smul (r ^ k),
    (hsupp.comp_smul (inv_ne_zero hr.ne')).smul_left, fun x hx ↦ ?_, fun m hm x ↦ ?_, fun m ↦ ?_⟩
  · have h : endpointJetCutoff.rOut ≤ dist (r⁻¹ • x) 0 := by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hr, inv_mul_eq_div, le_div_iff₀ hr]
      exact hrδ.trans hx
    simp only [endpointJetBase, endpointJetCutoff.zero_of_le_dist h, zero_smul, smul_zero]
  · exact (norm_iteratedFDeriv_rescale_le hφ hm (fun x ↦ (hB m hm.le x).trans (by linarith)) hr
      (min_le_left _ _) x).trans hrC
  · exact ((endpointJetBase_rescale_eventually_eq k A hr.ne').iteratedDeriv_eq m).trans
      (endpointJetPolynomial_deriv k m A)

variable [CompleteSpace E]

/-- Endpoint jets have a genuine smooth representative on the real line. -/
theorem exists_smooth_endpoint_jets (A : ℕ → E) :
    ∃ f : ℝ → E, ContDiff ℝ ∞ f ∧ ∀ m, iteratedDeriv m f 0 = A m := by
  choose f hf hsupp _ hsmall hjet using fun k : ℕ ↦
    exists_contDiff_iteratedDeriv_eq_ite_norm_iteratedFDeriv_le k (A k) one_pos
      (ε := (1 / 2 : ℝ) ^ k) (by positivity)
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose B _ hB using fun m k : ℕ ↦
    (hsupp k).exists_bound_iteratedFDeriv (hf k) m
  let C : ℕ → ℕ → ℝ := fun m k ↦ if m < k then (1 / 2 : ℝ) ^ k else B m k
  have hCsummable (m : ℕ) : Summable (C m) := by
    apply hgeom.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop m] with k hk
    simp only [C, ite_eq_left hk]
  have hbound (m k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ m (f k) x‖ ≤ C m k := by
    by_cases h : m < k
    · simpa only [C, ite_eq_left h] using hsmall k m h x
    · simpa only [C, ite_eq_right h] using hB m k m le_rfl x
  let g : ℝ → E := fun x ↦ ∑' k, f k x
  have hg : ContDiff ℝ ∞ g :=
    contDiff_tsum hf (fun m _ ↦ hCsummable m) (fun m k x _ ↦ hbound m k x)
  refine ⟨g, hg, ?_⟩
  intro m
  have hd : iteratedFDeriv ℝ m g 0 = ∑' k, iteratedFDeriv ℝ m (f k) 0 :=
    iteratedFDeriv_tsum_apply hf (fun j _ ↦ hCsummable j)
      (fun j k x _ ↦ hbound j k x) (by simp) 0
  have hj : iteratedDeriv m g 0 = ∑' k, iteratedDeriv m (f k) 0 := by
    simp only [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
    rw [hd]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) E).symm.toContinuousLinearEquiv.map_tsum
  rw [hj]
  simp only [hjet]
  simpa only [eq_comm] using (tsum_ite_eq m (fun k ↦ A k))

end OneVariable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **One term of Borel's series.** For a smooth compactly supported function `a` and an order `k`,
there is a smooth function `c` on `ℝ`, supported in any prescribed neighbourhood of `0`, whose
derivatives at `0` vanish except for that of order `k`, which is `1`, and for which the derivatives
of `(t, x) ↦ c t • a x` of orders less than `k` are uniformly as small as desired. -/
theorem exists_contDiff_norm_iteratedFDeriv_smul_le (k : ℕ) {a : E → F} (ha : ContDiff ℝ ∞ a)
    (hs : HasCompactSupport a) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ (∀ t, δ ≤ |t| → c t = 0) ∧
      (∀ j, iteratedDeriv j c 0 = if j = k then 1 else 0) ∧
      ∀ m < k, ∀ p : ℝ × E, ‖iteratedFDeriv ℝ m (fun p : ℝ × E ↦ c p.1 • a p.2) p‖ ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := hs.exists_bound_iteratedFDeriv ha k
  have hD : 0 < 2 ^ k * (B + 1) := by positivity
  obtain ⟨c, hc, hcs, hcδ, hcε, hcj⟩ :=
    exists_contDiff_iteratedDeriv_eq_ite_norm_iteratedFDeriv_le k (1 : ℝ) hδ (div_pos hε hD)
  refine ⟨c, hc, hcs, hcδ, hcj, fun m hm p ↦ ?_⟩
  have hm' : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  calc ‖iteratedFDeriv ℝ m (fun p : ℝ × E ↦ c p.1 • a p.2) p‖
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun p : ℝ × E ↦ c p.1) p‖ *
          ‖iteratedFDeriv ℝ (m - i) (fun p : ℝ × E ↦ a p.2) p‖ :=
      norm_iteratedFDeriv_smul_le (hc.comp contDiff_fst) (ha.comp contDiff_snd) p hm'
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (ε / (2 ^ k * (B + 1))) * (B + 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ m := Finset.mem_range_succ_iff.1 hi
      have h₁ : ‖iteratedFDeriv ℝ i (fun p : ℝ × E ↦ c p.1) p‖ = ‖iteratedFDeriv ℝ i c p.1‖ :=
        Prod.norm_iteratedFDeriv_comp_fst p
      have h₂ : ‖iteratedFDeriv ℝ (m - i) (fun p : ℝ × E ↦ a p.2) p‖ =
          ‖iteratedFDeriv ℝ (m - i) a p.2‖ := Prod.norm_iteratedFDeriv_comp_snd p
      rw [h₁, h₂]
      gcongr
      · exact hcε i (hi'.trans_lt hm) _
      · exact (hB (m - i) ((m.sub_le i).trans hm.le) _).trans (by linarith)
    _ = 2 ^ m * (ε / (2 ^ k * (B + 1)) * (B + 1)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
      norm_cast
    _ ≤ 2 ^ k * (ε / (2 ^ k * (B + 1)) * (B + 1)) := by
      gcongr
      norm_num
    _ = ε := by field_simp

/-- **Borel summation with parameters.** For smooth compactly supported functions `a m` on a normed
space, there are smooth functions `c m` on `ℝ`, supported in any prescribed neighbourhood of `0`,
such that the derivative of `c m` of order `j` at `0` is `1` for `j = m` and `0` otherwise, and
such that the series `∑ₘ c m t • a m x` is smooth in `(t, x)` and can be differentiated term by term
to every order. -/
theorem exists_contDiff_hasSum_iteratedFDeriv_smul [CompleteSpace F] {a : ℕ → E → F}
    (ha : ∀ m, ContDiff ℝ ∞ (a m)) (hs : ∀ m, HasCompactSupport (a m)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℕ → ℝ → ℝ, (∀ m, ContDiff ℝ ∞ (c m)) ∧ (∀ m t, δ ≤ |t| → c m t = 0) ∧
      (∀ m j, iteratedDeriv j (c m) 0 = if j = m then 1 else 0) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E ↦ ∑' m, c m p.1 • a m p.2) ∧
      ∀ k p, HasSum (fun m ↦ iteratedFDeriv ℝ k (fun p : ℝ × E ↦ c m p.1 • a m p.2) p)
        (iteratedFDeriv ℝ k (fun p : ℝ × E ↦ ∑' m, c m p.1 • a m p.2) p) := by
  choose c hc hcs hcδ hcj hcε using fun m ↦ exists_contDiff_norm_iteratedFDeriv_smul_le m (ha m)
    (hs m) hδ (ε := (1 / 2 : ℝ) ^ m) (by positivity)
  have hterm (m : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × E ↦ c m p.1 • a m p.2) :=
    ((hc m).comp contDiff_fst).smul ((ha m).comp contDiff_snd)
  have hterms (m : ℕ) : HasCompactSupport (fun p : ℝ × E ↦ c m p.1 • a m p.2) :=
    .intro ((hcs m).prod (hs m)) fun p hp ↦ by
      rcases not_and_or.1 hp with h | h
      · rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport h, smul_zero]
  choose B _ hB using fun m k ↦ (hterms m).exists_bound_iteratedFDeriv (hterm m) k
  -- Beyond the order `k`, the terms have `k`-th derivatives bounded by a geometric series.
  let u : ℕ → ℕ → ℝ := fun k m ↦ if k < m then (1 / 2) ^ m else B m k
  have hu (k : ℕ) : Summable (u k) := by
    refine (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_gt_atTop k] with m hm
    simp [u, hm]
  have hbound (k m : ℕ) (p : ℝ × E) :
      ‖iteratedFDeriv ℝ k (fun p : ℝ × E ↦ c m p.1 • a m p.2) p‖ ≤ u k m := by
    by_cases hk : k < m
    · simpa only [u, ite_eq_left hk] using hcε m k hk p
    · simpa only [u, ite_eq_right hk] using hB m k k le_rfl p
  refine ⟨c, hc, hcδ, hcj, contDiff_tsum hterm (fun k _ ↦ hu k) fun k m p _ ↦ hbound k m p,
    fun k p ↦ ?_⟩
  rw [iteratedFDeriv_tsum_apply hterm (fun k _ ↦ hu k) (fun k m p _ ↦ hbound k m p) (by simp) p]
  exact (Summable.of_norm_bounded (hu k) fun m ↦ hbound k m p).hasSum

end TauCeti
