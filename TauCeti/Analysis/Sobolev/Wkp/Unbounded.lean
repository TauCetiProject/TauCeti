/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Zero
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Polynomial
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# No `W^{l,∞}` bound in the critical Sobolev embedding

Let `E` be a real inner product space of dimension `n ≥ 1`, `Ω ⊆ E` a nonempty open set,
`1 < p < ∞`, and `k > l ≥ 0` integers with `(k - l) p = n`. In this critical case of the Sobolev
embedding the `l`-th derivatives of `W^{k,p}` functions lie locally in `L^q` for every finite `q`
(Adams–Fournier, Theorem 4.12), but not in `L^∞`: the `l`-th derivative of a test function is not
bounded by its `W^{k,p}(Ω)` norm
(`TauCeti.Wkp.not_exists_forall_norm_iteratedFDeriv_le_mul_norm_ofTestFunctionₗ`). So no
continuous linear map `W^{k,p}(Ω) → W^{l,∞}(Ω)` extends the identity of test functions
(`TauCeti.Wkp.not_exists_continuousLinearMap_apply_ofTestFunctionₗ_eq_ofTestFunctionₗ`). For
`p = 1` the situation is different: `W^{n+l,1}(E)` does embed into `W^{l,∞}(E)`
(`TauCeti.Wkp.toWkpTopOne`).

## The construction

The example is a dyadic sum of rescaled copies of one profile, the discrete form of
`log log (1 / ‖x‖)`. Take a nonzero vector `v`, a smooth bump `φ` equal to `1` on
`closedBall 0 (r / 4)` and vanishing off `ball 0 (r / 3)`, and the profile

`g(z) = ⟪v, z⟫ ^ l φ(z)`.

Near `0` it is the homogeneous polynomial `⟪v, z⟫ ^ l`, so `Dˡ g(0) ≠ 0` while every derivative of
`g` of order above `l` vanishes on `ball 0 (r / 4)` (`TauCeti.iteratedFDeriv_prod_eq_zero`); in
particular `Dᵏ g` is carried by the annulus `r / 4 ≤ ‖z‖ ≤ r / 3`. With `t_j = 2 ^ j` and
`a_j = 1 / (j + 1)` put

`f_N(z) = ∑_{j < N} a_j t_j ^ (-l) g(t_j z)`.

* At the origin the factors `t_j ^ (-l)` and `t_j ^ l` cancel, so
  `Dˡ f_N(0) = (∑_{j < N} a_j) Dˡ g(0)`, which tends to infinity with the harmonic series.
* The `Lᵖ` norm of `Dⁱ` of the `j`-th term is `a_j t_j ^ (i - l - n / p) ‖Dⁱ g‖_p
  = a_j t_j ^ (i - k) ‖Dⁱ g‖_p` (`MeasureTheory.Measure.lpNorm_iteratedFDeriv_comp_smul`). For
  `i < k` these form a geometric series.
* For `i = k` the factor is `a_j`, and the triangle inequality only gives the divergent
  `∑ a_j`. But the `k`-th derivatives of the terms are carried by the disjoint annuli
  `r / 4 ≤ t_j ‖z‖ ≤ r / 3`, so the `p`-th powers of their `Lᵖ` norms add
  (`MeasureTheory.eLpNorm_finsetSum_rpow_of_pairwise_aedisjoint`), and
  `‖Dᵏ f_N‖_p ^ p ≤ ∑_j a_j ^ p ‖Dᵏ g‖_p ^ p` stays bounded since `p > 1`.

Translated into a ball inside `Ω`, the `f_N` are test functions bounded in `W^{k,p}(Ω)` whose
`l`-th derivatives at the centre tend to infinity
(`TauCeti.Wkp.exists_seq_norm_ofTestFunctionₗ_le_and_tendsto_norm_iteratedFDeriv`).

## Main results

* `TauCeti.Wkp.exists_seq_norm_ofTestFunctionₗ_le_and_tendsto_norm_iteratedFDeriv`: test functions
  bounded in `W^{k,p}(Ω)` whose `l`-th derivatives at a point of `Ω` tend to infinity.
* `TauCeti.Wkp.not_exists_forall_norm_iteratedFDeriv_le_mul_norm_ofTestFunctionₗ`: no bound
  `‖Dˡ φ(x)‖ ≤ C ‖φ‖_{W^{k,p}(Ω)}` for test functions.
* `TauCeti.Wkp.norm_iteratedFDeriv_le_norm_ofTestFunctionₗ_top`: the `l`-th derivative of a test
  function is bounded pointwise by its `W^{l,∞}(Ω)` norm.
* `TauCeti.Wkp.not_exists_continuousLinearMap_apply_ofTestFunctionₗ_eq_ofTestFunctionₗ`: no
  continuous linear map `W^{k,p}(Ω) → W^{l,∞}(Ω)` is the identity on test functions.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  Theorem 4.12 (the critical case `mp = n` of the Sobolev embedding, into `L^q` for every finite
  `q`, and the failure of the embedding into `L^∞` for `p > 1`).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.3 (the example
  `log log (1 / |x|)` of an unbounded function in `W^{1,n}`).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace Metric Module Filter
open scoped ContDiff Distributions ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The profile -/

/-- The `l`-th derivative of `z ↦ (L z) ^ l` takes the value `l! (L v) ^ l` on `(v, …, v)`. -/
private theorem iteratedFDeriv_pow_apply (L : E →L[ℝ] ℝ) (l : ℕ) (z v : E) :
    iteratedFDeriv ℝ l (fun z => L z ^ l) z (fun _ => v) = l.factorial * L v ^ l := by
  have h := L.iteratedFDeriv_comp_right (f := fun t : ℝ => t ^ l) (n := ∞) (by fun_prop) z
    (i := l) (by exact_mod_cast le_top)
  simp only [Function.comp_def] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_pow]
  simp [Nat.descFactorial_self, mul_comm]

/-- A smooth profile vanishing off `closedBall 0 (r / 3)` whose `l`-th derivative at `0` does not
vanish, and whose derivatives of every order above `l` are carried by the annulus
`r / 4 ≤ ‖z‖ ≤ r / 3`. -/
private theorem exists_profile [Nontrivial E] {r : ℝ} (hr : 0 < r) (l : ℕ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, r / 3 < ‖z‖ → g z = 0) ∧
      iteratedFDeriv ℝ l g 0 ≠ 0 ∧
      ∀ i, l < i → ∀ z, iteratedFDeriv ℝ i g z ≠ 0 → r / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ r / 3 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let L : E →L[ℝ] ℝ := innerSL ℝ v
  let b : ContDiffBump (0 : E) := ⟨r / 4, r / 3, by positivity, by linarith⟩
  have hb0 (z : E) (hz : r / 3 ≤ ‖z‖) : b z = 0 :=
    b.zero_of_le_dist (by rwa [dist_zero_right])
  -- Near every point of `ball 0 (r / 4)` the profile is `L ^ l`.
  have hloc {z : E} (hz : ‖z‖ < r / 4) (i : ℕ) :
      iteratedFDeriv ℝ i (fun z => L z ^ l * b z) z = iteratedFDeriv ℝ i (fun z => L z ^ l) z := by
    refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ i).eq_of_nhds
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with y hy
    rw [b.one_of_mem_closedBall (ball_subset_closedBall (by simpa using hy)), mul_one]
  have hsub : tsupport (fun z => L z ^ l * b z) ⊆ closedBall 0 (r / 3) :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 <| by
      by_contra! h
      exact hy (by simp [hb0 y h.le])) isClosed_closedBall
  refine ⟨fun z => L z ^ l * b z, (L.contDiff.pow l).mul b.contDiff,
    fun z hz => by simp [hb0 z hz.le], fun h => ?_, fun i hi z hz => ⟨?_, ?_⟩⟩
  · -- `Dˡ (L ^ l)(0)` takes the value `l! ‖v‖ ^ (2 l) ≠ 0` on `(v, …, v)`.
    have h1 := iteratedFDeriv_pow_apply L l 0 v
    rw [← hloc (by simpa using hr) l, h] at h1
    simp [L, hv, Nat.factorial_ne_zero] at h1
  · by_contra! hlt
    -- `L ^ l` is the product of `l` copies of `L`, a polynomial of degree `l`.
    exact hz (by
      simpa [hloc hlt i] using congrFun (iteratedFDeriv_prod_eq_zero (fun _ : Fin l => L) hi) z)
  · exact mem_closedBall_zero_iff.1 (hsub (support_iteratedFDeriv_subset i hz))

/-! ### The dyadic sums -/

/-- The `j`-th term `z ↦ (j + 1)⁻¹ 2 ^ (-j l) g(2 ^ j z)` of the dyadic sums. -/
private def dyadicTerm (g : E → ℝ) (l j : ℕ) : E → ℝ :=
  fun z => 1 / ((j : ℝ) + 1) * (((2 : ℝ) ^ j) ^ l)⁻¹ * g ((2 : ℝ) ^ j • z)

/-- The `i`-th derivative of `z ↦ c g(t z)` is `c tⁱ Dⁱ g(t z)`. -/
private theorem iteratedFDeriv_const_mul_comp_smul {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (c t : ℝ)
    (i : ℕ) (z : E) :
    iteratedFDeriv ℝ i (fun z => c * g (t • z)) z =
      (c * t ^ i) • iteratedFDeriv ℝ i g (t • z) := by
  have hgz : ContDiffAt ℝ i (fun z => g (t • z)) z :=
    ((hg.comp (contDiff_const_smul t)).of_le (by exact_mod_cast le_top)).contDiffAt
  have hfun : (fun z => c * g (t • z)) = fun z => c • g (t • z) := by simp_rw [smul_eq_mul]
  rw [hfun, iteratedFDeriv_const_smul_apply' hgz, iteratedFDeriv_comp_const_smul_apply, smul_smul]

private theorem contDiff_dyadicTerm {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (l j : ℕ) :
    ContDiff ℝ ∞ (dyadicTerm g l j) :=
  contDiff_const.mul (hg.comp (contDiff_const_smul _))

/-- The terms vanish off `closedBall 0 (r / 3)` when `g` does. -/
private theorem dyadicTerm_eq_zero {g : E → ℝ} {r : ℝ} (hg0 : ∀ z, r / 3 < ‖z‖ → g z = 0)
    (l j : ℕ) {z : E} (hz : r / 3 < ‖z‖) : dyadicTerm g l j z = 0 := by
  have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have h : r / 3 < ‖(2 : ℝ) ^ j • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg z]
  simp [dyadicTerm, hg0 _ h]

private theorem iteratedFDeriv_dyadicTerm {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (l i j : ℕ) (z : E) :
    iteratedFDeriv ℝ i (dyadicTerm g l j) z =
      (1 / ((j : ℝ) + 1) * (((2 : ℝ) ^ j) ^ l)⁻¹ * ((2 : ℝ) ^ j) ^ i) •
        iteratedFDeriv ℝ i g ((2 : ℝ) ^ j • z) :=
  iteratedFDeriv_const_mul_comp_smul hg _ _ i z

/-- At the origin the factors `2 ^ (-j l)` and `2 ^ (j l)` cancel: the `l`-th derivative of the
`j`-th term is `(j + 1)⁻¹ Dˡ g(0)`. -/
private theorem iteratedFDeriv_dyadicTerm_zero {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (l j : ℕ) :
    iteratedFDeriv ℝ l (dyadicTerm g l j) 0 = (1 / ((j : ℝ) + 1)) • iteratedFDeriv ℝ l g 0 := by
  rw [iteratedFDeriv_dyadicTerm hg, smul_zero,
    inv_mul_cancel_right₀ (pow_ne_zero l (by positivity))]

/-- Where the `k`-th derivative of the `j`-th term does not vanish, `r / 4 ≤ 2 ^ j ‖z‖ ≤ r / 3`,
if `Dᵏ g` is carried by the annulus `r / 4 ≤ ‖z‖ ≤ r / 3`. -/
private theorem mem_annulus_of_iteratedFDeriv_dyadicTerm_ne_zero {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) {r : ℝ} {k : ℕ}
    (hgk : ∀ z, iteratedFDeriv ℝ k g z ≠ 0 → r / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ r / 3) {l j : ℕ} {z : E}
    (hz : iteratedFDeriv ℝ k (dyadicTerm g l j) z ≠ 0) :
    r / 4 ≤ 2 ^ j * ‖z‖ ∧ 2 ^ j * ‖z‖ ≤ r / 3 := by
  rw [iteratedFDeriv_dyadicTerm hg, smul_ne_zero_iff] at hz
  have h := hgk _ hz.2
  rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at h

/-- The `k`-th derivatives of two different terms have disjoint supports: the annuli
`r / 4 ≤ 2 ^ j ‖z‖ ≤ r / 3` are disjoint for different `j`. -/
private theorem disjoint_support_iteratedFDeriv_dyadicTerm {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hgk : ∀ z, iteratedFDeriv ℝ k g z ≠ 0 → r / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ r / 3) (l : ℕ) {i j : ℕ}
    (hij : i ≠ j) :
    Disjoint (Function.support (iteratedFDeriv ℝ k (dyadicTerm g l i)))
      (Function.support (iteratedFDeriv ℝ k (dyadicTerm g l j))) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
  refine Set.disjoint_left.2 fun z hzi hzj => ?_
  have h2 : 2 * (2 : ℝ) ^ i ≤ 2 ^ j :=
    calc 2 * (2 : ℝ) ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 ^ j := pow_le_pow_right₀ one_le_two h
  obtain ⟨h1, -⟩ := mem_annulus_of_iteratedFDeriv_dyadicTerm_ne_zero hg hgk hzi
  obtain ⟨-, h3⟩ := mem_annulus_of_iteratedFDeriv_dyadicTerm_ne_zero hg hgk hzj
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (norm_nonneg z)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {mu : Measure E}
  [mu.IsAddHaarMeasure]

/-- The `Lᵖ` norm of the `i`-th derivative of `z ↦ c g(t z)` is
`|c| |t| ^ (i - n / p) ‖Dⁱ g‖_p`, for `t ≠ 0`. -/
private theorem lpNorm_iteratedFDeriv_const_mul_comp_smul {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (c : ℝ) {t : ℝ} (ht : t ≠ 0) (i : ℕ) (p : ℝ≥0∞) :
    lpNorm (iteratedFDeriv ℝ i fun z => c * g (t • z)) p mu =
      |c| * (|t| ^ ((i : ℝ) - finrank ℝ E / p.toReal) * lpNorm (iteratedFDeriv ℝ i g) p mu) := by
  have hfun : (iteratedFDeriv ℝ i fun z => c * g (t • z)) =
      c • iteratedFDeriv ℝ i fun z => g (t • z) := by
    ext1 z
    rw [Pi.smul_apply, iteratedFDeriv_const_mul_comp_smul hg c t i z,
      iteratedFDeriv_comp_const_smul_apply, smul_smul]
  rw [hfun, lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs,
    Measure.lpNorm_iteratedFDeriv_comp_smul mu (hg.of_le (by exact_mod_cast le_top)) ht p]

private theorem memLp_iteratedFDeriv_dyadicTerm {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ}
    (hg0 : ∀ z, r / 3 < ‖z‖ → g z = 0) (l i j : ℕ) (p : ℝ≥0∞) :
    MemLp (iteratedFDeriv ℝ i (dyadicTerm g l j)) p mu :=
  ((contDiff_dyadicTerm hg l j).continuous_iteratedFDeriv
    (by exact_mod_cast le_top)).memLp_of_hasCompactSupport <|
      (HasCompactSupport.intro (isCompact_closedBall 0 (r / 3)) fun z hz =>
        dyadicTerm_eq_zero hg0 l j (by simpa using hz)).iteratedFDeriv i

/-- If `(k - l) p = n`, the `Lᵖ` norm of the `i`-th derivative of the `j`-th term is
`(j + 1)⁻¹ (2 ^ j) ^ (i - k) ‖Dⁱ g‖_p`. -/
private theorem lpNorm_iteratedFDeriv_dyadicTerm {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ≥0∞}
    (hp : 0 < p.toReal) {k l : ℕ} (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) (i j : ℕ) :
    lpNorm (iteratedFDeriv ℝ i (dyadicTerm g l j)) p mu =
      1 / ((j : ℝ) + 1) * ((2 : ℝ) ^ j) ^ ((i : ℝ) - k) * lpNorm (iteratedFDeriv ℝ i g) p mu := by
  have ht : (0 : ℝ) < 2 ^ j := by positivity
  have hn : (finrank ℝ E : ℝ) / p.toReal = k - l := by
    rw [← hkl]
    field_simp
  unfold dyadicTerm
  rw [lpNorm_iteratedFDeriv_const_mul_comp_smul hg _ ht.ne' i p, hn,
    abs_of_pos (by positivity), abs_of_pos ht]
  have hsplit : ((2 : ℝ) ^ j) ^ ((i : ℝ) - (k - l)) =
      ((2 : ℝ) ^ j) ^ ((i : ℝ) - k) * ((2 : ℝ) ^ j) ^ l := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ j) l, ← Real.rpow_add ht]
    ring_nf
  have htl : ((2 : ℝ) ^ j) ^ l ≠ 0 := pow_ne_zero l ht.ne'
  rw [hsplit]
  field_simp

/-- Below order `k` the `Lᵖ` norms of the derivatives of the terms form a geometric series, so
`‖Dⁱ f_N‖_p ≤ 2 ‖Dⁱ g‖_p` for `i < k`. -/
private theorem lpNorm_iteratedFDeriv_sum_dyadicTerm_le_of_lt {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {r : ℝ} (hg0 : ∀ z, r / 3 < ‖z‖ → g z = 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : 0 < p.toReal)
    {k l : ℕ} (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) {i : ℕ} (hi : i < k) (N : ℕ) :
    lpNorm (iteratedFDeriv ℝ i fun z => ∑ j ∈ Finset.range N, dyadicTerm g l j z) p mu ≤
      2 * lpNorm (iteratedFDeriv ℝ i g) p mu := by
  rw [iteratedFDeriv_sum fun j _ => (contDiff_dyadicTerm hg l j).of_le (by exact_mod_cast le_top)]
  refine (lpNorm_sum_le (fun j _ => memLp_iteratedFDeriv_dyadicTerm hg hg0 l i j p) hp1).trans ?_
  calc ∑ j ∈ Finset.range N, lpNorm (iteratedFDeriv ℝ i (dyadicTerm g l j)) p mu
      ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j * lpNorm (iteratedFDeriv ℝ i g) p mu := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [lpNorm_iteratedFDeriv_dyadicTerm hg hp hkl]
        refine mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg
        -- `(j + 1)⁻¹ ≤ 1` and `(2 ^ j) ^ (i - k) ≤ (2 ^ j)⁻¹`, since `i - k ≤ -1`.
        have hexp : ((2 : ℝ) ^ j) ^ ((i : ℝ) - k) ≤ ((2 : ℝ) ^ j) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) <| by
            have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
            linarith
        have ha : 1 / ((j : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [j.cast_nonneg (α := ℝ)]
        calc 1 / ((j : ℝ) + 1) * ((2 : ℝ) ^ j) ^ ((i : ℝ) - k) ≤ 1 * ((2 : ℝ) ^ j) ^ (-1 : ℝ) :=
              mul_le_mul ha hexp (by positivity) zero_le_one
          _ = (1 / 2 : ℝ) ^ j := by rw [one_mul, Real.rpow_neg_one, one_div, inv_pow]
    _ ≤ 2 * lpNorm (iteratedFDeriv ℝ i g) p mu := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_geometric_two_le N) lpNorm_nonneg

/-- At order `k` the derivatives of the terms are carried by disjoint annuli, so the `p`-th powers
of their `Lᵖ` norms add, and `‖Dᵏ f_N‖_p ≤ (∑_j (j + 1) ^ (-p)) ^ (1 / p) ‖Dᵏ g‖_p`. -/
private theorem lpNorm_iteratedFDeriv_sum_dyadicTerm_le {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {r : ℝ} (hr : 0 < r) (hg0 : ∀ z, r / 3 < ‖z‖ → g z = 0) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp : p ≠ ⊤) {k l : ℕ} (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E)
    (hgk : ∀ z, iteratedFDeriv ℝ k g z ≠ 0 → r / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ r / 3) (N : ℕ) :
    lpNorm (iteratedFDeriv ℝ k fun z => ∑ j ∈ Finset.range N, dyadicTerm g l j z) p mu ≤
      (∑' j : ℕ, (1 / ((j : ℝ) + 1)) ^ p.toReal) ^ p.toReal⁻¹ *
        lpNorm (iteratedFDeriv ℝ k g) p mu := by
  set q := p.toReal with hq
  have hq1 : 1 < q := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  set S := ∑' j : ℕ, (1 / ((j : ℝ) + 1)) ^ q
  set L := lpNorm (iteratedFDeriv ℝ k g) p mu
  have hsum : Summable fun j : ℕ => (1 / ((j : ℝ) + 1)) ^ q := by
    refine ((Real.summable_one_div_nat_add_rpow 1 q).2 hq1).congr fun j => ?_
    rw [abs_of_pos (by positivity), Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  have hmem (j : ℕ) := memLp_iteratedFDeriv_dyadicTerm (mu := mu) hg hg0 l k j p
  -- The `p`-th powers of the `Lᵖ` norms add over the terms.
  have hreal : lpNorm (∑ j ∈ Finset.range N, iteratedFDeriv ℝ k (dyadicTerm g l j)) p mu ^ q =
      ∑ j ∈ Finset.range N, lpNorm (iteratedFDeriv ℝ k (dyadicTerm g l j)) p mu ^ q := by
    have h := congrArg ENNReal.toReal (eLpNorm_finsetSum_rpow_of_pairwise_aedisjoint
      (s := Finset.range N)
      (fun i _ j _ hij => (disjoint_support_iteratedFDeriv_dyadicTerm hg hr hgk l hij).aedisjoint)
      (zero_lt_one.trans hp1).ne' hp fun j _ => (hmem j).aestronglyMeasurable)
    rw [ENNReal.toReal_sum fun j _ =>
      ENNReal.rpow_ne_top_of_nonneg hq0.le (hmem j).eLpNorm_ne_top, ← hq] at h
    simpa only [← ENNReal.toReal_rpow, toReal_eLpNorm] using h
  have hbound : lpNorm (∑ j ∈ Finset.range N, iteratedFDeriv ℝ k (dyadicTerm g l j)) p mu ^ q ≤
      S * L ^ q := by
    rw [hreal]
    calc ∑ j ∈ Finset.range N, lpNorm (iteratedFDeriv ℝ k (dyadicTerm g l j)) p mu ^ q
        = (∑ j ∈ Finset.range N, (1 / ((j : ℝ) + 1)) ^ q) * L ^ q := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lpNorm_iteratedFDeriv_dyadicTerm hg hq0 hkl, sub_self, Real.rpow_zero, mul_one,
            Real.mul_rpow (by positivity) lpNorm_nonneg]
      _ ≤ S * L ^ q :=
          mul_le_mul_of_nonneg_right
            (hsum.sum_le_tsum (Finset.range N) fun j _ => by positivity)
            (Real.rpow_nonneg lpNorm_nonneg q)
  rw [iteratedFDeriv_sum fun j _ => (contDiff_dyadicTerm hg l j).of_le (by exact_mod_cast le_top)]
  calc lpNorm (∑ j ∈ Finset.range N, iteratedFDeriv ℝ k (dyadicTerm g l j)) p mu
      = (lpNorm (∑ j ∈ Finset.range N, iteratedFDeriv ℝ k (dyadicTerm g l j)) p mu ^ q) ^ q⁻¹ :=
        (Real.rpow_rpow_inv lpNorm_nonneg hq0.ne').symm
    _ ≤ (S * L ^ q) ^ q⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg lpNorm_nonneg q) hbound (inv_nonneg.2 hq0.le)
    _ = S ^ q⁻¹ * L := by
        rw [Real.mul_rpow (tsum_nonneg fun j => by positivity) (Real.rpow_nonneg lpNorm_nonneg q),
          Real.rpow_rpow_inv lpNorm_nonneg hq0.ne']

omit [MeasurableSpace E] [BorelSpace E] in
/-- Since `n ≥ 1`, the relation `(k - l) p = n` forces `p ≠ ∞`, as `∞.toReal = 0`. -/
private theorem ne_top_of_sub_mul_toReal_eq [Nontrivial E] {p : ℝ≥0∞} {k l : ℕ}
    (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) : p ≠ ⊤ := by
  rintro rfl
  rw [ENNReal.toReal_top, mul_zero] at hkl
  exact (Nat.cast_pos.2 Module.finrank_pos).ne hkl

/-- **The dyadic sums.** Let `1 < p` and `(k - l) p = n`, so that `p < ∞`. For every `r > 0`
there are smooth functions `f_N` vanishing off `closedBall 0 (r / 3)` whose derivatives of order
at most `k` are bounded in `Lᵖ` uniformly in `N`, and whose `l`-th derivatives at `0` tend to
infinity. -/
private theorem exists_seq_aux [Nontrivial E] {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp1 : 1 < p)
    {k l : ℕ} (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) :
    ∃ (f : ℕ → E → ℝ) (C : ℝ), (∀ N, ContDiff ℝ ∞ (f N)) ∧ (∀ N z, r / 3 < ‖z‖ → f N z = 0) ∧
      (∀ N, ∑ i ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ i (f N)) p mu ≤ C) ∧
      Tendsto (fun N => ‖iteratedFDeriv ℝ l (f N) 0‖) atTop atTop := by
  obtain ⟨g, hg, hg0, hgl, hgk⟩ := exists_profile (E := E) hr l
  have hp := ne_top_of_sub_mul_toReal_eq hkl
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp
  -- Since `n ≥ 1`, the relation `(k - l) p = n` forces `l < k`.
  have hlk : l < k := by
    have h1 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
    have h2 : (l : ℝ) < k := by
      by_contra! h
      nlinarith
    exact_mod_cast h2
  set B := (∑' j : ℕ, (1 / ((j : ℝ) + 1)) ^ p.toReal) ^ p.toReal⁻¹
  have hB : 0 ≤ B := Real.rpow_nonneg (tsum_nonneg fun j => by positivity) _
  refine ⟨fun N z => ∑ j ∈ Finset.range N, dyadicTerm g l j z,
    ∑ i ∈ Finset.range (k + 1), (2 + B) * lpNorm (iteratedFDeriv ℝ i g) p mu,
    fun N => ContDiff.sum fun j _ => contDiff_dyadicTerm hg l j,
    fun N z hz => Finset.sum_eq_zero fun j _ => dyadicTerm_eq_zero hg0 l j hz,
    fun N => Finset.sum_le_sum fun i hi => ?_, ?_⟩
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) with hik | hik
    · exact (lpNorm_iteratedFDeriv_sum_dyadicTerm_le_of_lt hg hg0 hp1.le hq0 hkl hik N).trans
        (mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg)
    · rw [hik]
      exact (lpNorm_iteratedFDeriv_sum_dyadicTerm_le hg hr hg0 hp1 hp hkl (hgk k hlk) N).trans
        (mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg)
  · -- At the origin `Dˡ f_N(0) = (∑_{j < N} (j + 1)⁻¹) Dˡ g(0)`, and the harmonic series diverges.
    have hval (N : ℕ) : iteratedFDeriv ℝ l (fun z => ∑ j ∈ Finset.range N, dyadicTerm g l j z) 0 =
        (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) • iteratedFDeriv ℝ l g 0 := by
      rw [iteratedFDeriv_sum fun j _ => (contDiff_dyadicTerm hg l j).of_le
        (by exact_mod_cast le_top), Finset.sum_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => iteratedFDeriv_dyadicTerm_zero hg l j
    have hnorm (N : ℕ) : ‖∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)‖ =
        ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) :=
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)
    simp only [hval, norm_smul, hnorm]
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const (norm_pos_iff.2 hgl)

/-! ### Test functions -/

namespace Wkp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Test functions bounded in `W^{k,p}(Ω)` with unbounded `l`-th derivatives.** Let `Ω` be a
nonempty open subset of a space of dimension `n ≥ 1`, `1 < p`, and `(k - l) p = n` (so `p < ∞`).
Then there are test functions on `Ω`, bounded in `W^{k,p}(Ω)`, whose `l`-th derivatives at a
point of `Ω` tend to infinity. -/
theorem exists_seq_norm_ofTestFunctionₗ_le_and_tendsto_norm_iteratedFDeriv [Nontrivial E]
    {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty) (hp1 : 1 < p) {k l : ℕ}
    (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) :
    ∃ (u : ℕ → 𝓓(Omega, ℝ)) (x₀ : E) (C : ℝ), x₀ ∈ Omega ∧
      (∀ N, ‖ofTestFunctionₗ (mu := mu) (p := p) k (u N)‖ ≤ C) ∧
      Tendsto (fun N => ‖iteratedFDeriv ℝ l (u N) x₀‖) atTop atTop := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  obtain ⟨f, C, hf, hf0, hfC, hfl⟩ := exists_seq_aux (mu := mu) hr hp1 hkl
  -- Translated to `x₀`, the `f_N` vanish off `closedBall x₀ (r / 3) ⊆ ball x₀ r ⊆ Ω`.
  have hK (N : ℕ) (y : E) (hy : y ∉ closedBall x₀ (r / 3)) : f N (y - x₀) = 0 :=
    hf0 N _ (by rwa [mem_closedBall, dist_eq_norm, not_le] at hy)
  have hsupp (N : ℕ) : tsupport (fun y => f N (y - x₀)) ⊆ Omega :=
    (closure_minimal (Function.support_subset_iff'.2 (hK N)) isClosed_closedBall).trans
      ((closedBall_subset_ball (by linarith)).trans hball)
  let u : ℕ → 𝓓(Omega, ℝ) := fun N => ⟨fun y => f N (y - x₀),
    (hf N).comp (contDiff_id.sub contDiff_const),
    HasCompactSupport.intro (isCompact_closedBall x₀ (r / 3)) (hK N), hsupp N⟩
  refine ⟨u, x₀, C, hx₀, fun N => (norm_ofTestFunctionₗ_le_sum_lpNorm_iteratedFDeriv k (u N)).trans
    ((Finset.sum_congr rfl fun i _ => ?_).trans_le (hfC N)), ?_⟩
  · simp only [u, TestFunction.coe_mk, iteratedFDeriv_comp_sub', lpNorm_comp_sub_right]
  · simpa [u, iteratedFDeriv_comp_sub] using hfl

/-- **No `L^∞` bound for the `l`-th derivative in the critical case.** For a nonempty open set
`Ω` in a space of dimension `n ≥ 1`, `1 < p` and `(k - l) p = n`, there is no constant `C`
with `‖Dˡ φ(x)‖ ≤ C ‖φ‖_{W^{k,p}(Ω)}` for every test function `φ` on `Ω` and every point `x`. -/
theorem not_exists_forall_norm_iteratedFDeriv_le_mul_norm_ofTestFunctionₗ [Nontrivial E]
    {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty) (hp1 : 1 < p) {k l : ℕ}
    (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) :
    ¬ ∃ C : ℝ, ∀ (φ : 𝓓(Omega, ℝ)) (x : E),
      ‖iteratedFDeriv ℝ l φ x‖ ≤ C * ‖ofTestFunctionₗ (mu := mu) (p := p) k φ‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨u, x₀, B, -, hB, htend⟩ :=
    exists_seq_norm_ofTestFunctionₗ_le_and_tendsto_norm_iteratedFDeriv (mu := mu) (l := l) hΩ hp1
      hkl
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (max C 0 * B)).exists
  have h := (hC (u N) x₀).trans <|
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hB N) (le_max_right C 0))
  linarith

/-- The `l`-th derivative of a test function on `Ω` is bounded at every point by its
`W^{l,∞}(Ω)` norm. -/
theorem norm_iteratedFDeriv_le_norm_ofTestFunctionₗ_top {Omega : Opens E} (l : ℕ)
    (φ : 𝓓(Omega, ℝ)) (x : E) :
    ‖iteratedFDeriv ℝ l φ x‖ ≤ ‖ofTestFunctionₗ (mu := mu) (p := ⊤) l φ‖ := by
  have hcont : Continuous (iteratedFDeriv ℝ l (φ : E → ℝ)) :=
    φ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  by_cases hx : x ∈ Omega
  · have hmem : MemLp (iteratedFDeriv ℝ l (φ : E → ℝ)) ⊤ (mu.restrict Omega) :=
      (hcont.memLp_top_of_hasCompactSupport (φ.hasCompactSupport.iteratedFDeriv l) mu).restrict _
    refine le_trans ?_ (lpNorm_iteratedFDeriv_le_of_contDiffOn l _
      (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffOn (value_ofTestFunctionₗ_ae l φ) l
      le_rfl)
    rw [← toReal_eLpNorm, ← ENNReal.ofReal_le_iff_le_toReal hmem.eLpNorm_ne_top, ofReal_norm]
    exact hcont.continuousWithinAt.eNorm_le_eLpNorm_top_restrict (Omega.isOpen.mem_nhds hx)
  · rw [image_eq_zero_of_notMem_tsupport fun h =>
      hx (φ.tsupport_subset (tsupport_iteratedFDeriv_subset l h)), norm_zero]
    exact norm_nonneg _

/-- **The critical embedding misses `W^{l,∞}`.** For a nonempty open set `Ω` in a space of
dimension `n ≥ 1`, `1 < p` and `(k - l) p = n`, no continuous linear map
`W^{k,p}(Ω) → W^{l,∞}(Ω)` is the identity on test functions. -/
theorem not_exists_continuousLinearMap_apply_ofTestFunctionₗ_eq_ofTestFunctionₗ [Nontrivial E]
    {Omega : Opens E} (hΩ : (Omega : Set E).Nonempty) (hp1 : 1 < p) {k l : ℕ}
    (hkl : ((k : ℝ) - l) * p.toReal = finrank ℝ E) :
    ¬ ∃ T : Wkp mu Omega p k →L[ℝ] Wkp mu Omega ⊤ l, ∀ φ : 𝓓(Omega, ℝ),
      T (ofTestFunctionₗ k φ) = ofTestFunctionₗ l φ := by
  rintro ⟨T, hT⟩
  refine not_exists_forall_norm_iteratedFDeriv_le_mul_norm_ofTestFunctionₗ (mu := mu) hΩ hp1 hkl
    ⟨‖T‖, fun φ x => ?_⟩
  calc ‖iteratedFDeriv ℝ l φ x‖ ≤ ‖ofTestFunctionₗ (mu := mu) (p := ⊤) l φ‖ :=
        norm_iteratedFDeriv_le_norm_ofTestFunctionₗ_top l φ x
    _ = ‖T (ofTestFunctionₗ k φ)‖ := by rw [hT]
    _ ≤ ‖T‖ * ‖ofTestFunctionₗ k φ‖ := T.le_opNorm _

end Wkp

end TauCeti
