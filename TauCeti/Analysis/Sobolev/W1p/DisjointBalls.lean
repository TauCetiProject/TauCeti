/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Rellich compactness fails on open sets containing infinitely many disjoint balls

Let `Ω` be an open subset of a finite-dimensional real inner product space, with an additive Haar
measure, and suppose that `Ω` contains pairwise disjoint balls `B(cₖ, r)`, `k ∈ ℕ`, all of the same
radius `r > 0`. Translating one fixed bump `φ` supported in `B(0, r)` to the centres gives test
functions `φ(· - cₖ)` with the same `W^{1,p}` norm and pairwise disjoint supports, so they are
pairwise a fixed distance apart in every `L^q(Ω)` (in the `TauCeti` namespace,
`W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub_of_pairwise_disjoint`).
Consequently, for every `1 ≤ p ≤ ∞` and `1 ≤ q ≤ ∞`, no continuous linear map from `W^{1,p}_0(Ω)`
to `L^q(Ω)` that is the identity on test functions is compact
(`TauCeti.W1p0.not_isCompactOperator_of_apply_eq_of_pairwise_disjoint`), and hence neither is
such a map from `W^{1,p}(Ω)`
(`TauCeti.W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq_of_pairwise_disjoint`). In
particular neither the value map `W^{1,p}(Ω) → Lᵖ(Ω)`
(`TauCeti.W1p.not_isCompactOperator_value_of_pairwise_disjoint`) nor the value map
`W^{1,p}_0(Ω) → Lᵖ(Ω)` (`TauCeti.W1p0.not_isCompactOperator_valueL_of_pairwise_disjoint`) is
compact.

Such an `Ω` is unbounded, and these statements show that the boundedness hypotheses of the
Rellich–Kondrachov theorems, `TauCeti.W1p0.isCompactOperator_valueL` for `W^{1,p}_0(Ω)` and
`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith` for `W^{1,p}(Ω)` on Lipschitz
domains, cannot be dropped. Unlike the loss of compactness at the critical Sobolev exponent
(`TauCeti.W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq`), which comes from concentration
at one point, the loss here comes from translation to infinity: the bumps keep their shape, so
the argument works at every exponent, including `p = ∞`.

## Main declarations

* `W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub_of_pairwise_disjoint`:
  in the `TauCeti` namespace, translated bumps in the unit ball of `W^{1,p}(Ω)`, pairwise
  separated in `L^q(Ω)`.
* `TauCeti.W1p0.not_isCompactOperator_of_apply_eq_of_pairwise_disjoint`: no map
  `W^{1,p}_0(Ω) → L^q(Ω)` extending the inclusion of test functions is compact.
* `TauCeti.W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq_of_pairwise_disjoint`: no
  map `W^{1,p}(Ω) → L^q(Ω)` extending the inclusion of test functions is compact.
* `TauCeti.W1p.not_isCompactOperator_value_of_pairwise_disjoint`: the value map
  `W^{1,p}(Ω) → Lᵖ(Ω)` is not compact.
* `TauCeti.W1p0.not_isCompactOperator_valueL_of_pairwise_disjoint`: the value map
  `W^{1,p}_0(Ω) → Lᵖ(Ω)` is not compact.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  Chapter 6 (compact embeddings, and their failure on unbounded domains containing infinitely
  many disjoint congruent balls).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Omega : Opens E} {c : ℕ → E} {r : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A nonzero test function on `ball 0 r`, for `r > 0`. -/
private theorem exists_testFunction_ball_ne_zero (hr : 0 < r) :
    ∃ φ : 𝓓(⟨ball (0 : E) r, isOpen_ball⟩, ℝ), (φ : E → ℝ) ≠ 0 := by
  let b : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, ?_⟩, fun h => ?_⟩
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball (show r / 2 < r by linarith)
  · have h0 : b 0 = 0 := congrFun h 0
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)] at h0
    exact one_ne_zero h0

/-- The `W^{1,p}` norm of a translated test function `φ(· - h)` is at most `‖φ‖_p + ‖Dφ‖_p`, the
bound for `φ` itself: translation preserves both norms for the Haar measure `μ`. -/
private theorem enorm_ofTestFunctionₗ_translateTestFunction_le {V : Opens E} {h : E}
    (hVO : MapsTo (· + h) V Omega) (φ : 𝓓(V, ℝ)) :
    ‖W1p.ofTestFunctionₗ mu Omega p (translateTestFunction hVO φ)‖ₑ ≤
      eLpNorm (φ : E → ℝ) p mu + eLpNorm (fderiv ℝ (φ : E → ℝ)) p mu := by
  refine (W1p.enorm_le_enorm_value_add_enorm_gradient _).trans_eq ?_
  rw [W1p.value_ofTestFunctionₗ, enorm_testFunctionLp_eq_eLpNorm, W1p.gradient_ofTestFunctionₗ,
    enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv,
    funext (fderiv_translateTestFunction hVO φ), funext (translateTestFunction_apply hVO φ),
    eLpNorm_comp_sub_right, eLpNorm_comp_sub_right]

/-- **Translated bumps in `W^{1,p}`.** If an open set `Ω` contains pairwise disjoint balls
`B(cₖ, r)`, `k ∈ ℕ`, of a common radius `r > 0`, then for every `q ≠ 0` there is a sequence of test
functions in the closed unit ball of `W^{1,p}(Ω)` that are pairwise separated by a fixed positive
distance in `L^q(Ω)`. The test functions are the translates of one bump to the centres `cₖ`. -/
theorem W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub_of_pairwise_disjoint
    (hr : 0 < r) (hsub : ∀ k, ball (c k) r ⊆ Omega)
    (hdisj : Pairwise (Disjoint on fun k => ball (c k) r)) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ (u : ℕ → 𝓓(Omega, ℝ)) (δ : ℝ), 0 < δ ∧
      (∀ j, ‖W1p.ofTestFunctionₗ mu Omega p (u j)‖ ≤ 1) ∧
      ∀ i j, i ≠ j →
        δ ≤ ‖testFunctionLp (mu := mu) q (u i) - testFunctionLp (mu := mu) q (u j)‖ := by
  obtain ⟨φ, hφ0⟩ := exists_testFunction_ball_ne_zero (E := E) hr
  have hmaps (k : ℕ) : MapsTo (· + c k) (ball (0 : E) r) Omega := fun z hz => hsub k <| by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff]
  have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by exact_mod_cast le_top)
  have hφfin (s : ℝ≥0∞) : eLpNorm (φ : E → ℝ) s mu ≠ (∞ : ℝ≥0∞) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top
  set C : ℝ≥0∞ := eLpNorm (φ : E → ℝ) p mu + eLpNorm (fderiv ℝ (φ : E → ℝ)) p mu
  have hC : C ≠ (∞ : ℝ≥0∞) := ENNReal.add_ne_top.2 ⟨hφfin p,
    ((hφ1.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv (𝕜 := ℝ))).eLpNorm_ne_top⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (C.toReal + 1)⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ by positivity
  let v (k : ℕ) : 𝓓(Omega, ℝ) := translateTestFunction (hmaps k) φ
  let u (k : ℕ) : 𝓓(Omega, ℝ) := κ • v k
  have hu (k : ℕ) : (u k : E → ℝ) = κ • fun y => φ (y - c k) := by
    ext y
    simp [u, v]
  -- The translated bump `v k` has `W^{1,p}` norm at most `C`.
  have hv (k : ℕ) : ‖W1p.ofTestFunctionₗ mu Omega p (v k)‖ ≤ C.toReal := by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hC (enorm_ofTestFunctionₗ_translateTestFunction_le (hmaps k) φ)
  refine ⟨u, κ * (eLpNorm (φ : E → ℝ) q mu).toReal,
    mul_pos hκ0 (ENNReal.toReal_pos (fun h => hφ0 ?_) (hφfin q)), fun j => ?_, fun i j hij => ?_⟩
  · exact (Continuous.ae_eq_iff_eq mu φ.continuous continuous_zero).1
      ((eLpNorm_eq_zero_iff hq).1 h)
  · -- The `W^{1,p}` norm of `u j` is `κ` times that of `v j`, at most `κ C ≤ 1`.
    rw [map_smul, norm_smul, Real.norm_of_nonneg hκ0.le]
    refine (mul_le_mul_of_nonneg_left (hv j) hκ0.le).trans ?_
    rw [hκ, inv_mul_le_iff₀ (by positivity)]
    linarith
  · -- The supports of `u i` and `u j` lie in the disjoint balls `B(cᵢ, r)` and `B(cⱼ, r)`.
    have hball {k : ℕ} {y : E} (h : u k y ≠ 0) : y ∈ ball (c k) r := by
      rw [hu, Pi.smul_apply, smul_eq_mul] at h
      have hy : y - c k ∈ ball (0 : E) r :=
        φ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul h))
      rwa [mem_ball_zero_iff, ← dist_eq_norm] at hy
    have hle := toReal_eLpNorm_le_norm_testFunctionLp_sub (mu := mu) (q := q) (phi := u i)
      (psi := u j) fun y => by
        by_contra! h
        exact (hdisj hij).ne_of_mem (hball h.1) (hball h.2) rfl
    rwa [hu, eLpNorm_const_smul, eLpNorm_comp_sub_right, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg hκ0.le] at hle

/-- **No compact inclusion of `W^{1,p}_0` on an open set with infinitely many disjoint balls.**
If an open set `Ω` contains pairwise disjoint balls `B(cₖ, r)`, `k ∈ ℕ`, of a common radius `r > 0`,
then for every `1 ≤ p ≤ ∞` and `1 ≤ q ≤ ∞` no continuous linear map from `W^{1,p}_0(Ω)` to
`L^q(Ω)` that is the identity on test functions is a compact operator. -/
theorem W1p0.not_isCompactOperator_of_apply_eq_of_pairwise_disjoint
    (hr : 0 < r) (hsub : ∀ k, ball (c k) r ⊆ Omega)
    (hdisj : Pairwise (Disjoint on fun k => ball (c k) r)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (T : W1p0 mu Omega p →L[ℝ] Lp ℝ q (mu.restrict Omega))
    (hT : ∀ φ : 𝓓(Omega, ℝ),
      T ⟨W1p.ofTestFunctionₗ mu Omega p φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ =
        testFunctionLp q φ) :
    ¬ IsCompactOperator T := by
  intro hK
  obtain ⟨u, δ, hδ, hu, hsep⟩ :=
    W1p.exists_seq_norm_ofTestFunctionₗ_le_and_le_norm_testFunctionLp_sub_of_pairwise_disjoint
      (mu := mu) (p := p) hr hsub hdisj (q := q)
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q)).ne'
  -- The norm of `W^{1,p}_0(Ω)` is that of `W^{1,p}(Ω)`.
  have hu' (j : ℕ) : ‖(⟨W1p.ofTestFunctionₗ mu Omega p (u j),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (u j)⟩ : W1p0 mu Omega p)‖ ≤ 1 :=
    (Submodule.norm_coe _).symm.trans_le (hu j)
  obtain ⟨i, j, hij, hlt⟩ := hK.exists_dist_lt_of_norm_le hu' hδ
  rw [dist_eq_norm, ContinuousLinearMap.coe_coe, hT, hT] at hlt
  exact (hsep i j hij.ne).not_gt hlt

/-- **No compact Sobolev inclusion on an open set with infinitely many disjoint balls.** If an
open set `Ω` contains pairwise disjoint balls `B(cₖ, r)`, `k ∈ ℕ`, of a common radius `r > 0`, then
for every `1 ≤ p ≤ ∞` and `1 ≤ q ≤ ∞` no continuous linear map from `W^{1,p}(Ω)` to `L^q(Ω)` that is
the identity on test functions is a compact operator. This follows from the `W^{1,p}_0` statement
`TauCeti.W1p0.not_isCompactOperator_of_apply_eq_of_pairwise_disjoint`. -/
theorem W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq_of_pairwise_disjoint
    (hr : 0 < r) (hsub : ∀ k, ball (c k) r ⊆ Omega)
    (hdisj : Pairwise (Disjoint on fun k => ball (c k) r)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (T : W1p mu Omega p →L[ℝ] Lp ℝ q (mu.restrict Omega))
    (hT : ∀ φ : 𝓓(Omega, ℝ), T (W1p.ofTestFunctionₗ mu Omega p φ) = testFunctionLp q φ) :
    ¬ IsCompactOperator T := fun hK =>
  W1p0.not_isCompactOperator_of_apply_eq_of_pairwise_disjoint hr hsub hdisj
    (T.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL) hT
    (hK.comp_clm (w1p0Submodule mu Omega p).toSubmodule.subtypeL)

/-- **Rellich compactness fails on an open set with infinitely many disjoint balls.** If an open
set `Ω` contains pairwise disjoint balls `B(cₖ, r)`, `k ∈ ℕ`, of a common radius `r > 0`, then for
every `1 ≤ p ≤ ∞` the value map `W^{1,p}(Ω) → Lᵖ(Ω)` is not a compact operator. -/
theorem W1p.not_isCompactOperator_value_of_pairwise_disjoint (hr : 0 < r)
    (hsub : ∀ k, ball (c k) r ⊆ Omega) (hdisj : Pairwise (Disjoint on fun k => ball (c k) r)) :
    ¬ IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p)) :=
  W1p.not_isCompactOperator_of_apply_ofTestFunctionₗ_eq_of_pairwise_disjoint hr hsub hdisj _
    W1p.value_ofTestFunctionₗ

/-- **Rellich compactness fails for `W^{1,p}_0` on an open set with infinitely many disjoint
balls.** If an open set `Ω` contains pairwise disjoint balls `B(cₖ, r)`, `k ∈ ℕ`, of a common
radius `r > 0`, then for every `1 ≤ p ≤ ∞` the value map `W^{1,p}_0(Ω) → Lᵖ(Ω)` is not a compact
operator. For bounded `Ω` and finite `p` it is compact (`TauCeti.W1p0.isCompactOperator_valueL`). -/
theorem W1p0.not_isCompactOperator_valueL_of_pairwise_disjoint (hr : 0 < r)
    (hsub : ∀ k, ball (c k) r ⊆ Omega) (hdisj : Pairwise (Disjoint on fun k => ball (c k) r)) :
    ¬ IsCompactOperator (W1p0.valueL (mu := mu) (Omega := Omega) (p := p)) :=
  W1p0.not_isCompactOperator_of_apply_eq_of_pairwise_disjoint hr hsub hdisj _ fun φ => by
    rw [W1p0.valueL_apply, W1p.value_ofTestFunctionₗ]

end TauCeti
