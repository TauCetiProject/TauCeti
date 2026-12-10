/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.NeuralNetwork.Shallow.Basic
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Order.Polynomial
import TauCeti.Analysis.Calculus.IteratedDeriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.Ridge
import TauCeti.Analysis.NeuralNetwork.Shallow.Convolution
import TauCeti.Analysis.NeuralNetwork.Shallow.Polynomial
import TauCeti.Topology.ContinuousMap.CompactConvergence.Polynomial

/-!
# Universal approximation for one-hidden-layer neural networks

This file proves the universal approximation theorem of Leshno, Lin, Pinkus and Schocken for
one-hidden-layer neural networks on any real inner product space `E`, together with Hornik's and
Cybenko's theorems for bounded and sigmoidal activations.

The proof has two parts:
1. **Reduction to one variable**: since the linear span of continuous ridge functions
   `x ↦ h ⟪a, x⟫` is dense on compact sets (`TauCeti.denseOnCompacts_span_ridge`), density of
   univariate networks with activation `σ` implies density of `E`-networks with activation `σ`
   (`TauCeti.denseOnCompacts_shallowNetFunctions_of_real`), with no regularity on `σ`.
2. **Univariate density**: for a continuous activation `σ : ℝ → ℝ`, the closure on compact sets
   of `shallowNetFunctions σ ℝ` contains all convolutions `φ ⋆ σ` and their affine rescalings,
   and taking difference quotients shows that if `ψ` is `C^k` with all affine rescalings in a
   closed-on-compacts submodule `M`, then `t ↦ t ^ k * iteratedDeriv k ψ θ` lies in `M`.
   If some monomial `t ^ k` is missing from the closure, then `iteratedDeriv k (φ ⋆ σ) = 0` for
   every bump function `φ`, forcing `φ ⋆ σ` and hence `σ` to be a polynomial of degree `< k`.

Combining univariate density with the polynomial obstruction yields the characterization on any
nontrivial real inner product space: networks with continuous activation `σ` are dense on compact
sets if and only if `σ` is not a polynomial function. Bounded nonconstant continuous activations
and continuous activations with distinct limits at `±∞` are nonpolynomial, yielding Hornik's and
Cybenko's theorems.

## Main results

* `TauCeti.denseOnCompacts_shallowNetFunctions_of_real`: reduction from `E` to `ℝ`.
* `TauCeti.pow_mul_iteratedDeriv_compAffine_mem_closureOnCompacts`,
  `TauCeti.pow_mul_iteratedDeriv_mem_closureOnCompacts`: monomials weighted by iterated
  derivatives lie in the compact-convergence closure.
* `TauCeti.denseOnCompacts_shallowNetFunctions_real`: density on `ℝ` for continuous nonpolynomial
  activations.
* `TauCeti.denseOnCompacts_shallowNetFunctions_iff`: the theorem of Leshno, Lin, Pinkus and
  Schocken.
* `TauCeti.denseOnCompacts_shallowNetFunctions_of_bounded`: Hornik's theorem.
* `TauCeti.denseOnCompacts_shallowNetFunctions_of_tendsto`: Cybenko's theorem for continuous
  activations with distinct limits at `-∞` and `+∞`.

## References

* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken, *Multilayer feedforward networks with a
  nonpolynomial activation function can approximate any function*, Neural Networks 6 (1993),
  861–867.
* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8 (1999),
  143–195: Theorem 3.1, Propositions 3.3, 3.4, 3.7, and pp. 152–153.
* K. Hornik, *Approximation capabilities of multilayer feedforward networks*, Neural Networks 4
  (1991), 251–257.
* G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Math. Control Signals
  Systems 2 (1989), 303–314.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Convolution RealInnerProductSpace Topology

namespace TauCeti

/-- **Reduction to one variable.** If univariate one-hidden-layer networks with activation `σ` are
dense on compact subsets of `ℝ`, then networks with activation `σ` are dense on compact subsets of
any real inner product space `E`. No regularity of `σ` is assumed. -/
theorem denseOnCompacts_shallowNetFunctions_of_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ → ℝ}
    (hσ : DenseOnCompacts (shallowNetFunctions σ ℝ)) :
    DenseOnCompacts (shallowNetFunctions σ E) := by
  refine denseOnCompacts_span_ridge.of_approx ?_
  rw [← coe_shallowNetSubmodule, ← (shallowNetSubmodule σ E).coe_closureOnCompacts]
  refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, h, hh, rfl⟩
  have hh_cl : h ∈ closureOnCompacts (shallowNetFunctions σ ℝ) :=
    mem_closureOnCompacts_iff.mpr fun K hK ε hε => denseOnCompacts_iff.mp hσ hK hh.continuousOn hε
  exact Submodule.mem_closureOnCompacts.mpr (by
    rw [coe_shallowNetSubmodule]
    exact comp_mem_closureOnCompacts (e := fun x : E => ⟪a, x⟫) (by fun_prop)
      (fun _ hg => compInner_mem_shallowNetFunctions hg a) hh_cl)

/-- Mean value theorem on `Icc (-M) M` for two distinct points `u ≠ v`, returning a point `c`
strictly closer to `u` than `v` is. -/
private theorem exists_deriv_eq_slope_mem_Icc {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {M u v : ℝ}
    (hu : u ∈ Icc (-M) M) (hv : v ∈ Icc (-M) M) (hne : u ≠ v) :
    ∃ c ∈ Icc (-M) M, |c - u| < |v - u| ∧ deriv g c = (g v - g u) / (v - u) := by
  have hlt : min u v < max u v := min_lt_max.mpr hne
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hlt hg.continuous.continuousOn
    hg.differentiable_one.differentiableOn
  refine ⟨c, Ioo_subset_Icc_self (Ioo_subset_Ioo (le_min hu.1 hv.1) (max_le hu.2 hv.2) hc), ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with huv | hvu
    · rw [min_eq_left huv.le, max_eq_right huv.le] at hc
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr huv)]
      exact sub_lt_sub_right hc.2 u
    · rw [min_eq_right hvu.le, max_eq_left hvu.le] at hc
      rw [abs_sub_comm c u, abs_of_pos (sub_pos.mpr hc.2), abs_sub_comm v u,
        abs_of_pos (sub_pos.mpr hvu)]
      exact sub_lt_sub_left hc.1 u
  · rcases lt_or_gt_of_ne hne with huv | hvu
    · simpa [min_eq_left huv.le, max_eq_right huv.le] using hce
    · rw [min_eq_right hvu.le, max_eq_left hvu.le] at hce
      rw [hce]
      field_simp
      ring

/-- Pointwise error bound for the difference quotient of `t ^ j * g (a * t + θ)` with respect
to `a` on `|t| ≤ R`, in terms of the modulus of continuity of `deriv g` on `[-M, M]`. -/
private theorem abs_slope_pow_mul_sub_le {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {j : ℕ}
    {a θ R δ η h t : ℝ} (hR : 0 < R) (hη : 0 < η) (ht : |t| ≤ R) (hh0 : h ≠ 0) (hh1 : |h| ≤ 1)
    (hhδ : |h| < δ / R)
    (hδ_bound : ∀ x ∈ Icc (-(|a| * R + |θ| + R)) (|a| * R + |θ| + R),
      ∀ y ∈ Icc (-(|a| * R + |θ| + R)) (|a| * R + |θ| + R),
      dist x y < δ → dist (deriv g x) (deriv g y) < η) :
    |h⁻¹ * (t ^ j * g ((a + h) * t + θ) - t ^ j * g (a * t + θ)) -
        t ^ (j + 1) * deriv g (a * t + θ)| ≤ R ^ (j + 1) * η := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [mul_nonneg (pow_nonneg hR.le _) hη.le]
  let M : ℝ := |a| * R + |θ| + R
  let u := a * t + θ
  let v := (a + h) * t + θ
  have hu_abs : |u| ≤ |a| * R + |θ| := (abs_add_le _ _).trans
    (by rw [abs_mul]; gcongr)
  have hv_abs : |v| ≤ M := calc
    |v| = |u + h * t| := congrArg abs (by dsimp [u, v]; ring)
    _ ≤ |u| + |h| * |t| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ (|a| * R + |θ|) + 1 * R := add_le_add hu_abs (mul_le_mul hh1 ht (abs_nonneg t) zero_le_one)
    _ = M := by ring
  obtain ⟨c, hc_mem, hcu, hc_slope⟩ := exists_deriv_eq_slope_mem_Icc hg
    (abs_le.mp (hu_abs.trans (by linarith))) (abs_le.mp hv_abs)
    (fun huv => mul_ne_zero hh0 ht0 (by dsimp [u, v] at huv; linarith))
  have hcu_lt : |c - u| < δ := calc
    |c - u| < |v - u| := hcu
    _ = |h| * |t| := by rw [show v - u = h * t by dsimp [u, v]; ring, abs_mul]
    _ ≤ |h| * R := mul_le_mul_of_nonneg_left ht (abs_nonneg h)
    _ < (δ / R) * R := mul_lt_mul_of_pos_right hhδ hR
    _ = δ := div_mul_cancel₀ δ hR.ne'
  have hc_dist : |deriv g c - deriv g u| < η := by
    simpa [Real.dist_eq] using hδ_bound c hc_mem u
      (abs_le.mp (hu_abs.trans (by linarith))) (by simpa [Real.dist_eq] using hcu_lt)
  have hdiff : h⁻¹ * (t ^ j * g v - t ^ j * g u) - t ^ (j + 1) * deriv g u =
      t ^ (j + 1) * (deriv g c - deriv g u) := by
    rw [hc_slope, show v - u = h * t by dsimp [u, v]; ring]; field_simp; ring
  dsimp only [u, v] at hdiff
  rw [hdiff, abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht _) hc_dist.le (abs_nonneg _)
    (pow_nonneg hR.le _)

/-- Difference quotients of `t ^ j * g (a * t + θ)` with respect to `a` converge uniformly on any
compact set `K ⊆ ℝ` to `t ^ (j + 1) * deriv g (a * t + θ)` when `g` is `C¹`. -/
private theorem tendstoUniformlyOn_slope_pow_mul {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (j : ℕ)
    (a θ : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun h t => h⁻¹ * (t ^ j * g ((a + h) * t + θ) - t ^ j * g (a * t + θ)))
      (fun t => t ^ (j + 1) * deriv g (a * t + θ)) (𝓝[≠] 0) K := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max r 1
  have hR0 : 0 < R := zero_lt_one.trans_le (le_max_right r 1)
  have hKR : ∀ t ∈ K, |t| ≤ R := fun t ht => (mem_closedBall_zero_iff.mp (hr ht)).trans
    (le_max_left r 1)
  let M : ℝ := |a| * R + |θ| + R
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous
      (hg.continuous_deriv le_rfl).continuousOn)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := huc (ε / (2 * R ^ (j + 1))) (div_pos hε (by positivity))
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos
    (div_pos hδ hR0)))] with h ⟨hh0, hh_lt⟩ t ht
  rw [Metric.mem_ball, Real.dist_0_eq_abs, lt_min_iff] at hh_lt
  rw [dist_comm, Real.dist_eq]
  refine (abs_slope_pow_mul_sub_le hg hR0 (div_pos hε (by positivity)) (hKR t ht)
    hh0 hh_lt.1.le hh_lt.2 hδ_bound).trans_lt ?_
  calc R ^ (j + 1) * (ε / (2 * R ^ (j + 1))) = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Monomials from derivatives (affine form).** If `ψ` is `C^k` and every affine rescaling
`t ↦ ψ (a * t + θ)` lies in the compact-convergence closure `M.closureOnCompacts` of a submodule
`M`, then `t ↦ t ^ k * iteratedDeriv k ψ (a * t + θ)` also lies in `M.closureOnCompacts`. -/
theorem pow_mul_iteratedDeriv_compAffine_mem_closureOnCompacts {M : Submodule ℝ (ℝ → ℝ)}
    {ψ : ℝ → ℝ} {k : ℕ} (hψ : ContDiff ℝ k ψ)
    (hmem : ∀ a θ : ℝ, (fun t => ψ (a * t + θ)) ∈ M.closureOnCompacts) (a θ : ℝ) :
    (fun t => t ^ k * iteratedDeriv k ψ (a * t + θ)) ∈ M.closureOnCompacts := by
  induction k generalizing a θ with
  | zero => simpa using hmem a θ
  | succ k ih =>
    have hψ' := (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hψ)
    have hmem_slope : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        (fun t => h⁻¹ * (t ^ k * iteratedDeriv k ψ ((a + h) * t + θ) -
          t ^ k * iteratedDeriv k ψ (a * t + θ))) ∈ closureOnCompacts (M : Set (ℝ → ℝ)) :=
      Eventually.of_forall fun h => Submodule.mem_closureOnCompacts.mp <|
        M.closureOnCompacts.smul_mem h⁻¹ (M.closureOnCompacts.sub_mem
          (ih hψ'.1 (a + h) θ) (ih hψ'.1 a θ))
    refine Submodule.mem_closureOnCompacts.mpr
      (mem_closureOnCompacts_of_tendstoUniformlyOn hmem_slope fun K hK => ?_)
    simpa only [iteratedDeriv_succ] using tendstoUniformlyOn_slope_pow_mul hψ'.2 k a θ hK

/-- **Monomials from derivatives.** If `ψ` is `C^k` and every affine rescaling `t ↦ ψ (a * t + θ)`
lies in `M.closureOnCompacts`, then `t ↦ t ^ k * iteratedDeriv k ψ θ` lies in
`M.closureOnCompacts` for every `θ`. -/
theorem pow_mul_iteratedDeriv_mem_closureOnCompacts {M : Submodule ℝ (ℝ → ℝ)} {ψ : ℝ → ℝ}
    {k : ℕ} (hψ : ContDiff ℝ k ψ)
    (hmem : ∀ a θ : ℝ, (fun t => ψ (a * t + θ)) ∈ M.closureOnCompacts) (θ : ℝ) :
    (fun t => t ^ k * iteratedDeriv k ψ θ) ∈ M.closureOnCompacts := by
  simpa using pow_mul_iteratedDeriv_compAffine_mem_closureOnCompacts hψ hmem 0 θ

/-- If the monomial `t ^ k` is absent from the compact-convergence closure of univariate
networks with continuous activation `σ`, then convolution with any normed bump function is a
polynomial of degree `< k`. -/
private theorem exists_mem_degreeLT_convolution_of_pow_notMem {σ : ℝ → ℝ} (hσ : Continuous σ)
    {k : ℕ} (hk : (fun t : ℝ => t ^ k) ∉ (shallowNetSubmodule σ ℝ).closureOnCompacts)
    (φ : ContDiffBump (0 : ℝ)) :
    ∃ p ∈ Polynomial.degreeLT ℝ k, φ.normed volume ⋆ σ = fun t => p.eval t := by
  let ψ := φ.normed volume ⋆ σ
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hσ.locallyIntegrable
  have hψ_mem : ψ ∈ closureOnCompacts (shallowNetFunctions σ ℝ) :=
    convolution_mem_closureOnCompacts_shallowNetFunctions hσ φ.integrable_normed
      φ.hasCompactSupport_normed
  have hψ_aff (a θ : ℝ) : (fun t => ψ (a * t + θ)) ∈
      (shallowNetSubmodule σ ℝ).closureOnCompacts :=
    Submodule.mem_closureOnCompacts.mpr (by
      simpa only [coe_shallowNetSubmodule, smul_eq_mul] using
        compAffine_mem_closureOnCompacts_shallowNetFunctions hψ_mem a θ)
  have hderiv0 : ∀ θ, iteratedDeriv k ψ θ = 0 := by
    intro θ
    by_contra hθ
    have hmem := pow_mul_iteratedDeriv_mem_closureOnCompacts
      (hψ_smooth.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))) hψ_aff θ
    have hpow : (fun t : ℝ => t ^ k) =
        (iteratedDeriv k ψ θ)⁻¹ • fun t : ℝ => t ^ k * iteratedDeriv k ψ θ := by
      ext t
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [hpow] at hk
    exact hk ((shallowNetSubmodule σ ℝ).closureOnCompacts.smul_mem _ hmem)
  obtain ⟨p, hp, hpe⟩ := exists_mem_degreeLT_of_iteratedDeriv_eq_zero
    (fun j _ => hψ_smooth.differentiable_iteratedDeriv j
      (by exact_mod_cast (WithTop.coe_lt_top j : (j : ℕ∞) < ⊤)))
    hderiv0
  exact ⟨p, hp, funext hpe⟩

/-- **Univariate density.** If `σ : ℝ → ℝ` is continuous and not a polynomial function, then
univariate one-hidden-layer networks with activation `σ` are dense on compact subsets of `ℝ`. -/
theorem denseOnCompacts_shallowNetFunctions_real {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hpoly : ¬ ∃ p : ℝ[X], ∀ t, σ t = p.eval t) :
    DenseOnCompacts (shallowNetFunctions σ ℝ) := by
  by_cases hmon : ∀ k : ℕ, (fun t : ℝ => t ^ k) ∈ (shallowNetSubmodule σ ℝ).closureOnCompacts
  · refine denseOnCompacts_polynomial_eval.of_approx ?_
    rintro _ ⟨p, rfl⟩
    rw [← coe_shallowNetSubmodule, ← (shallowNetSubmodule σ ℝ).coe_closureOnCompacts]
    have hp : (fun t : ℝ => p.eval t) = ∑ k ∈ p.support, p.coeff k • fun t : ℝ => t ^ k := by
      ext t
      simp [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_apply]
    dsimp only
    rw [hp]
    exact (shallowNetSubmodule σ ℝ).closureOnCompacts.sum_mem fun k _ =>
      (shallowNetSubmodule σ ℝ).closureOnCompacts.smul_mem _ (hmon k)
  · exfalso
    push Not at hmon
    obtain ⟨k, hk⟩ := hmon
    have hσ_cl : σ ∈ closureOnCompacts
        {f : ℝ → ℝ | ∃ p ∈ Polynomial.degreeLT ℝ k, f = fun t => p.eval t} := by
      refine mem_closureOnCompacts_iff.mpr fun K hK ε hε => ?_
      have huc : UniformContinuousOn σ (Metric.cthickening 1 K) :=
        hK.cthickening.uniformContinuousOn_of_continuous hσ.continuousOn
      obtain ⟨δ, hδ, hσδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
      have hr : 0 < min 1 δ := lt_min one_pos hδ
      let φ : ContDiffBump (0 : ℝ) := ⟨min 1 δ / 2, min 1 δ, half_pos hr, half_lt_self hr⟩
      obtain ⟨p, hp, hpe⟩ := exists_mem_degreeLT_convolution_of_pow_notMem hσ hk φ
      refine ⟨φ.normed volume ⋆ σ, ⟨p, hp, hpe⟩, fun t ht => ?_⟩
      have hdist := φ.dist_normed_convolution_le (μ := volume) hσ.aestronglyMeasurable
        (x₀ := t) (ε := ε / 2) fun y hy => by
          rw [Metric.mem_ball, lt_min_iff] at hy
          exact (hσδ y (Metric.mem_cthickening_of_dist_le _ t _ _ ht hy.1.le) t
            (Metric.self_subset_cthickening _ ht) hy.2).le
      rw [Real.dist_eq, abs_sub_comm]
      exact hdist.trans_lt (half_lt_self hε)
    rw [closureOnCompacts_eval_degreeLT k] at hσ_cl
    obtain ⟨p, _, hp⟩ := hσ_cl
    exact hpoly ⟨p, fun t => congrFun hp t⟩

/-- **The theorem of Leshno, Lin, Pinkus and Schocken.** For a continuous activation `σ : ℝ → ℝ`
and a nontrivial real inner product space `E`, the functions computed by one-hidden-layer networks
with activation `σ` are dense on compact sets if and only if `σ` is not a polynomial function. -/
theorem denseOnCompacts_shallowNetFunctions_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {σ : ℝ → ℝ} (hσ : Continuous σ) :
    DenseOnCompacts (shallowNetFunctions σ E) ↔ ¬ ∃ p : ℝ[X], ∀ t, σ t = p.eval t :=
  ⟨fun h ⟨_, hp⟩ => not_denseOnCompacts_shallowNetFunctions_of_polynomial hp h,
   fun h => denseOnCompacts_shallowNetFunctions_of_real
     (denseOnCompacts_shallowNetFunctions_real hσ h)⟩

/-- **Hornik's theorem.** One-hidden-layer networks with a continuous, bounded, nonconstant
activation are dense on compact sets of every real inner product space. -/
theorem denseOnCompacts_shallowNetFunctions_of_bounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hb : ∃ M, ∀ t, |σ t| ≤ M) (hnc : ∃ s t, σ s ≠ σ t) :
    DenseOnCompacts (shallowNetFunctions σ E) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact denseOnCompacts_shallowNetFunctions_of_subsingleton σ
  refine (denseOnCompacts_shallowNetFunctions_iff hσ).mpr ?_
  rintro ⟨p, hp⟩
  obtain ⟨M, hM⟩ := hb
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun t => |p.eval t|) :=
    ⟨M, eventually_atTop.mpr ⟨0, fun t _ => by simpa [hp t] using hM t⟩⟩
  have hdeg : p.degree ≤ 0 := Polynomial.isBoundedUnder_abs_atTop_iff.mp hbd
  obtain ⟨s, t, hst⟩ := hnc
  rw [hp s, hp t, Polynomial.eq_C_of_degree_le_zero hdeg] at hst
  simp at hst

/-- **Cybenko's theorem (continuous activations with distinct limits at infinity).** A continuous
activation `σ : ℝ → ℝ` with finite, distinct limits at `-∞` and `+∞` gives one-hidden-layer
networks dense on compact sets of every real inner product space. -/
theorem denseOnCompacts_shallowNetFunctions_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ → ℝ} (hσ : Continuous σ) {a b : ℝ} (hab : a ≠ b)
    (hbot : Tendsto σ atBot (𝓝 a)) (htop : Tendsto σ atTop (𝓝 b)) :
    DenseOnCompacts (shallowNetFunctions σ E) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact denseOnCompacts_shallowNetFunctions_of_subsingleton σ
  refine (denseOnCompacts_shallowNetFunctions_iff hσ).mpr ?_
  rintro ⟨p, hp⟩
  have hσ_eq : σ = fun t => p.eval t := funext hp
  rw [hσ_eq, Polynomial.tendsto_atTop_nhds_iff] at htop
  rw [hσ_eq, htop] at hbot
  simp only [Polynomial.eval_C] at hbot
  exact hab (tendsto_nhds_unique hbot tendsto_const_nhds)

end TauCeti
