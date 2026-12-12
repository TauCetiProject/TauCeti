/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.NeuralNetwork.Shallow.Basic
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Algebra.Order.Polynomial
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedDeriv.CompactConvergence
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
   closed-on-compacts submodule `M`, then `t ↦ t ^ k * iteratedDeriv k ψ θ` lies in `M`
   (`TauCeti.pow_mul_iteratedDeriv_mem_closureOnCompacts`).
   If some monomial `t ^ k` is missing from the closure, then `iteratedDeriv k (φ ⋆ σ) = 0` for
   every bump function `φ`, forcing `φ ⋆ σ` and hence `σ` to be a polynomial of degree `< k`.

Combining univariate density with the polynomial obstruction yields the characterization on any
nontrivial real inner product space: networks with continuous activation `σ` are dense on compact
sets if and only if `σ` is not a polynomial function. Bounded nonconstant continuous activations
and continuous activations with distinct limits at `±∞` are nonpolynomial, yielding Hornik's and
Cybenko's theorems.

## Main results

* `TauCeti.denseOnCompacts_shallowNetFunctions_of_real`: reduction from `E` to `ℝ`.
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
      refine mem_closureOnCompacts_of_tendstoUniformlyOn (l := atTop)
        (F := fun n => (ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n).normed volume ⋆ σ)
        (Eventually.of_forall fun n => subset_closureOnCompacts _
          (exists_mem_degreeLT_convolution_of_pow_notMem hσ hk _)) fun K hK => ?_
      exact ContDiffBump.tendstoUniformlyOn_normed_convolution
        (ContDiffBump.tendsto_rOut_shrinking one_pos) one_pos
        (((hK.cthickening (r := 1)).uniformContinuousOn_of_continuous hσ.continuousOn).mono
          (Metric.thickening_subset_cthickening 1 K))
        hσ.aestronglyMeasurable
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
  refine denseOnCompacts_shallowNetFunctions_of_bounded hσ ?_ ?_
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
      (hσ.isBounded_range_iff_isBigO_atTop_atBot.mpr ⟨htop.isBigO_one ℝ, hbot.isBigO_one ℝ⟩)
    exact ⟨M, fun t => by simpa [Real.norm_eq_abs] using hM (σ t) ⟨t, rfl⟩⟩
  · by_contra hconst
    push Not at hconst
    have hσ_eq : σ = fun _ => σ 0 := funext fun t => hconst t 0
    rw [hσ_eq] at hbot htop
    exact hab ((tendsto_nhds_unique hbot tendsto_const_nhds).trans
      (tendsto_nhds_unique htop tendsto_const_nhds).symm)

end TauCeti
