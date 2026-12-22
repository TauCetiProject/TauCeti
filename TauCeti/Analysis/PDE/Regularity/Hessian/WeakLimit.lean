/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Trace
import TauCeti.MeasureTheory.Function.Lp.WeakConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weak limits of strong solutions of non-divergence-form equations

Let `Ω` be an open subset of a finite-dimensional real inner product space `V` and `1 < p`. Suppose
that `uₙ ∈ W^{2,p}(Ω)` are strong solutions of

`tr (Aₙ ∘ D²uₙ) = fₙ` almost everywhere in `Ω`,

with coefficient fields `Aₙ` bounded by a common `Λ` and converging almost everywhere to `A₀`, that
`uₙ → u₀` weakly in `W^{2,p}(Ω)`, and that `∫_S fₙ → ∫_S f₀` for every set `S ⊆ Ω` of finite
measure. Then `u₀` solves the limit equation `tr (A₀ ∘ D²u₀) = f₀` almost everywhere in `Ω`
(`TauCeti.ae_traceCLM_comp_iteratedGradient_eq_of_tendsto_toWeakSpace`). No symmetry, continuity or
ellipticity of the coefficients is needed, nor any regularity of `Ω`.

The difficulty is that `tr (Aₙ ∘ D²uₙ)` is a product of two sequences of which only the first
converges strongly, almost everywhere, and the second only weakly, in `Lᵖ`. Since the `Aₙ` are
bounded, `Aₙ → A₀` in `L^q(S)` for every finite `q`, in particular for the exponent conjugate to
`p`, and this strong convergence pairs with the weak convergence of the Hessians
(`ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace`).

This is the passage to the limit in the contradiction argument for a priori estimates of the
Dirichlet problem that are uniform over a class of coefficient fields. A normalized sequence of
solutions has a weakly convergent subsequence, since `W^{2,p}(Ω)` is reflexive
(`TauCeti.Wkp.surjective_inclusionInDoubleDual`). If the coefficient fields are precompact for
convergence almost everywhere, as fields with a common bound and a common modulus of vanishing
mean oscillation are, the limit solves the limit equation. A zero-order term `cₙ uₙ` with bounded
`cₙ` is handled by moving it into `fₙ`: when `uₙ → u₀` strongly in `Lᵖ(Ω)`, as a compact embedding
provides, and `cₙ → c₀` weak-* in `L^∞(Ω)`, then `∫_S cₙ uₙ → ∫_S c₀ u₀`.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. **336** (1993),
  841–853, §4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.17 (the contradiction argument removing the `Lᵖ` norm from the a priori estimate).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {Omega : Opens V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Weak limits of strong solutions with converging coefficients.** Let `1 < p`, let `uₙ → u₀`
weakly in `W^{2,p}(Ω)`, and let the coefficient fields `Aₙ` be bounded by `Λ` and converge almost
everywhere on `Ω` to `A₀`. If `tr (Aₙ ∘ D²uₙ) = fₙ` almost everywhere on `Ω`, and `∫_S fₙ → ∫_S f₀`
for every measurable `S` of finite measure, with `f₀` integrable on such sets, then
`tr (A₀ ∘ D²u₀) = f₀` almost everywhere on `Ω`. -/
theorem ae_traceCLM_comp_iteratedGradient_eq_of_tendsto_toWeakSpace (hp : 1 < p)
    {A : ℕ → V → V →L[ℝ] V} {A₀ : V → V →L[ℝ] V} {Λ : ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) (μ.restrict Omega))
    (hAΛ : ∀ n, ∀ᵐ x ∂μ.restrict Omega, ‖A n x‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂μ.restrict Omega, Tendsto (fun n ↦ A n x) atTop (𝓝 (A₀ x)))
    {u : ℕ → Wkp μ Omega p 2} {u₀ : Wkp μ Omega p 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Wkp μ Omega p 2) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Wkp μ Omega p 2) u₀)))
    {f : ℕ → V → ℝ} {f₀ : V → ℝ}
    (hf₀ : ∀ S, MeasurableSet S → μ.restrict Omega S < ∞ → IntegrableOn f₀ S (μ.restrict Omega))
    (hf : ∀ S, MeasurableSet S → μ.restrict Omega S < ∞ →
      Tendsto (fun n ↦ ∫ x in S, f n x ∂μ.restrict Omega) atTop
        (𝓝 (∫ x in S, f₀ x ∂μ.restrict Omega)))
    (heq : ∀ n, ∀ᵐ x ∂μ.restrict Omega,
      traceCLM ℝ V (A n x ∘L Wkp.iteratedGradient 1 (u n) x) = f n x) :
    ∀ᵐ x ∂μ.restrict Omega, traceCLM ℝ V (A₀ x ∘L Wkp.iteratedGradient 1 u₀ x) = f₀ x := by
  -- The bilinear form `(a, G) ↦ tr (a ∘ G)`.
  let B := (ContinuousLinearMap.compL ℝ (V →L[ℝ] V) (V →L[ℝ] V) ℝ (traceCLM ℝ V)).comp
    (ContinuousLinearMap.compL ℝ V V V)
  have hB (a G : V →L[ℝ] V) : B a G = traceCLM ℝ V (a ∘L G) := by simp [B]
  -- The Hessians converge weakly in `Lᵖ`.
  have hD :=
    (Wkp.iteratedGradientL (mu := μ) (Omega := Omega) (p := p) 1).tendsto_toWeakSpace_comp hu
  -- `tr (A₀ ∘ D²u₀)` is the `Lᵖ` function `T (D²u₀)`, integrable on sets of finite measure.
  have hA₀ : AEStronglyMeasurable A₀ (μ.restrict Omega) :=
    aestronglyMeasurable_of_tendsto_ae atTop hA hAlim
  have hA₀Λ := ae_norm_le_of_ae_tendsto hAΛ hAlim
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp (p := p) hA₀ hA₀Λ
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun S _ hSμ ↦ ?_) hf₀
    (fun S hS hSμ ↦ ?_)
  · have : IsFiniteMeasure ((μ.restrict Omega).restrict S) := isFiniteMeasure_restrict.2 hSμ.ne
    exact (((Lp.memLp (T (Wkp.iteratedGradient 1 u₀))).restrict S).integrable
      (Fact.out : (1 : ℝ≥0∞) ≤ p)).congr (ae_restrict_of_ae (hT _))
  -- Both sides are the limit of `∫_S tr (Aₙ ∘ D²uₙ) = ∫_S fₙ`.
  have hlim :=
    ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace
      B hp hA hAΛ hAlim hD hSμ.ne
  have hGL (w : Wkp μ Omega p 2) : Wkp.iteratedGradientL 1 w = Wkp.iteratedGradient 1 w :=
    Wkp.iteratedGradientL_apply 1 w
  simp only [hB, hGL] at hlim
  refine tendsto_nhds_unique hlim ((hf S hS hSμ).congr fun n ↦ ?_)
  exact integral_congr_ae (ae_restrict_of_ae ((heq n).mono fun x hx ↦ hx.symm))

end TauCeti
