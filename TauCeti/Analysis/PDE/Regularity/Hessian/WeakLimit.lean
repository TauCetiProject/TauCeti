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
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Restriction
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
`cₙ` is handled by moving it into `fₙ`: when `Ω` has finite measure, `uₙ → u₀` strongly in
`Lᵖ(Ω)`, as a compact embedding provides, and `cₙ → c₀` weak-* in `L^∞(Ω)`, then
`∫_S cₙ uₙ → ∫_S c₀ u₀`. So if `tr (Aₙ ∘ D²uₙ) + cₙ uₙ = fₙ` with `fₙ → f₀` weakly in `Lᵖ(Ω)`,
the limit solves `tr (A₀ ∘ D²u₀) + c₀ u₀ = f₀` (`TauCeti.ae_traceCLM_comp_add_mul_eq_of_tendsto`).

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

open Filter _root_.MeasureTheory TopologicalSpace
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

/-- **Weak limits of strong solutions with a weak-* convergent zero-order coefficient.** Let
`1 < p`, let `Ω` have finite measure, let `wₖ → u₀` weakly in `W^{2,p}(Ω)` with values `wₖ → u₀`
strongly in `Lᵖ(Ω)`, let the coefficient fields `Aₖ` be bounded by `Λ` and converge almost
everywhere on `Ω` to `A₀`, and let `|cₖ| ≤ κ` converge weak-* in `L^∞(Ω)` to `H` with `|H| ≤ κ`. If
`tr (Aₖ ∘ D²wₖ) + cₖ wₖ = fₖ` almost everywhere on `Ω` with `fₖ → f₀` weakly in `Lᵖ(Ω)`, then
`tr (A₀ ∘ D²u₀) + H u₀ = f₀` almost everywhere on `Ω`. -/
theorem ae_traceCLM_comp_add_mul_eq_of_tendsto (hp : 1 < p)
    [IsFiniteMeasure (μ.restrict Omega)] {w : ℕ → Wkp μ Omega p 2} {u₀ : Wkp μ Omega p 2}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ _ (w k)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hwv : Tendsto (fun k ↦ Wkp.value 2 (w k)) atTop (𝓝 (Wkp.value 2 u₀)))
    {A : ℕ → V → V →L[ℝ] V} {A₀ : V → V →L[ℝ] V}
    (hA : ∀ k, AEStronglyMeasurable (A k) (μ.restrict Omega)) {Λ : ℝ}
    (hAΛ : ∀ k, ∀ᵐ x ∂μ.restrict Omega, ‖A k x‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂μ.restrict Omega, Tendsto (fun k ↦ A k x) atTop (𝓝 (A₀ x)))
    {c : ℕ → V → ℝ} {κ : ℝ} (hc : ∀ k, AEStronglyMeasurable (c k) (μ.restrict Omega))
    (hcκ : ∀ k, ∀ᵐ x ∂μ.restrict Omega, |c k x| ≤ κ) {H : V → ℝ}
    (hH : AEStronglyMeasurable H (μ.restrict Omega))
    (hHκ : ∀ᵐ x ∂μ.restrict Omega, |H x| ≤ κ)
    (hlim : ∀ ψ : Lp ℝ 1 (μ.restrict Omega),
      Tendsto (fun k ↦ ∫ x, c k x * ψ x ∂μ.restrict Omega) atTop
        (𝓝 (∫ x, H x * ψ x ∂μ.restrict Omega)))
    {f : ℕ → Lp ℝ p (μ.restrict Omega)} {f₀ : Lp ℝ p (μ.restrict Omega)}
    (hf : Tendsto (fun k ↦ toWeakSpace ℝ _ (f k)) atTop (𝓝 (toWeakSpace ℝ _ f₀)))
    (heq : ∀ k, ∀ᵐ x ∂μ.restrict Omega,
      traceCLM ℝ V (A k x ∘L Wkp.iteratedGradient 1 (w k) x) + c k x * Wkp.value 2 (w k) x =
        f k x) :
    ∀ᵐ x ∂μ.restrict Omega,
      traceCLM ℝ V (A₀ x ∘L Wkp.iteratedGradient 1 u₀ x) + H x * Wkp.value 2 u₀ x = f₀ x := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hint {a : V → ℝ} (ha : AEStronglyMeasurable a (μ.restrict Omega))
      (haκ : ∀ᵐ x ∂μ.restrict Omega, |a x| ≤ κ) (v : Lp ℝ p (μ.restrict Omega)) :
      Integrable (fun x ↦ a x * v x) (μ.restrict Omega) :=
    ((Lp.memLp v).integrable hp1).bdd_mul ha (haκ.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
  have heq' (k : ℕ) : ∀ᵐ x ∂μ.restrict Omega,
      traceCLM ℝ V (A k x ∘L Wkp.iteratedGradient 1 (w k) x) =
        f k x - c k x * Wkp.value 2 (w k) x :=
    (heq k).mono fun x hx ↦ eq_sub_of_add_eq hx
  -- Move the zero-order term to the right: `tr (Aₖ ∘ D²wₖ) = fₖ - cₖ wₖ`.
  have key := ae_traceCLM_comp_iteratedGradient_eq_of_tendsto_toWeakSpace hp hA hAΛ hAlim hw
    (f₀ := fun x ↦ f₀ x - H x * Wkp.value 2 u₀ x)
    (fun S _ _ ↦ (((Lp.memLp f₀).integrable hp1).sub (hint hH hHκ _)).integrableOn) ?_ heq'
  · filter_upwards [key] with x hx
    rw [hx]
    ring
  -- `∫_S fₖ → ∫_S f₀` and `∫_S cₖ wₖ → ∫_S H u₀`.
  intro S hS _
  -- Set integrals are continuous linear functionals on `L¹ ⊇ Lᵖ`.
  have h1 : Tendsto (fun k ↦ ∫ x in S, f k x ∂μ.restrict Omega) atTop
      (𝓝 (∫ x in S, f₀ x ∂μ.restrict Omega)) := by
    simpa using tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hf
      ((L1.setIntegralCLM ℝ S).comp (Lp.ofExponentLEL ℝ ℝ hp1))
  have h2 := Lp.tendsto_setIntegral_mul_of_tendsto hc hcκ hlim hwv hS
  have e (g : Lp ℝ p (μ.restrict Omega)) {a : V → ℝ} {v : Lp ℝ p (μ.restrict Omega)}
      (ha : Integrable (fun x ↦ a x * v x) (μ.restrict Omega)) :=
    integral_sub (((Lp.memLp g).integrable hp1).integrableOn (s := S)) ha.integrableOn
  rw [e f₀ (hint hH hHκ _)]
  simpa only [e _ (hint (hc _) (hcκ _) _)] using h1.sub h2

end TauCeti
