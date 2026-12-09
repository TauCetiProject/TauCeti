/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Sobolev.Wkp.Reflexive
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.WeakConvergence
import TauCeti.MeasureTheory.Function.StronglyMeasurable.BoundedLimit
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weak limits of strong solutions of non-divergence-form equations

Let `Ω` be an open subset of a finite-dimensional real inner product space, let
`1 < p ≤ ∞`, and consider strong solutions `uₙ ∈ W^{2,p}(Ω)` of

`tr (Aₙ ∘ D²uₙ) + ⟪bₙ, ∇uₙ⟫ + cₙ uₙ = fₙ` almost everywhere in `Ω`,

whose coefficients are measurable and uniformly bounded, `‖Aₙ‖ ≤ Λ`, `‖bₙ‖ ≤ β`, `|cₙ| ≤ κ`, and
converge almost everywhere in `Ω` to `A`, `b`, `c`. This file shows that the equation passes to weak
limits: if `uₙ → u` weakly in `W^{2,p}(Ω)` and `fₙ → f` weakly in `Lᵖ(Ω)`, then
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere in `Ω`
(`TauCeti.PDE.ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_toWeakSpace`). No ellipticity and no
regularity of the coefficients is used. The zero-order coefficients need not converge almost
everywhere when the values `uₙ` converge in norm in `Lᵖ(Ω)`: it is then enough that `cₙ → c`
weak-* in `L^∞(Ω)`
(`TauCeti.PDE.ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_toWeakSpace_of_tendsto_value`).

For `p < ∞`, `W^{2,p}(Ω)` is reflexive (`TauCeti.Wkp.surjective_inclusionInDoubleDual`), so
every bounded sequence of such solutions has a weakly convergent subsequence, whose limit solves the
limit equation; when the `uₙ` vanish on `∂Ω` in the sense `uₙ ∈ W^{1,p}_0(Ω)`, so does the limit,
since `W^{1,p}_0(Ω)` is closed and convex, hence weakly closed
(`TauCeti.PDE.firstOrder_mem_w1p0Submodule_of_tendsto_toWeakSpace`,
`TauCeti.PDE.exists_subseq_tendsto_toWeakSpace_and_firstOrder_mem_w1p0Submodule_and_ae_eq`).

This is the closure step of the compactness argument that makes a priori `W^{2,p}` estimates for
the Dirichlet problem uniform over a class of coefficients (Chiarenza–Frasca–Longo, Theorem 4.4,
where the constant depends on the coefficients only through their ellipticity, bound and VMO
modulus). If such an estimate failed, there would be normalized solutions `uₙ` whose data `fₙ` tend
to zero. Principal coefficients with a common bound and VMO modulus are precompact in `L¹_loc`, so
after passing to a subsequence they converge almost everywhere; lower-order coefficients that are
merely bounded need not, and only have weak-* limits. On a bounded `Ω` a compact embedding
(Rellich) upgrades the convergence of the values `uₙ` to convergence in norm, which is what the
weak-* form of the closure step needs. The theorems give a weak limit solving the homogeneous
problem with limit coefficients, which vanishes by uniqueness for that problem. The contradiction
then comes from the estimate with the compact error `‖u‖_{Lᵖ}` together with the norm convergence
of the values, and is derived in
`TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.VanishingMeanOscillation`.

## The argument

Each of the three terms is a bounded bilinear expression `B (aₙ x) (gₙ x)` in a coefficient `aₙ`
and a component `gₙ` of `uₙ`: the Hessian `D²uₙ`, the gradient `∇uₙ` or the value `uₙ`. These
components are bounded linear images of `uₙ`, so they converge weakly in `Lᵖ(Ω)`, and the
coefficients converge almost everywhere and are bounded, so
`∫_S B (aₙ x) (gₙ x) → ∫_S B (a x) (g x)` on every set `S` of finite measure
(`ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace`).
When instead `cₙ → c` only weak-* and the values `uₙ` converge in norm, the zero-order term
converges by pairing weak-* against norm convergence
(`MeasureTheory.Lp.tendsto_setIntegral_mul_of_tendsto_eLpNorm_sub`). Integrating the equation
over `S` and passing to the limit shows that both sides of the limit equation have the same
integral over every measurable set of finite measure, so, the measure being σ-finite, they agree
almost everywhere.

## References

* F. Chiarenza, M. Frasca, P. Longo, *`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients*, Trans. Amer. Math. Soc. 336 (1993),
  841–853, Theorem 4.4.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.17 (the compactness argument with fixed coefficients).
-/

public section

open MeasureTheory Filter Topology Set Bornology InnerProductSpace TopologicalSpace
open scoped ENNReal

namespace TauCeti.PDE

open Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Weak convergence in `W^{2,p}(Ω)` gives weak convergence in `Lᵖ(Ω)` of the Hessian, the gradient
and the value. -/
private theorem tendsto_toWeakSpace_iteratedGradient_and_value {u : ℕ → Wkp mu Omega p 2}
    {u₀ : Wkp mu Omega p 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ _ (iteratedGradient 1 (u n))) atTop
        (𝓝 (toWeakSpace ℝ _ (iteratedGradient 1 u₀))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (iteratedGradient 0 (lowerOrder 1 (u n)))) atTop
        (𝓝 (toWeakSpace ℝ _ (iteratedGradient 0 (lowerOrder 1 u₀)))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (value 2 (u n))) atTop
        (𝓝 (toWeakSpace ℝ _ (value 2 u₀))) := by
  -- The operators are stated on `W^{1+1,p}`; these restatements fix the order to `2`.
  have e₁ (v : Wkp mu Omega p 2) : iteratedGradientL 1 v = iteratedGradient 1 v :=
    iteratedGradientL_apply 1 v
  have e₂ (v : Wkp mu Omega p 2) :
      (iteratedGradientL 0).comp (lowerOrderL 1) v = iteratedGradient 0 (lowerOrder 1 v) := by
    rw [ContinuousLinearMap.comp_apply, lowerOrderL_apply, iteratedGradientL_apply]
  have e₃ (v : Wkp mu Omega p 2) : valueL 2 v = value 2 v := valueL_apply 2 v
  exact ⟨by simpa only [e₁] using (iteratedGradientL 1).tendsto_toWeakSpace_comp hu,
    by simpa only [e₂] using
      ((iteratedGradientL 0).comp (lowerOrderL 1)).tendsto_toWeakSpace_comp hu,
    by simpa only [e₃] using (valueL 2).tendsto_toWeakSpace_comp hu⟩

/-- With bounded measurable coefficients, the three terms of the operator applied to
`v ∈ W^{2,p}(Ω)` are integrable on every set `S` of finite measure. -/
private theorem integrableOn_traceCLM_comp_and_inner_and_mul (v : Wkp mu Omega p 2)
    {A : E → E →L[ℝ] E} {b : E → E} {c : E → ℝ} {Λ β κ : ℝ}
    (hA : AEStronglyMeasurable A (mu.restrict (Omega : Set E)))
    (hAΛ : ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖A x‖ ≤ Λ)
    (hb : AEStronglyMeasurable b (mu.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (mu.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖c x‖ ≤ κ) {S : Set E}
    (hS : mu.restrict (Omega : Set E) S ≠ ∞) :
    IntegrableOn (fun x ↦ traceCLM ℝ E (A x ∘L iteratedGradient 1 v x)) S
        (mu.restrict (Omega : Set E)) ∧
      IntegrableOn (fun x ↦ ⟪b x, iteratedGradient 0 (lowerOrder 1 v) x⟫_ℝ) S
        (mu.restrict (Omega : Set E)) ∧
      IntegrableOn (fun x ↦ c x * value 2 v x) S (mu.restrict (Omega : Set E)) := by
  have : IsFiniteMeasure ((mu.restrict (Omega : Set E)).restrict S) := isFiniteMeasure_restrict.2 hS
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  exact ⟨((ContinuousLinearMap.compL ℝ (E →L[ℝ] E) (E →L[ℝ] E) ℝ (traceCLM ℝ E)) ∘L
      ContinuousLinearMap.compL ℝ E E E).integrable_of_bilin_of_bdd_left Λ hA.restrict
      (ae_restrict_of_ae hAΛ) (((Lp.memLp _).restrict S).integrable hp1),
    (innerSL ℝ).integrable_of_bilin_of_bdd_left β hb.restrict (ae_restrict_of_ae hbβ)
      (((Lp.memLp _).restrict S).integrable hp1),
    (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_left κ hc.restrict
      (ae_restrict_of_ae hcκ) (((Lp.memLp _).restrict S).integrable hp1)⟩

/-- With bounded measurable coefficients, the integral over a set `S` of finite measure of the
operator applied to `v ∈ W^{2,p}(Ω)` is the sum of the integrals of its three terms. -/
private theorem setIntegral_traceCLM_comp_add_inner_add_mul (v : Wkp mu Omega p 2)
    {A : E → E →L[ℝ] E} {b : E → E} {c : E → ℝ} {Λ β κ : ℝ}
    (hA : AEStronglyMeasurable A (mu.restrict (Omega : Set E)))
    (hAΛ : ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖A x‖ ≤ Λ)
    (hb : AEStronglyMeasurable b (mu.restrict (Omega : Set E)))
    (hbβ : ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (mu.restrict (Omega : Set E)))
    (hcκ : ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖c x‖ ≤ κ) {S : Set E}
    (hS : mu.restrict (Omega : Set E) S ≠ ∞) :
    ∫ x in S, traceCLM ℝ E (A x ∘L iteratedGradient 1 v x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 v) x⟫_ℝ + c x * value 2 v x
        ∂mu.restrict (Omega : Set E) =
      (∫ x in S, traceCLM ℝ E (A x ∘L iteratedGradient 1 v x) ∂mu.restrict (Omega : Set E)) +
        (∫ x in S, ⟪b x, iteratedGradient 0 (lowerOrder 1 v) x⟫_ℝ ∂mu.restrict (Omega : Set E)) +
        ∫ x in S, c x * value 2 v x ∂mu.restrict (Omega : Set E) := by
  obtain ⟨i₁, i₂, i₃⟩ := integrableOn_traceCLM_comp_and_inner_and_mul v hA hAΛ hb hbβ hc hcκ hS
  have j : IntegrableOn (fun x ↦ traceCLM ℝ E (A x ∘L iteratedGradient 1 v x) +
      ⟪b x, iteratedGradient 0 (lowerOrder 1 v) x⟫_ℝ) S (mu.restrict (Omega : Set E)) := i₁.add i₂
  rw [integral_add j i₃, integral_add i₁ i₂]

/-- The closure step, given the convergence of the zero-order term: with `Aₙ`, `bₙ` as in
`TauCeti.PDE.ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_toWeakSpace`, bounded measurable
`cₙ`, `c`, and `∫_S cₙ uₙ → ∫_S c u` on every set `S` of finite measure, the equation passes to the
limit. -/
private theorem ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_setIntegral_mul (hp : 1 < p)
    {u : ℕ → Wkp mu Omega p 2} {u₀ : Wkp mu Omega p 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    {A : ℕ → E → E →L[ℝ] E} {A₀ : E → E →L[ℝ] E}
    (hA : ∀ n, AEStronglyMeasurable (A n) (mu.restrict (Omega : Set E))) {Λ : ℝ}
    (hAΛ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖A n x‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ A n x) atTop (𝓝 (A₀ x)))
    {b : ℕ → E → E} {b₀ : E → E}
    (hb : ∀ n, AEStronglyMeasurable (b n) (mu.restrict (Omega : Set E))) {β : ℝ}
    (hbβ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖b n x‖ ≤ β)
    (hblim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    {c : ℕ → E → ℝ} {c₀ : E → ℝ}
    (hc : ∀ n, AEStronglyMeasurable (c n) (mu.restrict (Omega : Set E))) {κ : ℝ}
    (hcκ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖c n x‖ ≤ κ)
    (hc₀ : AEStronglyMeasurable c₀ (mu.restrict (Omega : Set E)))
    (hc₀κ : ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖c₀ x‖ ≤ κ)
    (hclim : ∀ S, MeasurableSet S → mu.restrict (Omega : Set E) S < ∞ →
      Tendsto (fun n ↦ ∫ x in S, c n x * value 2 (u n) x ∂mu.restrict (Omega : Set E)) atTop
        (𝓝 (∫ x in S, c₀ x * value 2 u₀ x ∂mu.restrict (Omega : Set E))))
    {f : ℕ → Lp ℝ p (mu.restrict (Omega : Set E))} {f₀ : Lp ℝ p (mu.restrict (Omega : Set E))}
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ _ (f n)) atTop (𝓝 (toWeakSpace ℝ _ f₀)))
    (heq : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E),
      traceCLM ℝ E (A n x ∘L iteratedGradient 1 (u n) x) +
        ⟪b n x, iteratedGradient 0 (lowerOrder 1 (u n)) x⟫_ℝ + c n x * value 2 (u n) x = f n x) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E),
      traceCLM ℝ E (A₀ x ∘L iteratedGradient 1 u₀ x) +
        ⟪b₀ x, iteratedGradient 0 (lowerOrder 1 u₀) x⟫_ℝ + c₀ x * value 2 u₀ x = f₀ x := by
  -- The limit coefficients `A`, `b` are measurable and satisfy the same bounds.
  obtain ⟨hA₀, hA₀Λ⟩ := aestronglyMeasurable_and_ae_norm_le_of_tendsto_ae hA hAΛ hAlim
  obtain ⟨hb₀, hb₀β⟩ := aestronglyMeasurable_and_ae_norm_le_of_tendsto_ae hb hbβ hblim
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs ↦ by
      obtain ⟨i₁, i₂, i₃⟩ :=
        integrableOn_traceCLM_comp_and_inner_and_mul u₀ hA₀ hA₀Λ hb₀ hb₀β hc₀ hc₀κ hs.ne
      exact (i₁.add i₂).add i₃)
    (fun s _ hs ↦ have := isFiniteMeasure_restrict.2 hs.ne
      ((Lp.memLp f₀).restrict s).integrable Fact.out) fun S hS hS' ↦ ?_
  -- The principal and first-order terms are bounded bilinear expressions in a coefficient and a
  -- component of `uₙ`, whose integrals over `S` converge.
  obtain ⟨hH, hG, -⟩ := tendsto_toWeakSpace_iteratedGradient_and_value hu
  have h₁ :=
    ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace
      ((ContinuousLinearMap.compL ℝ (E →L[ℝ] E) (E →L[ℝ] E) ℝ (traceCLM ℝ E)) ∘L
        ContinuousLinearMap.compL ℝ E E E) hp hA hAΛ hAlim hH hS'.ne
  have h₂ : Tendsto (fun n ↦ ∫ x in S, ⟪b n x, iteratedGradient 0 (lowerOrder 1 (u n)) x⟫_ℝ
      ∂mu.restrict (Omega : Set E)) atTop
      (𝓝 (∫ x in S, ⟪b₀ x, iteratedGradient 0 (lowerOrder 1 u₀) x⟫_ℝ
        ∂mu.restrict (Omega : Set E))) :=
    ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace
      (innerSL ℝ) hp hb hbβ hblim hG hS'.ne
  -- The data converge in the same way, with the constant coefficient `1`.
  have hF :=
    ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace
      (ContinuousLinearMap.mul ℝ ℝ) hp (M := fun _ _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
      (C := 1) (fun _ ↦ ae_of_all _ fun _ ↦ by simp) (ae_of_all _ fun _ ↦ tendsto_const_nhds) hf
      hS'.ne
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply', one_mul] at h₁ hF
  rw [setIntegral_traceCLM_comp_add_inner_add_mul u₀ hA₀ hA₀Λ hb₀ hb₀β hc₀ hc₀κ hS'.ne]
  refine tendsto_nhds_unique ((h₁.add h₂).add (hclim S hS hS')) (hF.congr fun n ↦ ?_)
  rw [← setIntegral_traceCLM_comp_add_inner_add_mul (u n) (hA n) (hAΛ n) (hb n) (hbβ n) (hc n)
    (hcκ n) hS'.ne]
  exact integral_congr_ae ((ae_restrict_of_ae (heq n)).mono fun x hx ↦ hx.symm)

/-- **Strong solutions pass to weak limits.** Let `1 < p ≤ ∞`. Let
`uₙ → u` weakly in `W^{2,p}(Ω)` and `fₙ → f` weakly in `Lᵖ(Ω)`, and let the coefficients `Aₙ`, `bₙ`,
`cₙ` be measurable, bounded uniformly in `n` and convergent almost everywhere in `Ω` to `A`, `b`,
`c`. If `tr (Aₙ ∘ D²uₙ) + ⟪bₙ, ∇uₙ⟫ + cₙ uₙ = fₙ` almost everywhere in `Ω` for every `n`, then
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere in `Ω`. -/
theorem ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_toWeakSpace (hp : 1 < p)
    {u : ℕ → Wkp mu Omega p 2} {u₀ : Wkp mu Omega p 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    {A : ℕ → E → E →L[ℝ] E} {A₀ : E → E →L[ℝ] E}
    (hA : ∀ n, AEStronglyMeasurable (A n) (mu.restrict (Omega : Set E))) {Λ : ℝ}
    (hAΛ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖A n x‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ A n x) atTop (𝓝 (A₀ x)))
    {b : ℕ → E → E} {b₀ : E → E}
    (hb : ∀ n, AEStronglyMeasurable (b n) (mu.restrict (Omega : Set E))) {β : ℝ}
    (hbβ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖b n x‖ ≤ β)
    (hblim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    {c : ℕ → E → ℝ} {c₀ : E → ℝ}
    (hc : ∀ n, AEStronglyMeasurable (c n) (mu.restrict (Omega : Set E))) {κ : ℝ}
    (hcκ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), |c n x| ≤ κ)
    (hclim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ c n x) atTop (𝓝 (c₀ x)))
    {f : ℕ → Lp ℝ p (mu.restrict (Omega : Set E))} {f₀ : Lp ℝ p (mu.restrict (Omega : Set E))}
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ _ (f n)) atTop (𝓝 (toWeakSpace ℝ _ f₀)))
    (heq : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E),
      traceCLM ℝ E (A n x ∘L iteratedGradient 1 (u n) x) +
        ⟪b n x, iteratedGradient 0 (lowerOrder 1 (u n)) x⟫_ℝ + c n x * value 2 (u n) x = f n x) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E),
      traceCLM ℝ E (A₀ x ∘L iteratedGradient 1 u₀ x) +
        ⟪b₀ x, iteratedGradient 0 (lowerOrder 1 u₀) x⟫_ℝ + c₀ x * value 2 u₀ x = f₀ x := by
  have hcκ' (n : ℕ) : ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖c n x‖ ≤ κ :=
    (hcκ n).mono fun x hx ↦ by rwa [Real.norm_eq_abs]
  -- The limit coefficient `c` is measurable and satisfies the same bound, and the zero-order term
  -- converges as the other two do.
  obtain ⟨hc₀, hc₀κ⟩ := aestronglyMeasurable_and_ae_norm_le_of_tendsto_ae hc hcκ' hclim
  have hV := (tendsto_toWeakSpace_iteratedGradient_and_value hu).2.2
  refine ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_setIntegral_mul hp hu hA hAΛ hAlim hb hbβ
    hblim hc hcκ' hc₀ hc₀κ (fun S _ hS ↦ ?_) hf heq
  simpa only [ContinuousLinearMap.mul_apply'] using
    ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace
      (ContinuousLinearMap.mul ℝ ℝ) hp hc hcκ' hclim hV hS.ne

/-- **Strong solutions pass to limits with weak-* convergent zero-order coefficients.** Let
`1 < p ≤ ∞`. Let `uₙ → u` weakly in `W^{2,p}(Ω)`, with values `uₙ → u` in norm in `Lᵖ(Ω)`, and
`fₙ → f` weakly in `Lᵖ(Ω)`. Let `Aₙ`, `bₙ` be measurable, bounded uniformly in `n` and convergent
almost everywhere in `Ω` to `A`, `b`, and let `cₙ` be measurable with `|cₙ| ≤ κ` and converge
weak-* in `L^∞(Ω)` to a measurable `c` with `|c| ≤ κ`: `∫ cₙ ψ → ∫ c ψ` for every `ψ ∈ L¹(Ω)`. If
`tr (Aₙ ∘ D²uₙ) + ⟪bₙ, ∇uₙ⟫ + cₙ uₙ = fₙ` almost everywhere in `Ω` for every `n`, then
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere in `Ω`. -/
theorem ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_toWeakSpace_of_tendsto_value
    (hp : 1 < p) {u : ℕ → Wkp mu Omega p 2} {u₀ : Wkp mu Omega p 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hval : Tendsto (fun n ↦ value 2 (u n)) atTop (𝓝 (value 2 u₀)))
    {A : ℕ → E → E →L[ℝ] E} {A₀ : E → E →L[ℝ] E}
    (hA : ∀ n, AEStronglyMeasurable (A n) (mu.restrict (Omega : Set E))) {Λ : ℝ}
    (hAΛ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖A n x‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ A n x) atTop (𝓝 (A₀ x)))
    {b : ℕ → E → E} {b₀ : E → E}
    (hb : ∀ n, AEStronglyMeasurable (b n) (mu.restrict (Omega : Set E))) {β : ℝ}
    (hbβ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖b n x‖ ≤ β)
    (hblim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    {c : ℕ → E → ℝ} {c₀ : E → ℝ}
    (hc : ∀ n, AEStronglyMeasurable (c n) (mu.restrict (Omega : Set E))) {κ : ℝ}
    (hcκ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), |c n x| ≤ κ)
    (hc₀ : AEStronglyMeasurable c₀ (mu.restrict (Omega : Set E)))
    (hc₀κ : ∀ᵐ x ∂mu.restrict (Omega : Set E), |c₀ x| ≤ κ)
    (hclim : ∀ ψ : Lp ℝ 1 (mu.restrict (Omega : Set E)),
      Tendsto (fun n ↦ ∫ x, c n x * ψ x ∂mu.restrict (Omega : Set E)) atTop
        (𝓝 (∫ x, c₀ x * ψ x ∂mu.restrict (Omega : Set E))))
    {f : ℕ → Lp ℝ p (mu.restrict (Omega : Set E))} {f₀ : Lp ℝ p (mu.restrict (Omega : Set E))}
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ _ (f n)) atTop (𝓝 (toWeakSpace ℝ _ f₀)))
    (heq : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E),
      traceCLM ℝ E (A n x ∘L iteratedGradient 1 (u n) x) +
        ⟪b n x, iteratedGradient 0 (lowerOrder 1 (u n)) x⟫_ℝ + c n x * value 2 (u n) x = f n x) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E),
      traceCLM ℝ E (A₀ x ∘L iteratedGradient 1 u₀ x) +
        ⟪b₀ x, iteratedGradient 0 (lowerOrder 1 u₀) x⟫_ℝ + c₀ x * value 2 u₀ x = f₀ x := by
  have hnorm {d : E → ℝ} (hd : ∀ᵐ x ∂mu.restrict (Omega : Set E), |d x| ≤ κ) :
      ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖d x‖ ≤ κ :=
    hd.mono fun x hx ↦ by rwa [Real.norm_eq_abs]
  -- The zero-order term converges since `cₙ → c` weak-* and the values converge in norm.
  refine ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_setIntegral_mul hp hu hA hAΛ hAlim hb hbβ
    hblim hc (fun n ↦ hnorm (hcκ n)) hc₀ (hnorm hc₀κ) (fun S hS hS' ↦ ?_) hf heq
  exact Lp.tendsto_setIntegral_mul_of_tendsto_eLpNorm_sub (p := ∞) (q := 1)
    (C := κ.toNNReal) (fun n ↦ by
      rw [eLpNorm_exponent_top (hc n)]
      refine eLpNormEssSup_le_of_ae_nnNorm_bound ((hnorm (hcκ n)).mono fun x hx ↦ ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hx.trans κ.le_coe_toNNReal) hclim hp.le (fun n ↦ Lp.memLp _)
    (Lp.memLp _) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hval) hS hS'.ne

/-- **Weak limits keep zero boundary values.** If `uₙ → u` weakly in `W^{2,p}(Ω)` and
`uₙ ∈ W^{1,p}_0(Ω)` for every `n`, then `u ∈ W^{1,p}_0(Ω)`: the space `W^{1,p}_0(Ω)` is closed and
convex, hence weakly closed. -/
theorem firstOrder_mem_w1p0Submodule_of_tendsto_toWeakSpace {u : ℕ → Wkp mu Omega p 2}
    {u₀ : Wkp mu Omega p 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hu0 : ∀ n, firstOrder 1 (u n) ∈ w1p0Submodule mu Omega p) :
    firstOrder 1 u₀ ∈ w1p0Submodule mu Omega p := by
  have hclosed := (w1p0Submodule mu Omega p).convex.isClosed_toWeakSpace_image ℝ
    (w1p0Submodule mu Omega p).isClosed
  -- The first-order parts converge weakly to that of `u₀`.
  have hW := (firstOrderL (mu := mu) (Omega := Omega) (p := p) 1).tendsto_toWeakSpace_comp hu
  obtain ⟨w, hw, hweq⟩ := hclosed.mem_of_tendsto hW
    (Eventually.of_forall fun n ↦ ⟨_, hu0 n, (congrArg _ (firstOrderL_apply 1 _)).symm⟩)
  rwa [(toWeakSpace ℝ _).injective hweq, firstOrderL_apply] at hw

/-- **Bounded sequences of strong solutions of the Dirichlet problem have convergent
subsequences.** Let `1 < p < ∞`. Let `uₙ ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`
be bounded in `W^{2,p}(Ω)` and solve `tr (Aₙ ∘ D²uₙ) + ⟪bₙ, ∇uₙ⟫ + cₙ uₙ = fₙ` almost everywhere in
`Ω`, where `fₙ → f` weakly in `Lᵖ(Ω)` and the coefficients `Aₙ`, `bₙ`, `cₙ` are measurable, bounded
uniformly in `n` and convergent almost everywhere in `Ω` to `A`, `b`, `c`. Then a subsequence of
`uₙ` converges weakly in `W^{2,p}(Ω)` to some `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere in `Ω`. -/
theorem exists_subseq_tendsto_toWeakSpace_and_firstOrder_mem_w1p0Submodule_and_ae_eq (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : ℕ → Wkp mu Omega p 2} (hbdd : IsBounded (range u))
    (hu0 : ∀ n, firstOrder 1 (u n) ∈ w1p0Submodule mu Omega p)
    {A : ℕ → E → E →L[ℝ] E} {A₀ : E → E →L[ℝ] E}
    (hA : ∀ n, AEStronglyMeasurable (A n) (mu.restrict (Omega : Set E))) {Λ : ℝ}
    (hAΛ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖A n x‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ A n x) atTop (𝓝 (A₀ x)))
    {b : ℕ → E → E} {b₀ : E → E}
    (hb : ∀ n, AEStronglyMeasurable (b n) (mu.restrict (Omega : Set E))) {β : ℝ}
    (hbβ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), ‖b n x‖ ≤ β)
    (hblim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ b n x) atTop (𝓝 (b₀ x)))
    {c : ℕ → E → ℝ} {c₀ : E → ℝ}
    (hc : ∀ n, AEStronglyMeasurable (c n) (mu.restrict (Omega : Set E))) {κ : ℝ}
    (hcκ : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E), |c n x| ≤ κ)
    (hclim : ∀ᵐ x ∂mu.restrict (Omega : Set E), Tendsto (fun n ↦ c n x) atTop (𝓝 (c₀ x)))
    {f : ℕ → Lp ℝ p (mu.restrict (Omega : Set E))} {f₀ : Lp ℝ p (mu.restrict (Omega : Set E))}
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ _ (f n)) atTop (𝓝 (toWeakSpace ℝ _ f₀)))
    (heq : ∀ n, ∀ᵐ x ∂mu.restrict (Omega : Set E),
      traceCLM ℝ E (A n x ∘L iteratedGradient 1 (u n) x) +
        ⟪b n x, iteratedGradient 0 (lowerOrder 1 (u n)) x⟫_ℝ + c n x * value 2 (u n) x = f n x) :
    ∃ u₀ : Wkp mu Omega p 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (u (φ n))) atTop (𝓝 (toWeakSpace ℝ _ u₀)) ∧
      firstOrder 1 u₀ ∈ w1p0Submodule mu Omega p ∧
      ∀ᵐ x ∂mu.restrict (Omega : Set E),
        traceCLM ℝ E (A₀ x ∘L iteratedGradient 1 u₀ x) +
          ⟪b₀ x, iteratedGradient 0 (lowerOrder 1 u₀) x⟫_ℝ + c₀ x * value 2 u₀ x = f₀ x := by
  -- `W^{2,p}(Ω)` is reflexive, so a subsequence converges weakly.
  obtain ⟨u₀, φ, hφ, hlim⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (Wkp.surjective_inclusionInDoubleDual hp hp_top 2) hbdd
  have hφt := hφ.tendsto_atTop
  -- `W^{1,p}_0(Ω)` is weakly closed, and the limit equation holds along the subsequence.
  exact ⟨u₀, φ, hφ, hlim, firstOrder_mem_w1p0Submodule_of_tendsto_toWeakSpace hlim fun n ↦
    hu0 (φ n), ae_traceCLM_comp_add_inner_add_mul_eq_of_tendsto_toWeakSpace hp hlim
    (fun n ↦ hA (φ n)) (fun n ↦ hAΛ (φ n)) (hAlim.mono fun _ h ↦ h.comp hφt) (fun n ↦ hb (φ n))
    (fun n ↦ hbβ (φ n)) (hblim.mono fun _ h ↦ h.comp hφt) (fun n ↦ hc (φ n)) (fun n ↦ hcκ (φ n))
    (hclim.mono fun _ h ↦ h.comp hφt) (hf.comp hφt) fun n ↦ heq (φ n)⟩

end TauCeti.PDE
