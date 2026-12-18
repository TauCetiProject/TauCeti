/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv

/-!
# Weak derivatives and tempered distributions

For an `Lᵖ` function and an `L^q` candidate derivative, with `1 ≤ p, q ≤ ∞`, the weak
directional derivative identity on the whole space is equivalent to equality of their tempered
distributions after differentiation. The
weak derivative is tested against real compactly supported functions; the tempered derivative
is tested against complex Schwartz functions. Both notions therefore give the same derivative,
without a smoothness or compact-support assumption on the `Lᵖ` functions.

This is the derivative bridge between domain Sobolev spaces and the Fourier description of
whole-space Sobolev spaces. The measure may be any locally finite measure of temperate growth;
the forward implication only requires temperate growth.

A weak derivative bounded almost everywhere gives `L^∞` tempered directional derivatives
(`TauCeti.HasWeakFDerivOn.exists_ae_eq_apply_and_lineDerivOp_eq`).

The same holds for iterated derivatives along any directions `v : Fin n → E`
(`TauCeti.hasWeakIteratedLineDerivOn_iff_iteratedLineDerivOp_toTemperedDistribution_eq`): the
iterated weak derivative of an `Lᵖ` function, when it lies in `L^q`, is its iterated tempered
derivative, and no intermediate derivative needs to exist.

## References

* L. C. Evans, *Partial Differential Equations*, Section 5.2 (weak derivatives).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Section 7.1.

The formalization uses Mathlib's `MeasureTheory.Lp.toTemperedDistribution` and the real-test
extensionality theorem `TemperedDistribution.ext_real`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal SchwartzMap LineDeriv ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {μ : Measure E} [μ.HasTemperateGrowth] {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Differentiating an `Lᵖ` function as a tempered distribution gives its weak directional
derivative whenever that derivative is represented by an `L^q` function, `q ≥ 1`. -/
theorem HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq
    {u : Lp F p μ} {u' : Lp F q μ} {v : E} (h : HasWeakLineDerivOn μ ⊤ u u' v) :
    ∂_{v} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution u' := by
  apply TemperedDistribution.ext_real
  intro φ hφ
  have hweak := (hasWeakLineDerivOn_iff h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv).1 h φ (φ.smooth ⊤) hφ (by simp)
  have hderiv : ∀ x, ∂_{v} (φ.postcompCLM Complex.ofRealCLM) x =
      Complex.ofReal (lineDeriv ℝ (φ : E → ℝ) x v) := by
    intro x
    simp only [SchwartzMap.lineDerivOp_postcompCLM, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, SchwartzMap.lineDerivOp_apply]
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    neg_apply, hderiv, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    neg_smul, integral_neg, Complex.coe_smul]
  exact neg_eq_iff_eq_neg.mpr hweak

/-- If `u ∈ Lᵖ` has weak derivative `U ∈ L^q` on the whole space, then for every real-linear map
`L` into a complex space the tempered derivative of `L ∘ u` in the direction `v` is the function
`x ↦ L (U x v)`. For `L` a coordinate functional this computes the derivatives of the components
of a real vector field. -/
theorem HasWeakFDerivOn.lineDerivOp_toTemperedDistribution_compLp_eq {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {u : Lp G p μ} {U : E → E →L[ℝ] G}
    (hU : HasWeakFDerivOn μ ⊤ u U) (hUq : MemLp U q μ) (L : G →L[ℝ] F) (v : E) :
    ∂_{v} (Lp.toTemperedDistribution (L.compLp u)) =
      Lp.toTemperedDistribution ((L ∘L ContinuousLinearMap.apply ℝ G v).compLp (hUq.toLp U)) := by
  refine HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq ?_
  refine (((hU.hasWeakLineDerivOn v).clm_comp L).congr_ae
    (ae_restrict_of_ae (L.coeFn_compLp' u).symm)).congr_ae_deriv (ae_restrict_of_ae ?_)
  filter_upwards [(L ∘L ContinuousLinearMap.apply ℝ G v).coeFn_compLp (hUq.toLp U),
    hUq.coeFn_toLp] with x hx hx'
  rw [hx, hx', ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

/-- If `v ∈ Lᵖ` has a weak derivative `V` bounded by `L` almost everywhere, then for every
direction `e` the function `x ↦ V x e` is an `L^∞` function of norm at most `L ‖e‖`, and it is the
tempered derivative of `v` along `e`. -/
theorem HasWeakFDerivOn.exists_ae_eq_apply_and_lineDerivOp_eq {v : E → F} {V : E → E →L[ℝ] F}
    {L : ℝ≥0} (hV : HasWeakFDerivOn μ ⊤ v V) (hv : MemLp v p μ) (hL : ∀ᵐ x ∂μ, ‖V x‖ ≤ L)
    (e : E) :
    ∃ g : Lp F ∞ μ, g =ᵐ[μ] (fun x ↦ V x e) ∧ ‖g‖ ≤ L * ‖e‖ ∧
      ∂_{e} (Lp.toTemperedDistribution (hv.toLp v)) = Lp.toTemperedDistribution g := by
  have hVm : AEStronglyMeasurable V μ := by
    simpa using hV.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ‖V x e‖ ≤ L * ‖e‖ := hL.mono fun x hx ↦
    ((V x).le_opNorm e).trans (by gcongr)
  have hVe : MemLp (fun x ↦ V x e) ∞ μ :=
    memLp_top_of_bound ((ContinuousLinearMap.apply ℝ F e).continuous.comp_aestronglyMeasurable hVm)
      _ hbound
  refine ⟨hVe.toLp _, hVe.coeFn_toLp, Lp.norm_le_of_ae_bound_top (by positivity) ?_, ?_⟩
  · filter_upwards [hVe.coeFn_toLp, hbound] with x h₁ h₂
    rwa [h₁]
  · exact HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq
      (((hV.hasWeakLineDerivOn e).congr_ae (ae_restrict_of_ae hv.coeFn_toLp.symm)).congr_ae_deriv
        (ae_restrict_of_ae hVe.coeFn_toLp.symm))

omit [FiniteDimensional ℝ E] in
/-- An iterated tempered derivative of an `Lᵖ` function, evaluated on a real Schwartz function,
is the integral of the reversed iterated derivative of the test function against the function,
with sign `(-1)ⁿ`. -/
private theorem iteratedLineDerivOp_toTemperedDistribution_apply_postcompCLM {n : ℕ}
    (u : Lp F p μ) (v : Fin n → E) (φ : 𝓢(E, ℝ)) :
    ∂^{v} (Lp.toTemperedDistribution u) (φ.postcompCLM Complex.ofRealCLM) =
      (-1 : ℝ) ^ n • ∫ x, (∂^{v ∘ Fin.rev} φ) x • u x ∂μ := by
  rw [TemperedDistribution.iteratedLineDerivOp_apply_apply,
    SchwartzMap.iteratedLineDerivOp_postcompCLM]
  simp only [Lp.toTemperedDistribution_apply, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, Complex.coe_smul]
  rw [← Complex.coe_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- **Iterated weak derivatives are iterated tempered derivatives.** Differentiating an `Lᵖ`
function as a tempered distribution along the directions `v : Fin n → E` gives its iterated weak
derivative along `v`, whenever that derivative is represented by an `L^q` function, `q ≥ 1`. No
intermediate derivative is assumed to exist. -/
theorem HasWeakIteratedLineDerivOn.iteratedLineDerivOp_toTemperedDistribution_eq {n : ℕ}
    {u : Lp F p μ} {u' : Lp F q μ} {v : Fin n → E} (h : HasWeakIteratedLineDerivOn μ ⊤ u u' v) :
    ∂^{v} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution u' := by
  have hS := (hasWeakIteratedLineDerivOn_top_iff_schwartzMap Fact.out Fact.out (Lp.memLp u)
    (Lp.memLp u')).1 (h.comp_perm Fin.revPerm)
  have hrev : ⇑(Fin.revPerm : Equiv.Perm (Fin n)) = Fin.rev := funext Fin.revPerm_apply
  refine TemperedDistribution.ext_real fun φ _ ↦ ?_
  rw [iteratedLineDerivOp_toTemperedDistribution_apply_postcompCLM, ← hrev, hS φ, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  simp [Lp.toTemperedDistribution_apply]

/-- If the iterated tempered derivative of an `Lᵖ` function along `v : Fin n → E` is represented by
an `L^q` function, possibly with a different exponent, then the latter is its iterated weak
derivative along `v` on the whole space. -/
theorem hasWeakIteratedLineDerivOn_of_iteratedLineDerivOp_toTemperedDistribution_eq {n : ℕ}
    {u : Lp F p μ} {u' : Lp F q μ} {v : Fin n → E}
    (h : ∂^{v} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution u') :
    HasWeakIteratedLineDerivOn μ ⊤ u u' v := by
  have hvrev : v ∘ Fin.revPerm ∘ Fin.revPerm = v := by ext i; simp
  rw [← hvrev, ← Function.comp_assoc]
  refine HasWeakIteratedLineDerivOn.comp_perm ?_ Fin.revPerm
  refine (hasWeakIteratedLineDerivOn_top_iff_schwartzMap Fact.out Fact.out (Lp.memLp u)
    (Lp.memLp u')).2 fun φ ↦ ?_
  have heq := congrArg (fun T : 𝓢'(E, F) ↦ T (φ.postcompCLM Complex.ofRealCLM)) h
  have hu' : ∫ x, φ x • u' x ∂μ =
      Lp.toTemperedDistribution u' (φ.postcompCLM Complex.ofRealCLM) := by
    simp [Lp.toTemperedDistribution_apply]
  have hrev : ⇑(Fin.revPerm : Equiv.Perm (Fin n)) = Fin.rev := funext Fin.revPerm_apply
  rw [hu', ← heq, iteratedLineDerivOp_toTemperedDistribution_apply_postcompCLM, ← hrev, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- For an `Lᵖ` function and an `L^q` candidate derivative, `1 ≤ p, q ≤ ∞`, iterated weak
differentiation along `v : Fin n → E` on the whole space is exactly iterated differentiation of
the associated tempered distributions. -/
theorem hasWeakIteratedLineDerivOn_iff_iteratedLineDerivOp_toTemperedDistribution_eq {n : ℕ}
    (u : Lp F p μ) (u' : Lp F q μ) (v : Fin n → E) :
    HasWeakIteratedLineDerivOn μ ⊤ u u' v ↔
      ∂^{v} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution u' :=
  ⟨HasWeakIteratedLineDerivOn.iteratedLineDerivOp_toTemperedDistribution_eq,
    hasWeakIteratedLineDerivOn_of_iteratedLineDerivOp_toTemperedDistribution_eq⟩

variable [IsLocallyFiniteMeasure μ]

omit [FiniteDimensional ℝ E] in
/-- If the tempered derivative of an `Lᵖ` function is represented by another `Lᵖ` function,
possibly with a different exponent, then the latter is its weak directional derivative on the
whole space. -/
theorem hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq
    {u : Lp F p μ} {u' : Lp F q μ} {v : E}
    (h : ∂_{v} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution u') :
    HasWeakLineDerivOn μ ⊤ u u' v := by
  have hu := (Lp.memLp u).locallyIntegrable Fact.out
  have hu' := (Lp.memLp u').locallyIntegrable Fact.out
  rw [hasWeakLineDerivOn_iff (hu.locallyIntegrableOn _) (hu'.locallyIntegrableOn _)]
  intro φ hφ hφc _
  let ψ : 𝓢(E, ℝ) := hφc.toSchwartzMap hφ
  have hderiv : ∀ x, ∂_{v} (ψ.postcompCLM Complex.ofRealCLM) x =
      Complex.ofReal (lineDeriv ℝ φ x v) := by
    intro x
    simp only [SchwartzMap.lineDerivOp_postcompCLM, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, SchwartzMap.lineDerivOp_apply]
    -- `toSchwartzMap` bundles exactly `φ`, with no change to its values.
    rfl
  have heq := congrArg (fun T : 𝓢'(E, F) => T (ψ.postcompCLM Complex.ofRealCLM)) h
  simp only [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    neg_apply, hderiv, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    neg_smul, integral_neg, Complex.coe_smul] at heq
  exact neg_eq_iff_eq_neg.mp heq

/-- For an `Lᵖ` function and an `L^q` candidate derivative, `1 ≤ p, q ≤ ∞`, weak differentiation
on the whole space is exactly
differentiation of the associated tempered distributions. -/
theorem hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq
    (u : Lp F p μ) (u' : Lp F q μ) (v : E) :
    HasWeakLineDerivOn μ ⊤ u u' v ↔
      ∂_{v} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution u' :=
  ⟨HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq,
    hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq⟩

/-- A real-valued `Lᵖ` function has weak derivative `u'` exactly when the complexified
tempered distributions satisfy the derivative equation. This form applies to real Sobolev
functions using Mathlib's complex Fourier transform. -/
theorem hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
    (u : Lp ℝ p μ) (u' : Lp ℝ q μ) (v : E) :
    HasWeakLineDerivOn μ ⊤ u u' v ↔
      ∂_{v} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) =
        Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u') := by
  rw [← hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq]
  have hu : (Complex.ofRealCLM.compLp u : E → ℂ) =ᵐ[μ.restrict (⊤ : Opens E)]
      fun x => Complex.ofRealCLM (u x) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u] with x hx
    exact hx
  have hu' : (Complex.ofRealCLM.compLp u' : E → ℂ) =ᵐ[μ.restrict (⊤ : Opens E)]
      fun x => Complex.ofRealCLM (u' x) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u'] with x hx
    exact hx
  constructor
  · intro h
    exact ((h.clm_comp Complex.ofRealCLM).congr_ae (by simpa using hu.symm)).congr_ae_deriv
      (by simpa using hu'.symm)
  · intro h
    refine ((h.clm_comp Complex.reCLM).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hu] with x hx
      simp [hx]
    · filter_upwards [hu'] with x hx
      simp [hx]

/-- **Classical derivatives are distributional derivatives.** If a `C¹` function `f` agrees
`μ`-almost everywhere with `u ∈ Lᵖ`, and its classical derivative in the direction `v` agrees
`μ`-almost everywhere with `u' ∈ L^q`, then `∂_v u = u'` as tempered distributions, for any
additive Haar measure `μ`. -/
theorem lineDerivOp_toTemperedDistribution_eq_of_contDiff [μ.IsAddHaarMeasure]
    {f : E → F} (hf : ContDiff ℝ 1 f) {u : Lp F p μ} {u' : Lp F q μ} {v : E}
    (huf : u =ᵐ[μ] f) (hu'f : u' =ᵐ[μ] fun x ↦ fderiv ℝ f x v) :
    ∂_{v} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution u' := by
  have hcont : Continuous fun x ↦ fderiv ℝ f x v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hline : HasWeakLineDerivOn μ ⊤ f (fun x ↦ fderiv ℝ f x v) v :=
    hasWeakLineDerivOn_of_hasLineDerivAt (hf.continuous.locallyIntegrable.locallyIntegrableOn _)
      (hcont.locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ (hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
  have hline' : HasWeakLineDerivOn μ ⊤ u u' v :=
    (hline.congr_ae (by simpa only [Opens.coe_top, Measure.restrict_univ] using huf.symm))
      |>.congr_ae_deriv (by simpa only [Opens.coe_top, Measure.restrict_univ] using hu'f.symm)
  exact (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_eq u u' v).1 hline'

/-- **Classical derivatives are distributional derivatives**, for real functions. If a real `C¹`
function `f` agrees `μ`-almost everywhere with `u ∈ Lᵖ`, and its classical derivative in the
direction `v` agrees `μ`-almost everywhere with `u' ∈ L^q`, then `∂_v u = u'` as complexified
tempered distributions, for any additive Haar measure `μ`. -/
theorem lineDerivOp_toTemperedDistribution_ofReal_eq_of_contDiff [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {u : Lp ℝ p μ} {u' : Lp ℝ q μ} {v : E}
    (huf : u =ᵐ[μ] f) (hu'f : u' =ᵐ[μ] fun x ↦ fderiv ℝ f x v) :
    ∂_{v} (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u') := by
  -- The complexification `x ↦ (f x : ℂ)` is `C¹`, with derivative `x ↦ (Df(x) v : ℂ)`.
  refine lineDerivOp_toTemperedDistribution_eq_of_contDiff
    (Complex.ofRealCLM.contDiff.comp hf) ?_ ?_
  · filter_upwards [Complex.ofRealCLM.coeFn_compLp u, huf] with x hx hux
    rw [hx, hux, Function.comp_apply]
  · filter_upwards [Complex.ofRealCLM.coeFn_compLp u', hu'f] with x hx hux
    rw [hx, hux, fderiv_comp x Complex.ofRealCLM.differentiableAt
      (hf.differentiable one_ne_zero x), ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply]

end TauCeti
