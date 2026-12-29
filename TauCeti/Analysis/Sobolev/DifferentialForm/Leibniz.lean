/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.WeakExtDeriv
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import TauCeti.Analysis.Sobolev.DifferentialForm.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The Leibniz rule for weak exterior derivatives

If `w` is a weak exterior derivative of a locally integrable `k`-form `u` on an open set `Ω`
(`TauCeti.HasWeakExtDerivOn`) and `φ` is a `j`-form smooth on `Ω`, then `φ ∧ u` has the weak
exterior derivative

`d(φ ∧ u) = dφ ∧ u + (-1) ^ j • φ ∧ du`,

with Tau Ceti's real wedge `ContinuousAlternatingMap.wedge`, normalized by `1 / (j! k!)`. This is
the weak form of the classical rule `TauCeti.extDeriv_pairedWedge`. No regularity of `u` beyond the
existence of its weak exterior derivative is used, and nothing about `Ω` beyond openness, so no
boundary term appears. The factor `φ` need not be bounded: on `Ω` it is continuous, which keeps
every product locally integrable.

Multiplying by a smooth cutoff is how statements about Sobolev spaces of differential forms are
localized: it is the first step of approximation by smooth forms and of partitions of unity. The
scalar case `d(f u) = df ∧ u + f du` is stated separately, as
`TauCeti.HasWeakExtDerivOn.contDiffOn_smul`, since a `0`-form wedge a `k`-form has degree
`0 + k`, which is not `k` by definition.

The term `dφ ∧ u` is written as the alternation of `a ↦ Dφ(a) ∧ u`, and in the scalar case of
`a ↦ Df(a) • u`. In this form it lands in degree `j + k + 1` without reindexing;
`ContinuousAlternatingMap.alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply` and
`ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_wedge` evaluate it as the
wedge of `dφ`, respectively `df`, with `u`, up to `Fin.cast`.

## Main declarations

* `TauCeti.HasWeakExtDerivOn.contDiffOn_smul`: the Leibniz rule with a scalar factor smooth on
  `Ω`, `d(f u) = df ∧ u + f du`.
* `TauCeti.HasWeakExtDerivOn.const_wedge`: wedging with a constant `j`-form `α` gives
  `d(α ∧ u) = (-1) ^ j • α ∧ du`.
* `TauCeti.HasWeakExtDerivOn.contDiffOn_wedge`: the Leibniz rule with a `j`-form smooth on `Ω`.

## Implementation notes

The scalar rule tests `u` against the test functions `f χ` and `(∂ᵥ f) χ`, as in the proof of
`TauCeti.HasWeakFDerivOn.contDiffOn_smul`. The constant-form rule tests all coefficients at once:
tested against `χ`, the form `w` is minus the integral of the alternation of `Dχ ⊗ u`, and
alternating commutes with wedging by `α` up to the sign `(-1) ^ j`
(`ContinuousAlternatingMap.alternatizeUncurryFin_pairedWedgeCLM_comp_apply`). The general rule
expands `φ` in a basis `(bᵢ)` of `j`-forms, `φ ∧ u = ∑ᵢ φᵢ • (bᵢ ∧ u)`, and combines the two.

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.3, Theorem 1(iv), for the scalar product
  rule for weak derivatives.
* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §2, for the weak exterior derivative.
-/

public section

noncomputable section

open LineDeriv MeasureTheory TopologicalSpace ContinuousAlternatingMap
open scoped Distributions ContDiff

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V}
  {Ω : Opens V} {k : ℕ} {u : V → Covector V k} {w : V → Covector V (k + 1)}

/-! ### A scalar factor -/

/-- Alternating `a ↦ Df(a) • u` for a `C¹` function `f` and a locally integrable form `u`
gives a locally integrable form. -/
private theorem locallyIntegrableOn_alternatizeUncurryFin_fderiv_smulRight {f : V → ℝ}
    (hf : ContinuousOn (fderiv ℝ f) Ω) (hu : LocallyIntegrableOn u Ω μ) :
    LocallyIntegrableOn (fun x ↦ Covector.toCovector
      (alternatizeUncurryFin ((fderiv ℝ f x).smulRight (u x).ofCovector))) Ω μ := by
  -- Cache the operator-space instances to keep typeclass synthesis shallow.
  let : NormedAddCommGroup (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := inferInstance
  have h := hu.covector_ofCovector.continuousOn_clm_apply (𝕜 := ℝ) Ω.isOpen.isLocallyClosed
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ V (V [⋀^Fin k]→L[ℝ] ℝ)).continuous.comp_continuousOn
      hf)
  simpa [Function.comp_def] using ((Covector.ofCovectorL V (k + 1)).symm.toContinuousLinearMap.comp
    (alternatizeUncurryFinCLM ℝ V ℝ)).locallyIntegrableOn_comp h

/-- **The Leibniz rule for the weak exterior derivative with a scalar factor.** If `w` is a weak
exterior derivative of `u` on `Ω` and `f` is smooth on `Ω`, then `f • u` has the weak exterior
derivative `df ∧ u + f • w`, where `df ∧ u` is the alternation of `a ↦ Df(a) • u`
(`ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_wedge`). -/
theorem HasWeakExtDerivOn.contDiffOn_smul {f : V → ℝ} (h : HasWeakExtDerivOn μ Ω u w)
    (hf : ContDiffOn ℝ ∞ f Ω) :
    HasWeakExtDerivOn μ Ω (fun x ↦ f x • u x) (fun x ↦ f x • w x +
      Covector.toCovector (alternatizeUncurryFin ((fderiv ℝ f x).smulRight (u x).ofCovector))) := by
  refine hasWeakExtDerivOn_iff_testFunction.mpr
    ⟨h.locallyIntegrableOn.continuousOn_smul_of_isOpen Ω.isOpen hf.continuousOn,
      (h.locallyIntegrableOn_deriv.continuousOn_smul_of_isOpen Ω.isOpen hf.continuousOn).add
        (locallyIntegrableOn_alternatizeUncurryFin_fderiv_smulRight
          (hf.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)) h.locallyIntegrableOn),
      fun χ v ↦ ?_⟩
  -- Test `u` against `f χ` and `(∂_{v i} f) χ`, which are test functions on `Ω`.
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hf χ
  choose Ψ hΨ using fun i : Fin (k + 1) ↦ TestFunction.exists_coe_eq_smul_of_contDiffOn
    ((hf.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply (contDiffOn_const (c := v i))) χ
  have hu (r : Fin k → V) := h.locallyIntegrableOn.covector_coefficient r
  -- The classical product rule `∂(f χ) = f ∂χ + (∂f) χ` moves the derivative off `f`.
  have hi (i : Fin (k + 1)) :
      ∫ x, lineDeriv ℝ (χ : V → ℝ) x (v i) • (f x • u x).ofCovector (i.removeNth v) ∂μ =
        ∫ x, lineDeriv ℝ (Φ : V → ℝ) x (v i) • (u x).ofCovector (i.removeNth v) ∂μ -
          ∫ x, (Ψ i : V → ℝ) x • (u x).ofCovector (i.removeNth v) ∂μ := by
    rw [← integral_sub (h.integrable_lineDeriv_testFunction Φ v i)
      ((Ψ i).integrable_smul (hu _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hΦ, hΨ, TestFunction.lineDeriv_fun_smul_of_differentiableOn
      (hf.differentiableOn (by simp)) χ le_top x (v i)]
    simp only [Covector.ofCovector_smul, smul_apply, smul_eq_mul]
    ring
  have hsum (x : V) : χ x • (f x • w x + Covector.toCovector
      (alternatizeUncurryFin ((fderiv ℝ f x).smulRight (u x).ofCovector))).ofCovector v =
      Φ x • (w x).ofCovector v + ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
        ((Ψ i : V → ℝ) x • (u x).ofCovector (i.removeNth v)) := by
    simp only [Covector.ofCovector_add, Covector.ofCovector_smul, add_apply, smul_apply,
      alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply, hΦ, hΨ, smul_eq_mul,
      ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hI (i : Fin (k + 1)) : Integrable (fun x ↦ (-1 : ℝ) ^ (i : ℕ) •
      ((Ψ i : V → ℝ) x • (u x).ofCovector (i.removeNth v))) μ :=
    ((Ψ i).integrable_smul (hu (i.removeNth v))).smul ((-1 : ℝ) ^ (i : ℕ))
  simp_rw [hsum]
  rw [integral_add (h.integrable_testFunction Φ v) (integrable_finsetSum _ fun i _ ↦ hI i),
    integral_finsetSum _ fun i _ ↦ hI i, h.integral_testFunction Φ v]
  simp_rw [integral_smul, hi, smul_sub, Finset.sum_sub_distrib]
  abel

/-! ### A constant form -/

omit [FiniteDimensional ℝ V] in
/-- Alternating `a ↦ Dχ(a) • g` for a test function `χ` on `Ω` and a field `g` of alternating
forms locally integrable on `Ω` gives an integrable field. -/
private theorem integrable_alternatizeUncurryFin_fderiv_smulRight (χ : 𝓓(Ω, ℝ)) {m : ℕ}
    {g : V → V [⋀^Fin m]→L[ℝ] ℝ} (hg : LocallyIntegrableOn g Ω μ) :
    Integrable (fun x ↦ alternatizeUncurryFin ((fderiv ℝ (χ : V → ℝ) x).smulRight (g x))) μ := by
  -- Cache the operator-space instances to keep typeclass synthesis shallow.
  let : NormedAddCommGroup (V →L[ℝ] V [⋀^Fin m]→L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V [⋀^Fin m]→L[ℝ] ℝ) := inferInstance
  have hA : Integrable (fun x ↦ (fderiv ℝ (χ : V → ℝ) x).smulRight (g x)) μ := by
    simpa [TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (k := 0) χ (by simp)] using
      (TestFunction.fderivCLM ℝ ⊤ 0 χ).integrable_bilin (𝕜 := ℝ)
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V (V [⋀^Fin m]→L[ℝ] ℝ)) hg
  exact (alternatizeUncurryFinCLM ℝ V ℝ).integrable_comp hA

/-- The testing identity of a weak exterior derivative, for all coefficients at once: tested
against `χ`, the form `w` is minus the integral of the alternation of `a ↦ Dχ(a) • u`. -/
private theorem HasWeakExtDerivOn.integral_smul_ofCovector (h : HasWeakExtDerivOn μ Ω u w)
    (χ : 𝓓(Ω, ℝ)) :
    ∫ x, χ x • (w x).ofCovector ∂μ =
      -∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : V → ℝ) x).smulRight (u x).ofCovector) ∂μ := by
  have hev {m : ℕ} {g : V → V [⋀^Fin m]→L[ℝ] ℝ} (hg : Integrable g μ) (r : Fin m → V) :
      (∫ x, g x ∂μ) r = ∫ x, g x r ∂μ :=
    ((ContinuousAlternatingMap.apply ℝ V ℝ r).integral_comp_comm hg).symm
  ext v
  rw [neg_apply, hev (χ.integrable_smul h.locallyIntegrableOn_deriv.covector_ofCovector),
    hev (integrable_alternatizeUncurryFin_fderiv_smulRight χ
      h.locallyIntegrableOn.covector_ofCovector)]
  simp only [smul_apply, alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← (χ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
  have hI (i : Fin (k + 1)) : Integrable (fun x ↦ (-1 : ℝ) ^ (i : ℕ) •
      (lineDeriv ℝ (χ : V → ℝ) x (v i) • (u x).ofCovector (i.removeNth v))) μ :=
    (h.integrable_lineDeriv_testFunction χ v i).smul ((-1 : ℝ) ^ (i : ℕ))
  rw [h.integral_testFunction χ v, integral_finsetSum _ fun i _ ↦ hI i]
  simp_rw [integral_smul]

omit [OpensMeasurableSpace V] in
/-- Wedging a locally integrable form field with a constant form keeps it locally integrable. -/
private theorem locallyIntegrableOn_wedge_left {j m : ℕ} (α : V [⋀^Fin j]→L[ℝ] ℝ)
    {f : V → Covector V m} (hf : LocallyIntegrableOn f Ω μ) :
    LocallyIntegrableOn (fun x ↦ Covector.toCovector (wedge α (f x).ofCovector)) Ω μ := by
  simpa [Function.comp_def, wedge_def] using
    ((Covector.ofCovectorL V (j + m)).symm.toContinuousLinearMap.comp
      (pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ) α)).locallyIntegrableOn_comp
      hf.covector_ofCovector

/-- **The weak exterior derivative of the wedge with a constant form.** If `w` is a weak exterior
derivative of `u` on `Ω`, then `(-1) ^ j • α ∧ w` is a weak exterior derivative of `α ∧ u` for
every constant `j`-form `α`. The degree `j + (k + 1)` of `α ∧ w` is `j + k + 1` by the definition
of addition of natural numbers. -/
theorem HasWeakExtDerivOn.const_wedge {j : ℕ} (h : HasWeakExtDerivOn μ Ω u w)
    (α : V [⋀^Fin j]→L[ℝ] ℝ) :
    HasWeakExtDerivOn μ Ω (fun x ↦ Covector.toCovector (wedge α (u x).ofCovector))
      (fun x ↦ (-1 : ℝ) ^ j • Covector.toCovector (wedge α (w x).ofCovector)) := by
  have hu := locallyIntegrableOn_wedge_left α h.locallyIntegrableOn
  refine hasWeakExtDerivOn_iff_testFunction.mpr ⟨hu,
    (locallyIntegrableOn_wedge_left α h.locallyIntegrableOn_deriv).smul ((-1 : ℝ) ^ j),
    fun χ v ↦ ?_⟩
  let A x := (fderiv ℝ (χ : V → ℝ) x).smulRight (u x).ofCovector
  have hA : Integrable (fun x ↦ alternatizeUncurryFin (A x)) μ :=
    integrable_alternatizeUncurryFin_fderiv_smulRight χ h.locallyIntegrableOn.covector_ofCovector
  -- The coefficient of `α ∧ ·` at `v`, as a continuous linear functional.
  let T := (ContinuousAlternatingMap.apply ℝ V ℝ v).comp
    (pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ) α (l := k + 1))
  have hsign : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  -- Pointwise, alternating `a ↦ Dχ(a) • (α ∧ u)` is `(-1) ^ j` times `α` wedged with the
  -- alternation of `a ↦ Dχ(a) • u`.
  have hpt (x : V) : (-1 : ℝ) ^ j • T (alternatizeUncurryFin (A x)) =
      ∑ i : Fin (j + k + 1), (-1 : ℝ) ^ (i : ℕ) • (lineDeriv ℝ (χ : V → ℝ) x (v i) •
        (Covector.toCovector (wedge α (u x).ofCovector)).ofCovector (i.removeNth v)) := by
    have key := alternatizeUncurryFin_pairedWedgeCLM_comp_apply (ContinuousLinearMap.mul ℝ ℝ) α
      (A x) v
    have hcast : v ∘ Fin.cast (show j + (k + 1) = j + k + 1 by omega) = v :=
      funext fun i ↦ by simp
    rw [hcast] at key
    have hT : T (alternatizeUncurryFin (A x)) = (-1 : ℝ) ^ j •
        alternatizeUncurryFin ((pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ) α).comp (A x)) v := by
      rw [key, smul_smul, hsign, one_smul]
      simp [T]
    rw [hT, smul_smul, hsign, one_smul, alternatizeUncurryFin_apply]
    simp [A, wedge_def, ← Int.cast_smul_eq_zsmul ℝ,
      (χ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
  have hI (i : Fin (j + k + 1)) : Integrable (fun x ↦ (-1 : ℝ) ^ (i : ℕ) •
      (lineDeriv ℝ (χ : V → ℝ) x (v i) •
        (Covector.toCovector (wedge α (u x).ofCovector)).ofCovector (i.removeNth v))) μ :=
    (integrable_lineDeriv_smul_of_locallyIntegrableOn (hu.covector_coefficient (i.removeNth v))
      χ (v i)).smul ((-1 : ℝ) ^ (i : ℕ))
  have hL : ∫ x, χ x • ((-1 : ℝ) ^ j •
      Covector.toCovector (wedge α (w x).ofCovector)).ofCovector v ∂μ =
        (-1 : ℝ) ^ j • T (∫ x, χ x • (w x).ofCovector ∂μ) := by
    rw [← T.integral_comp_comm (χ.integrable_smul h.locallyIntegrableOn_deriv.covector_ofCovector),
      ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Covector.ofCovector_smul, smul_apply, T, ContinuousLinearMap.comp_apply, map_smul,
      apply_apply, pairedWedgeCLM_apply, wedge_def]
    exact smul_comm _ _ _
  rw [hL, h.integral_smul_ofCovector χ, map_neg, ← T.integral_comp_comm hA, smul_neg,
    ← integral_smul]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ hI i]
  simp_rw [integral_smul]

/-! ### A smooth form -/

/-- **The Leibniz rule for the weak exterior derivative.** If `w` is a weak exterior derivative of
`u` on `Ω` and the `j`-form `φ` is smooth on `Ω`, then `φ ∧ u` has the weak exterior derivative
`dφ ∧ u + (-1) ^ j • φ ∧ w`. Here `dφ ∧ u` is the alternation of `a ↦ Dφ(a) ∧ u`, which is
`(extDeriv φ x ∧ u x) (v ∘ Fin.cast _)` at `x` and `v`
(`ContinuousAlternatingMap.alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply`). -/
theorem HasWeakExtDerivOn.contDiffOn_wedge {j : ℕ} {φ : V → V [⋀^Fin j]→L[ℝ] ℝ}
    (h : HasWeakExtDerivOn μ Ω u w) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    HasWeakExtDerivOn μ Ω (fun x ↦ Covector.toCovector (wedge (φ x) (u x).ofCovector))
      (fun x ↦ Covector.toCovector (alternatizeUncurryFin
          (((pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ)).flip (u x).ofCovector).comp
            (fderiv ℝ φ x)) +
        (-1 : ℝ) ^ j • wedge (φ x) (w x).ofCovector)) := by
  -- Expand `φ` in a basis `(bᵢ)` of `j`-forms with smooth coordinates `cᵢ ∘ φ`: then
  -- `φ ∧ u = ∑ᵢ (cᵢ ∘ φ) • (bᵢ ∧ u)`, and each summand is handled by the constant-form rule and
  -- the scalar rule.
  have : FiniteDimensional ℝ (V [⋀^Fin j]→L[ℝ] ℝ) := (Covector.ofCovectorₗ V j).finiteDimensional
  let b := Module.finBasis ℝ (V [⋀^Fin j]→L[ℝ] ℝ)
  let c : Fin (Module.finrank ℝ (V [⋀^Fin j]→L[ℝ] ℝ)) → (V [⋀^Fin j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  have hrepr (β : V [⋀^Fin j]→L[ℝ] ℝ) : ∑ i, c i β • b i = β := by
    simp [c, Module.Basis.coord_apply]
  have hsum := HasWeakExtDerivOn.sum (μ := μ) (Ω := Ω) Finset.univ fun i _ ↦
    (h.const_wedge (b i)).contDiffOn_smul ((c i).contDiff.comp_contDiffOn hφ)
  have hof {m : ℕ} (f : Fin (Module.finrank ℝ (V [⋀^Fin j]→L[ℝ] ℝ)) → Covector V m) :
      (∑ i, f i).ofCovector = ∑ i, (f i).ofCovector := by
    rw [← Covector.ofCovectorₗ_apply, _root_.map_sum]
    simp
  refine (hsum.congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv ?_
  · apply Covector.ext
    conv_rhs => rw [← hrepr (φ x)]
    simp [hof, wedge_sum_left, wedge_smul_left]
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hfd (i) : fderiv ℝ (c i ∘ φ) x = (c i).comp (fderiv ℝ φ x) := by
      rw [fderiv_comp x (c i).differentiableAt
        ((hφ.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds hx)),
        ContinuousLinearMap.fderiv]
    apply Covector.ext
    simp only [hof, hfd, Covector.ofCovector_add, Covector.ofCovector_smul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    · -- `∑ᵢ Dφᵢ(a) • (bᵢ ∧ u) = Dφ(a) ∧ u`.
      have hD : ∑ i, (c i ∘SL fderiv ℝ φ x).smulRight ((b i).wedge (u x).ofCovector) =
          (pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ)).flip (u x).ofCovector ∘SL
            fderiv ℝ φ x := by
        ext1 a
        conv_rhs => rw [ContinuousLinearMap.comp_apply, ← hrepr (fderiv ℝ φ x a)]
        simp [wedge_def]
      simp only [← alternatizeUncurryFinCLM_apply, ← _root_.map_sum, hD]
    · conv_rhs => rw [← hrepr (φ x)]
      simp [wedge_sum_left, wedge_smul_left, Finset.smul_sum, smul_comm ((-1 : ℝ) ^ j)]

end TauCeti
