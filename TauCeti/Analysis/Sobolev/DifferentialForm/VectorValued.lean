/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Weak exterior derivatives of vector-valued forms on a normed space

Let `Ω` be an open subset of a finite-dimensional real normed space `E`, and let `α` and `β` be
locally integrable forms on `Ω` of degrees `k` and `k + 1` with values in a Banach space `F`. The
predicate `TauCeti.HasWeakExtDerivFormOn μ Ω α β` says that `β` is a weak exterior derivative of
`α`: for every smooth real function `χ` compactly supported in `Ω`,

`∫ χ • β = -∫ dχ ∧ α`,

an identity of alternating forms on `E` with values in `F`. The form `dχ ∧ α` is written as the
alternation of `a ↦ Dχ(a) • α`, which lies in degree `k + 1` without reindexing. No coefficient of
`α` is required to have a weak derivative of its own.

The predicate uses neither an inner product on `E` nor real coefficients. It is the coordinate
expression, in a chart, of the weak exterior derivative of a form on a manifold. Its case of real
forms on an inner product space, with values in the Hilbert space of covectors of the `L²` theory,
is `HasWeakExtDerivOn` in `TauCeti.Analysis.Sobolev.DifferentialForm.WeakExtDeriv`, whose main
properties are deduced from the ones here.

## Main results

* `TauCeti.hasWeakExtDerivFormOn_iff_forall_testFunction`: the identity tested on tuples of vectors.
* `TauCeti.hasWeakExtDerivFormOn_iff_forall_dual`: the identity can be checked after composing the
  coefficients with every continuous linear functional.
* `TauCeti.HasWeakExtDerivFormOn.ae_eq`: uniqueness almost everywhere.
* `TauCeti.hasWeakExtDerivFormOn_iff_locally`, `TauCeti.hasWeakExtDerivFormOn_iSup_iff`: locality.
* `TauCeti.HasWeakExtDerivFormOn.hasWeakExtDerivFormOn_deriv_zero`,
  `TauCeti.HasWeakExtDerivFormOn.ae_eq_zero`: the weak exterior derivative squares to zero.
* `TauCeti.HasWeakFDerivOn.hasWeakExtDerivFormOn`,
  `ContDiffOn.hasWeakExtDerivFormOn_extDeriv`: agreement with the alternation of a weak
  derivative, and with Mathlib's `extDeriv` for `C¹` forms.
* `TauCeti.hasWeakExtDerivFormOn_constOfIsEmpty_iff`: in degree zero, a weak exterior derivative is
  a weak derivative.

## References

* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §2, for the weak exterior derivative.
-/

public section

noncomputable section

open ContinuousAlternatingMap LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace E] {μ : Measure E}
  {Ω : Opens E} {k : ℕ} {α α' : E → E [⋀^Fin k]→L[ℝ] F} {β β' : E → E [⋀^Fin (k + 1)]→L[ℝ] F}

/-- `HasWeakExtDerivFormOn μ Ω α β` says that the `(k + 1)`-form `β` is a **weak exterior
derivative** of the `k`-form `α` on the open set `Ω`: the space `F` of coefficients is complete,
both forms are locally integrable on `Ω`, and `∫ χ • β = -∫ dχ ∧ α` for every smooth real function
`χ` compactly supported in `Ω`, where `dχ ∧ α` is the alternation of `a ↦ Dχ(a) • α`. -/
def HasWeakExtDerivFormOn (μ : Measure E) (Ω : Opens E) (α : E → E [⋀^Fin k]→L[ℝ] F)
    (β : E → E [⋀^Fin (k + 1)]→L[ℝ] F) : Prop :=
  CompleteSpace F ∧ LocallyIntegrableOn α Ω μ ∧ LocallyIntegrableOn β Ω μ ∧
    ∀ χ : 𝓓(Ω, ℝ), ∫ x, χ x • β x ∂μ =
      -∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ

/-- Unfolding characterization of `HasWeakExtDerivFormOn`. -/
theorem hasWeakExtDerivFormOn_iff :
    HasWeakExtDerivFormOn μ Ω α β ↔
      CompleteSpace F ∧ LocallyIntegrableOn α Ω μ ∧ LocallyIntegrableOn β Ω μ ∧
        ∀ χ : 𝓓(Ω, ℝ), ∫ x, χ x • β x ∂μ =
          -∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ :=
  Iff.rfl

namespace HasWeakExtDerivFormOn

/-- The coefficients of a form with a weak exterior derivative lie in a complete space; use as
`have := h.completeSpace`. -/
theorem completeSpace (h : HasWeakExtDerivFormOn μ Ω α β) : CompleteSpace F := h.1

/-- A form with a weak exterior derivative is locally integrable. -/
theorem locallyIntegrableOn (h : HasWeakExtDerivFormOn μ Ω α β) : LocallyIntegrableOn α Ω μ := h.2.1

/-- A weak exterior derivative is locally integrable. -/
theorem locallyIntegrableOn_deriv (h : HasWeakExtDerivFormOn μ Ω α β) :
    LocallyIntegrableOn β Ω μ := h.2.2.1

/-- The integration-by-parts identity defining a weak exterior derivative. -/
theorem integral_smul (h : HasWeakExtDerivFormOn μ Ω α β) (χ : 𝓓(Ω, ℝ)) :
    ∫ x, χ x • β x ∂μ =
      -∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ := h.2.2.2 χ

/-- A weak exterior derivative restricts to smaller open sets. -/
theorem mono {Ω' : Opens E} (h : HasWeakExtDerivFormOn μ Ω α β) (hΩ : Ω' ≤ Ω) :
    HasWeakExtDerivFormOn μ Ω' α β :=
  ⟨h.completeSpace, h.locallyIntegrableOn.mono_set hΩ, h.locallyIntegrableOn_deriv.mono_set hΩ,
    fun χ ↦ h.integral_smul ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hΩ⟩⟩

/-- Changing the form on a null set of `Ω` keeps its weak exterior derivatives. -/
theorem congr_ae (h : HasWeakExtDerivFormOn μ Ω α β) (hα : α =ᵐ[μ.restrict Ω] α') :
    HasWeakExtDerivFormOn μ Ω α' β := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.congr hα, h.locallyIntegrableOn_deriv,
    fun χ ↦ ?_⟩
  rw [h.integral_smul χ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hα] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · have h0 : fderiv ℝ (χ : E → ℝ) x = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h' ↦ hxΩ (χ.tsupport_subset h')
    simp only [h0, ContinuousLinearMap.zero_smulRight]

/-- Changing a weak exterior derivative on a null set of `Ω` gives a weak exterior derivative. -/
theorem congr_ae_deriv (h : HasWeakExtDerivFormOn μ Ω α β) (hβ : β =ᵐ[μ.restrict Ω] β') :
    HasWeakExtDerivFormOn μ Ω α β' := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn, h.locallyIntegrableOn_deriv.congr hβ,
    fun χ ↦ ?_⟩
  rw [← h.integral_smul χ]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hβ] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hxΩ (χ.tsupport_subset h'), zero_smul,
      zero_smul]

end HasWeakExtDerivFormOn

/-- The product `(a, φ) ↦ a ∧ φ` of a linear functional and a form, as the alternation of
`v ↦ a(v) • φ`, bundled as a continuous bilinear map. -/
private def covectorWedgeCLM :
    (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin (k + 1)]→L[ℝ] F :=
  ContinuousLinearMap.compL ℝ _ _ _ (alternatizeUncurryFinCLM ℝ E F) ∘L
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E [⋀^Fin k]→L[ℝ] F)

omit [MeasurableSpace E] in
private theorem covectorWedgeCLM_apply (a : E →L[ℝ] ℝ) (φ : E [⋀^Fin k]→L[ℝ] F) :
    covectorWedgeCLM a φ = alternatizeUncurryFin (a.smulRight φ) := by
  simp [covectorWedgeCLM]

/-- The zero form has weak exterior derivative zero. -/
@[simp]
theorem hasWeakExtDerivFormOn_zero [CompleteSpace F] :
    HasWeakExtDerivFormOn μ Ω (0 : E → E [⋀^Fin k]→L[ℝ] F) 0 := by
  refine ⟨inferInstance, locallyIntegrableOn_zero (ε'' := E [⋀^Fin k]→L[ℝ] F),
    locallyIntegrableOn_zero (ε'' := E [⋀^Fin (k + 1)]→L[ℝ] F), fun χ ↦ ?_⟩
  simp only [← covectorWedgeCLM_apply, Pi.zero_apply, smul_zero, _root_.map_zero, integral_zero,
    neg_zero]

/-- Multiplying a form and its weak exterior derivative by a real constant. -/
theorem HasWeakExtDerivFormOn.const_smul (h : HasWeakExtDerivFormOn μ Ω α β) (c : ℝ) :
    HasWeakExtDerivFormOn μ Ω (c • α) (c • β) := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.smul c, h.locallyIntegrableOn_deriv.smul c,
    fun χ ↦ ?_⟩
  have key := h.integral_smul χ
  simp only [← covectorWedgeCLM_apply] at key ⊢
  simp only [Pi.smul_apply, _root_.map_smul, smul_comm _ c, MeasureTheory.integral_smul, key,
    smul_neg]

/-- The negative of a weak exterior derivative of `α` is one of `-α`. -/
theorem HasWeakExtDerivFormOn.neg (h : HasWeakExtDerivFormOn μ Ω α β) :
    HasWeakExtDerivFormOn μ Ω (-α) (-β) := by
  simpa using h.const_smul (-1)

section Measurable

variable [OpensMeasurableSpace E]

/-- Weak exterior derivatives add. -/
theorem HasWeakExtDerivFormOn.add (h : HasWeakExtDerivFormOn μ Ω α β)
    (h' : HasWeakExtDerivFormOn μ Ω α' β') : HasWeakExtDerivFormOn μ Ω (α + α') (β + β') := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.add h'.locallyIntegrableOn,
    h.locallyIntegrableOn_deriv.add h'.locallyIntegrableOn_deriv, fun χ ↦ ?_⟩
  have h0 (x : E) : alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight ((α + α') x)) =
      alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) +
        alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α' x)) := by
    simp only [← covectorWedgeCLM_apply, Pi.add_apply, _root_.map_add]
  simp only [h0]
  simp only [Pi.add_apply, smul_add]
  rw [integral_add (χ.integrable_smul h.locallyIntegrableOn_deriv)
      (χ.integrable_smul h'.locallyIntegrableOn_deriv),
    integral_add
      (χ.integrable_alternatizeUncurryFin_fderiv_smulRight le_top h.locallyIntegrableOn)
      (χ.integrable_alternatizeUncurryFin_fderiv_smulRight le_top h'.locallyIntegrableOn),
    h.integral_smul χ, h'.integral_smul χ, neg_add]

/-- Weak exterior derivatives subtract. -/
theorem HasWeakExtDerivFormOn.sub (h : HasWeakExtDerivFormOn μ Ω α β)
    (h' : HasWeakExtDerivFormOn μ Ω α' β') : HasWeakExtDerivFormOn μ Ω (α - α') (β - β') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Weak exterior derivatives commute with finite sums. -/
theorem HasWeakExtDerivFormOn.sum [CompleteSpace F] {ι : Type*} (s : Finset ι)
    {α : ι → E → E [⋀^Fin k]→L[ℝ] F} {β : ι → E → E [⋀^Fin (k + 1)]→L[ℝ] F}
    (h : ∀ i ∈ s, HasWeakExtDerivFormOn μ Ω (α i) (β i)) :
    HasWeakExtDerivFormOn μ Ω (∑ i ∈ s, α i) (∑ i ∈ s, β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hasWeakExtDerivFormOn_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A continuous linear map `L` of the coefficients passes under both integrals of the testing
identity: for `L ∘ α` and `L ∘ β` they are `L` applied to those for `α` and `β`. -/
private theorem integral_compContinuousAlternatingMap [CompleteSpace F] [CompleteSpace G]
    (hα : LocallyIntegrableOn α Ω μ) (hβ : LocallyIntegrableOn β Ω μ) (L : F →L[ℝ] G)
    (χ : 𝓓(Ω, ℝ)) :
    ∫ x, χ x • L.compContinuousAlternatingMap (β x) ∂μ =
        L.compContinuousAlternatingMap (∫ x, χ x • β x ∂μ) ∧
      ∫ x, alternatizeUncurryFin
          ((fderiv ℝ (χ : E → ℝ) x).smulRight (L.compContinuousAlternatingMap (α x))) ∂μ =
        L.compContinuousAlternatingMap
          (∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ) := by
  let A := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin (k + 1)) L
  have h₁ (x : E) : χ x • L.compContinuousAlternatingMap (β x) = A (χ x • β x) :=
    (A.map_smul (χ x) (β x)).symm
  have h₂ (x : E) : alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight
      (L.compContinuousAlternatingMap (α x))) =
        A (alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x))) := by
    ext v
    simp [A, alternatizeUncurryFin_apply, _root_.map_sum]
  simp only [h₁, h₂]
  exact ⟨A.integral_comp_comm (χ.integrable_smul hβ), A.integral_comp_comm
    (χ.integrable_alternatizeUncurryFin_fderiv_smulRight le_top hα)⟩

/-- A continuous linear map `L` of the coefficients carries a weak exterior derivative of `α` to a
weak exterior derivative of `L ∘ α`. -/
theorem HasWeakExtDerivFormOn.clm_comp [CompleteSpace G] (h : HasWeakExtDerivFormOn μ Ω α β)
    (L : F →L[ℝ] G) :
    HasWeakExtDerivFormOn μ Ω (fun x ↦ L.compContinuousAlternatingMap (α x))
      (fun x ↦ L.compContinuousAlternatingMap (β x)) := by
  have := h.completeSpace
  let A (m : ℕ) := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin m) L
  refine ⟨inferInstance, (A k).locallyIntegrableOn_comp h.locallyIntegrableOn,
    (A (k + 1)).locallyIntegrableOn_comp h.locallyIntegrableOn_deriv, fun χ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := integral_compContinuousAlternatingMap h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv L χ
  rw [h₁, h₂, h.integral_smul χ]
  exact map_neg (A (k + 1)) _

/-- **Scalarization.** For locally integrable forms with values in a Banach space, `β` is a weak
exterior derivative of `α` exactly when `L ∘ β` is one of `L ∘ α` for every continuous linear
functional `L` of the coefficients. -/
theorem hasWeakExtDerivFormOn_iff_forall_dual [CompleteSpace F] (hα : LocallyIntegrableOn α Ω μ)
    (hβ : LocallyIntegrableOn β Ω μ) :
    HasWeakExtDerivFormOn μ Ω α β ↔ ∀ L : F →L[ℝ] ℝ,
      HasWeakExtDerivFormOn μ Ω (fun x ↦ L.compContinuousAlternatingMap (α x))
        (fun x ↦ L.compContinuousAlternatingMap (β x)) := by
  refine ⟨fun h L ↦ h.clm_comp L, fun h ↦ ⟨inferInstance, hα, hβ, fun χ ↦ ?_⟩⟩
  ext v
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L ↦ ?_
  obtain ⟨h₁, h₂⟩ := integral_compContinuousAlternatingMap hα hβ L χ
  have key := DFunLike.congr_fun ((h L).integral_smul χ) v
  rw [h₁, h₂] at key
  simpa using key

/-- The testing identity of a weak exterior derivative on tuples of vectors: for every test function
`χ` and all `v₀, …, v_k`, the integral of `χ β(v₀, …, v_k)` is minus the alternating sum of the
integrals of `∂_{vᵢ}χ α(v₀, …, v̂ᵢ, …, v_k)`. -/
theorem hasWeakExtDerivFormOn_iff_forall_testFunction [CompleteSpace F] :
    HasWeakExtDerivFormOn μ Ω α β ↔ LocallyIntegrableOn α Ω μ ∧ LocallyIntegrableOn β Ω μ ∧
      ∀ (χ : 𝓓(Ω, ℝ)) (v : Fin (k + 1) → E), ∫ x, χ x • β x v ∂μ =
        -∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
          ∫ x, lineDeriv ℝ (χ : E → ℝ) x (v i) • α x (i.removeNth v) ∂μ := by
  -- For locally integrable forms, the two sides of the identities agree tuple by tuple.
  have key (hα : LocallyIntegrableOn α Ω μ) (hβ : LocallyIntegrableOn β Ω μ) (χ : 𝓓(Ω, ℝ))
      (v : Fin (k + 1) → E) : (∫ x, χ x • β x ∂μ) v = ∫ x, χ x • β x v ∂μ ∧
        (∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ) v =
          ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
            ∫ x, lineDeriv ℝ (χ : E → ℝ) x (v i) • α x (i.removeNth v) ∂μ := by
    have hαv (i : Fin (k + 1)) : LocallyIntegrableOn (fun x ↦ α x (i.removeNth v)) Ω μ :=
      ((ContinuousAlternatingMap.apply ℝ E F (i.removeNth v)).locallyIntegrableOn_comp hα :)
    constructor
    · rw [ContinuousAlternatingMap.integral_apply (χ.integrable_smul hβ) v]
      simp only [smul_apply]
    · rw [ContinuousAlternatingMap.integral_apply
        (χ.integrable_alternatizeUncurryFin_fderiv_smulRight le_top hα) v]
      simp only [alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one,
        ← (χ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
      rw [integral_finsetSum (f := fun (i : Fin (k + 1)) x ↦ (-1 : ℝ) ^ (i : ℕ) •
        (lineDeriv ℝ (χ : E → ℝ) x (v i) • α x (i.removeNth v))) _ fun i _ ↦
        (integrable_lineDeriv_smul_of_locallyIntegrableOn (hαv i) χ (v i)).smul
          ((-1 : ℝ) ^ (i : ℕ))]
      simp_rw [MeasureTheory.integral_smul]
  refine ⟨fun h ↦ ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_deriv, fun χ v ↦ ?_⟩,
    fun h ↦ ⟨inferInstance, h.1, h.2.1, fun χ ↦ ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := key h.locallyIntegrableOn h.locallyIntegrableOn_deriv χ v
    rw [← h₁, ← h₂, h.integral_smul χ, neg_apply]
  · ext v
    obtain ⟨h₁, h₂⟩ := key h.1 h.2.1 χ v
    rw [neg_apply, h₁, h₂, h.2.2 χ v]

omit [OpensMeasurableSpace E] in
/-- A form of degree at least the dimension has weak exterior derivative zero as soon as it is
locally integrable. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.hasWeakExtDerivFormOn_zero_of_finrank_le
    [FiniteDimensional ℝ E] [CompleteSpace F] (hα : LocallyIntegrableOn α Ω μ)
    (hk : Module.finrank ℝ E ≤ k) : HasWeakExtDerivFormOn μ Ω α 0 := by
  refine ⟨inferInstance, hα, locallyIntegrableOn_zero (ε'' := E [⋀^Fin (k + 1)]→L[ℝ] F),
    fun χ ↦ ?_⟩
  have h0 (x : E) : alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) = 0 :=
    eq_zero_of_finrank_lt _ (by simpa using Nat.lt_succ_of_le hk)
  simp [h0]

/-- **Locality.** A form is a weak exterior derivative of `α` on `Ω` exactly when it is one on some
open neighbourhood of each point of `Ω`. -/
theorem hasWeakExtDerivFormOn_iff_locally [CompleteSpace F] :
    HasWeakExtDerivFormOn μ Ω α β ↔
      ∀ x ∈ Ω, ∃ U : Opens E, x ∈ U ∧ HasWeakExtDerivFormOn μ U α β := by
  refine ⟨fun h _ hx ↦ ⟨Ω, hx, h⟩, fun h ↦ ?_⟩
  choose! U hxU hU using h
  have hα : LocallyIntegrableOn α Ω μ := locallyIntegrableOn_of_forall_exists_mem_nhdsWithin
    fun x hx ↦ ⟨U x, mem_nhdsWithin_of_mem_nhds ((U x).isOpen.mem_nhds (hxU x hx)),
      (hU x hx).locallyIntegrableOn⟩
  have hβ : LocallyIntegrableOn β Ω μ := locallyIntegrableOn_of_forall_exists_mem_nhdsWithin
    fun x hx ↦ ⟨U x, mem_nhdsWithin_of_mem_nhds ((U x).isOpen.mem_nhds (hxU x hx)),
      (hU x hx).locallyIntegrableOn_deriv⟩
  refine ⟨inferInstance, hα, hβ, fun χ ↦ eq_neg_of_add_eq_zero_left ?_⟩
  -- The defect of the identity is additive in the test function, hence local.
  let T : 𝓓(Ω, ℝ) →+ E [⋀^Fin (k + 1)]→L[ℝ] F := AddMonoidHom.mk'
    (fun χ ↦ ∫ x, χ x • β x ∂μ +
      ∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ) fun χ ψ ↦ by
    have h0 (x : E) : alternatizeUncurryFin
        ((fderiv ℝ ((χ + ψ : 𝓓(Ω, ℝ)) : E → ℝ) x).smulRight (α x)) =
          alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) +
            alternatizeUncurryFin ((fderiv ℝ (ψ : E → ℝ) x).smulRight (α x)) := by
      rw [FunLike.coe_add, fderiv_add (χ.contDiff.differentiable (by simp) x)
        (ψ.contDiff.differentiable (by simp) x)]
      simp only [← covectorWedgeCLM_apply, _root_.map_add, _root_.add_apply]
    simp only [h0]
    simp only [FunLike.coe_add, Pi.add_apply, add_smul]
    rw [integral_add (χ.integrable_smul hβ) (ψ.integrable_smul hβ), integral_add
      (χ.integrable_alternatizeUncurryFin_fderiv_smulRight le_top hα)
      (ψ.integrable_alternatizeUncurryFin_fderiv_smulRight le_top hα)]
    abel
  have hT := Distribution.isVanishingOn_iUnion T (U := fun x : Ω ↦ (U x : Set E))
    (fun x ↦ (U x).isOpen) fun x ψ hψ ↦ by
      have := (hU x x.property).integral_smul ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
      exact eq_neg_iff_add_eq_zero.1 this
  exact hT χ (χ.tsupport_subset.trans fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxU x hx⟩)

/-- Weak exterior differentiation is local on arbitrary unions of open sets. -/
theorem hasWeakExtDerivFormOn_iSup_iff [CompleteSpace F] {ι : Sort*} (U : ι → Opens E) :
    HasWeakExtDerivFormOn μ (⨆ i, U i) α β ↔ ∀ i, HasWeakExtDerivFormOn μ (U i) α β := by
  refine ⟨fun h i ↦ h.mono (le_iSup U i), fun h ↦
    hasWeakExtDerivFormOn_iff_locally.2 fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  exact ⟨U i, hi, h i⟩

/-- **Uniqueness.** Two weak exterior derivatives of the same form agree almost everywhere. -/
theorem HasWeakExtDerivFormOn.ae_eq [BorelSpace E] [FiniteDimensional ℝ E]
    (h : HasWeakExtDerivFormOn μ Ω α β) (h' : HasWeakExtDerivFormOn μ Ω α β') :
    β =ᵐ[μ.restrict Ω] β' := by
  have := h.completeSpace
  have key := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (h.locallyIntegrableOn_deriv.sub h'.locallyIntegrableOn_deriv) fun g hg hgc hgs ↦ by
      let χ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
      have hs : ∫ x, (g x • β x - g x • β' x) ∂μ = ∫ x, χ x • β x ∂μ - ∫ x, χ x • β' x ∂μ :=
        integral_sub (χ.integrable_smul h.locallyIntegrableOn_deriv)
          (χ.integrable_smul h'.locallyIntegrableOn_deriv)
      rw [h.integral_smul χ, h'.integral_smul χ, sub_self] at hs
      simpa only [Pi.sub_apply, smul_sub] using hs
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
  filter_upwards [key] with x hx hxΩ
  exact sub_eq_zero.1 (hx hxΩ)

/-! ### The weak exterior derivative squares to zero -/

/-- **A weak exterior derivative is weakly closed**: if `β` is a weak exterior derivative of `α`,
then `0` is a weak exterior derivative of `β`. -/
theorem HasWeakExtDerivFormOn.hasWeakExtDerivFormOn_deriv_zero
    (h : HasWeakExtDerivFormOn μ Ω α β) :
    HasWeakExtDerivFormOn μ Ω β (0 : E → E [⋀^Fin (k + 1 + 1)]→L[ℝ] F) := by
  have := h.completeSpace
  obtain ⟨hα, hβ, htest⟩ := hasWeakExtDerivFormOn_iff_forall_testFunction.1 h
  refine hasWeakExtDerivFormOn_iff_forall_testFunction.2 ⟨hβ,
    locallyIntegrableOn_zero (ε'' := E [⋀^Fin (k + 1 + 1)]→L[ℝ] F), fun φ v ↦ ?_⟩
  -- Test `α` against `∂_{v j} φ`: each term of the identity for `β` becomes a sum of second
  -- directional derivatives of `φ` against coefficients of `α`.
  have hj (j : Fin (k + 1 + 1)) :
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x (v j) • β x (j.removeNth v) ∂μ =
        -∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
          ∫ x, lineDeriv ℝ ((∂_{v j} φ : 𝓓(Ω, ℝ)) : E → ℝ) x (j.removeNth v i) •
            α x (i.removeNth (j.removeNth v)) ∂μ := by
    simpa only [TestFunction.lineDerivOp_apply] using htest (∂_{v j} φ) (j.removeNth v)
  have hi (j : Fin (k + 1 + 1)) (i : Fin (k + 1)) : Integrable (fun x ↦ (-1 : ℝ) ^ (j : ℕ) •
      (-1 : ℝ) ^ (i : ℕ) • (lineDeriv ℝ ((∂_{v j} φ : 𝓓(Ω, ℝ)) : E → ℝ) x (j.removeNth v i) •
        α x (i.removeNth (j.removeNth v)))) μ :=
    ((integrable_lineDeriv_smul_of_locallyIntegrableOn
      ((ContinuousAlternatingMap.apply ℝ E F _).locallyIntegrableOn_comp hα :) (∂_{v j} φ)
        (j.removeNth v i)).smul ((-1 : ℝ) ^ (i : ℕ))).smul ((-1 : ℝ) ^ (j : ℕ))
  -- Pointwise, the double sum is the twice alternated symmetric second derivative of `φ`
  -- paired with `α x`, which vanishes.
  have hpt (x : E) : ∑ j : Fin (k + 1 + 1), (-1 : ℝ) ^ (j : ℕ) • ∑ i : Fin (k + 1),
      (-1 : ℝ) ^ (i : ℕ) • (lineDeriv ℝ ((∂_{v j} φ : 𝓓(Ω, ℝ)) : E → ℝ) x (j.removeNth v i) •
        α x (i.removeNth (j.removeNth v))) = 0 := by
    simp_rw [TestFunction.lineDeriv_lineDerivOp_eq_fderiv_fderiv]
    exact sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric
      ((φ.contDiff.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (α x) v
  simp only [Pi.zero_apply, zero_apply, smul_zero, integral_zero, hj, smul_neg,
    Finset.sum_neg_distrib, neg_neg, Finset.smul_sum, ← MeasureTheory.integral_smul]
  simp_rw [← integral_finsetSum _ (fun i _ ↦ hi _ i)]
  rw [← integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun i _ ↦ hi j i))]
  simp_rw [← Finset.smul_sum, hpt, integral_zero]

/-- **The weak exterior derivative squares to zero**: a weak exterior derivative of a weak exterior
derivative vanishes almost everywhere on the open set. -/
theorem HasWeakExtDerivFormOn.ae_eq_zero [BorelSpace E] [FiniteDimensional ℝ E]
    {γ : E → E [⋀^Fin (k + 1 + 1)]→L[ℝ] F} (h : HasWeakExtDerivFormOn μ Ω α β)
    (h' : HasWeakExtDerivFormOn μ Ω β γ) : γ =ᵐ[μ.restrict Ω] 0 :=
  h'.ae_eq h.hasWeakExtDerivFormOn_deriv_zero

/-! ### Comparison with weak derivatives and classical derivatives -/

/-- The alternation of a weak derivative of a form is a weak exterior derivative. -/
theorem HasWeakFDerivOn.hasWeakExtDerivFormOn [FiniteDimensional ℝ E] [CompleteSpace F]
    {A : E → E →L[ℝ] E [⋀^Fin k]→L[ℝ] F} (h : HasWeakFDerivOn μ Ω α A) :
    HasWeakExtDerivFormOn μ Ω α fun x ↦ alternatizeUncurryFin (A x) := by
  refine hasWeakExtDerivFormOn_iff_forall_testFunction.2 ⟨h.locallyIntegrableOn,
    ((alternatizeUncurryFinCLM ℝ E F (n := k)).locallyIntegrableOn_comp
      h.locallyIntegrableOn_deriv :),
    fun χ v ↦ ?_⟩
  have hv (i : Fin (k + 1)) := (h.hasWeakLineDerivOn (v i)).clm_comp
    (ContinuousAlternatingMap.apply ℝ E F (i.removeNth v))
  have hI (i : Fin (k + 1)) : Integrable (fun x ↦ χ x • A x (v i) (i.removeNth v)) μ :=
    χ.integrable_smul (hv i).locallyIntegrableOn_deriv
  have hi (i : Fin (k + 1)) : ∫ x, lineDeriv ℝ (χ : E → ℝ) x (v i) • α x (i.removeNth v) ∂μ =
      -∫ x, χ x • A x (v i) (i.removeNth v) ∂μ :=
    (hv i).integral_lineDeriv_smul_eq_neg_integral_smul χ
  simp only [alternatizeUncurryFin_apply, Finset.smul_sum, ← Int.cast_smul_eq_zsmul ℝ,
    Int.cast_pow, Int.cast_neg, Int.cast_one, smul_comm (χ _) ((-1 : ℝ) ^ _)]
  rw [integral_finsetSum (f := fun (i : Fin (k + 1)) x ↦ (-1 : ℝ) ^ (i : ℕ) •
    (χ x • A x (v i) (i.removeNth v))) _ fun i _ ↦ (hI i).smul ((-1 : ℝ) ^ (i : ℕ))]
  simp_rw [MeasureTheory.integral_smul, hi, smul_neg, Finset.sum_neg_distrib, neg_neg]

/-- **Agreement with the classical exterior derivative.** The exterior derivative of a form that is
`C¹` on `Ω` is a weak exterior derivative, for an additive Haar measure. -/
theorem _root_.ContDiffOn.hasWeakExtDerivFormOn_extDeriv [BorelSpace E] [FiniteDimensional ℝ E]
    [CompleteSpace F] [μ.IsAddHaarMeasure] (hα : ContDiffOn ℝ 1 α Ω) :
    HasWeakExtDerivFormOn μ Ω α (extDeriv α) :=
  (hα.hasWeakFDerivOn_fderiv (μ := μ)).hasWeakExtDerivFormOn

/-- A weak exterior derivative of a form that is `C¹` on `Ω` agrees almost everywhere on `Ω` with
the classical exterior derivative. -/
theorem HasWeakExtDerivFormOn.ae_eq_extDeriv [BorelSpace E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] (h : HasWeakExtDerivFormOn μ Ω α β) (hα : ContDiffOn ℝ 1 α Ω) :
    β =ᵐ[μ.restrict Ω] extDeriv α :=
  have := h.completeSpace
  h.ae_eq hα.hasWeakExtDerivFormOn_extDeriv

/-- **Degree zero.** For a function `u` and a field `U` of continuous linear maps, read as a
`0`-form and a `1`-form, `U` is a weak exterior derivative of `u` exactly when it is a weak
derivative of `u`. -/
theorem hasWeakExtDerivFormOn_constOfIsEmpty_iff [FiniteDimensional ℝ E]
    {u : E → F} {U : E → E →L[ℝ] F} :
    HasWeakExtDerivFormOn μ Ω (fun x ↦ constOfIsEmpty ℝ E (Fin 0) (u x))
      (fun x ↦ ofSubsingleton ℝ E F (0 : Fin 1) (U x)) ↔ HasWeakFDerivOn μ Ω u U := by
  constructor
  · intro h₀
    have := h₀.completeSpace
    have h := hasWeakExtDerivFormOn_iff_forall_testFunction.1 h₀
    refine hasWeakFDerivOn_iff.2 fun v ↦ hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, ?_, ?_, fun χ ↦ ?_⟩
    · exact ((ContinuousAlternatingMap.apply ℝ E F (0 : Fin 0 → E)).locallyIntegrableOn_comp h.1 :)
    · exact ((ContinuousAlternatingMap.apply ℝ E F fun _ : Fin 1 ↦ v).locallyIntegrableOn_comp
        h.2.1 :)
    · have hh := h.2.2 χ fun _ : Fin 1 ↦ v
      simpa [Fin.sum_univ_one] using (congrArg Neg.neg hh).symm
  · intro h
    have := h.completeSpace
    refine hasWeakExtDerivFormOn_iff_forall_testFunction.2 ⟨?_, ?_, fun χ v ↦ ?_⟩
    · exact ((constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
        |>.locallyIntegrableOn_comp h.locallyIntegrableOn :)
    · exact ((ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
        |>.locallyIntegrableOn_comp h.locallyIntegrableOn_deriv :)
    · have hh := (h.hasWeakLineDerivOn (v 0)).integral_lineDeriv_smul_eq_neg_integral_smul χ
      simpa [Fin.sum_univ_one] using (congrArg Neg.neg hh).symm

end Measurable

end TauCeti
