/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Analysis.Sobolev.DifferentialForm.VectorValued
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Nondegenerate
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak exterior derivatives and wedge products with test forms

Let `α` and `β` be locally integrable real forms of degrees `k` and `k + 1` on an open subset `Ω`
of a real normed space of dimension `k + l + 1`. This file rewrites the weak exterior derivative
`TauCeti.HasWeakExtDerivFormOn`, which is tested against scalar functions, as an identity of
integrals of top-degree forms tested against `l`-forms: `β` is a weak exterior derivative of `α`
exactly when

`∫ β ∧ ψ = (-1) ^ (k + 1) ∫ α ∧ dψ`

for every smooth `l`-form `ψ` compactly supported in `Ω`
(`TauCeti.hasWeakExtDerivFormOn_iff_forall_wedge`). The top-degree forms are evaluated on a fixed
basis `b` of `E`, which is the coordinate expression of integration against an orientation. This is
the form of the definition that makes sense on a manifold.

The forms `χ θ`, for a test function `χ` and a constant form `θ`, suffice: every smooth compactly
supported form is a finite sum of them, and for them the two identities are related by
`(dχ ∧ α) ∧ θ = (-1) ^ k α ∧ (dχ ∧ θ)`. The converse direction uses that the wedge pairing is
nondegenerate (`ContinuousAlternatingMap.eq_zero_of_forall_wedge_apply_basis_eq_zero`).
-/

public section

noncomputable section

open ContinuousAlternatingMap MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}

/-- Moving a covector across a wedge product: `(a ∧ φ) ∧ θ = (-1) ^ k φ ∧ (a ∧ θ)`. -/
private theorem wedge_alternatizeUncurryFin_smulRight_apply (a : E →L[ℝ] ℝ)
    (φ : E [⋀^Fin k]→L[ℝ] ℝ) (θ : E [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k + (l + 1)) → E) :
    wedge (alternatizeUncurryFin (a.smulRight φ)) θ
        (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) =
      (-1 : ℝ) ^ k * wedge φ (alternatizeUncurryFin (a.smulRight θ)) v := by
  have h : ((pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ)).flip θ).comp (a.smulRight φ) =
      (pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ) φ).comp (a.smulRight θ) := by
    ext w x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, map_smul]
  have h₁ := alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply (ContinuousLinearMap.mul ℝ ℝ)
    (a.smulRight φ) θ v
  have h₂ := alternatizeUncurryFin_pairedWedgeCLM_comp_apply (ContinuousLinearMap.mul ℝ ℝ) φ
    (a.smulRight θ) v
  rw [wedge_def, wedge_def]
  -- `k + (l + 1)` and `k + l + 1` are the same number by definition.
  exact h₁.symm.trans ((congrArg (fun A ↦ alternatizeUncurryFin A v) h).trans h₂)

/-- The exterior derivative of a constant form multiplied by a smooth function. -/
private theorem extDeriv_smul_const {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (θ : E [⋀^Fin l]→L[ℝ] ℝ) :
    extDeriv (fun y ↦ f y • θ) x = alternatizeUncurryFin ((fderiv ℝ f x).smulRight θ) := by
  rw [extDeriv, (hf.hasFDerivAt.smul_const θ).fderiv]

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}
  {α : E → E [⋀^Fin k]→L[ℝ] ℝ} {β : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ}

/-- On an open set, the wedge product of a locally integrable real form with a continuous form with
compact support in that set has integrable coefficients. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.integrable_wedge_apply [FiniteDimensional ℝ E]
    (hα : LocallyIntegrableOn α Ω μ) {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) (v : Fin (k + l) → E) :
    Integrable (fun x ↦ wedge (α x) (ψ x) v) μ := by
  -- Expand `ψ` in a basis `c` of the constant forms.
  let c := Module.finBasis ℝ (E [⋀^Fin l]→L[ℝ] ℝ)
  let L i : (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (c.coord i)
  let T i : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousAlternatingMap.apply ℝ E ℝ v).comp
    ((pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ)).flip (c i))
  have hT i (η : E [⋀^Fin k]→L[ℝ] ℝ) : T i η = wedge η (c i) v := by
    simp only [T, wedge_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      pairedWedgeCLM_apply, ContinuousAlternatingMap.apply_apply]
  have hsum (x : E) : wedge (α x) (ψ x) v = ∑ i, T i (L i (ψ x) • α x) := by
    conv_lhs => rw [← c.sum_repr (ψ x)]
    simp only [wedge_sum_right, sum_apply, wedge_smul_right, smul_apply, map_smul, ← hT]
    -- `L i` is the coordinate functional of the basis `c`.
    rfl
  simp only [hsum]
  refine integrable_finsetSum _ fun i _ ↦ (T i).integrable_comp ?_
  exact hα.integrable_smul_left_of_hasCompactSupport ((L i).continuous.comp hψ).continuousOn
    (hψc.comp_left (map_zero (L i))) ((tsupport_comp_subset (map_zero (L i)) ψ).trans hψs)

/-- For the test form `χ θ`, both integrands of the wedge identity are integrable, and the defect
of the identity is the wedge product with `θ` of the defect of the scalar identity for `χ`. -/
private theorem integral_wedge_testFunction_smul (hα : LocallyIntegrableOn α Ω μ)
    (hβ : LocallyIntegrableOn β Ω μ) (χ : 𝓓(Ω, ℝ)) (θ : E [⋀^Fin l]→L[ℝ] ℝ)
    (v : Fin (k + (l + 1)) → E) :
    Integrable (fun x ↦ wedge (β x) (χ x • θ)
        (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega))) μ ∧
      Integrable (fun x ↦ wedge (α x) (extDeriv (fun y ↦ χ y • θ) x) v) μ ∧
      wedge (∫ x, χ x • β x ∂μ +
          ∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ) θ
          (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) =
        ∫ x, wedge (β x) (χ x • θ) (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∂μ -
          (-1) ^ (k + 1) * ∫ x, wedge (α x) (extDeriv (fun y ↦ χ y • θ) x) v ∂μ := by
  -- Wedging with `θ` and evaluating on `v` is a continuous linear map.
  let T : (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.apply ℝ E ℝ
      (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega))).comp
        ((pairedWedgeCLM (ContinuousLinearMap.mul ℝ ℝ)).flip θ)
  have hT (η : E [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
      T η = wedge η θ (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) := by
    simp only [T, wedge_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      pairedWedgeCLM_apply, ContinuousAlternatingMap.apply_apply]
  have h₁ (x : E) : wedge (β x) (χ x • θ)
      (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) = T (χ x • β x) := by
    rw [wedge_smul_right, map_smul, hT, smul_apply]
  have hsign : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have h₂ (x : E) : wedge (α x) (extDeriv (fun y ↦ χ y • θ) x) v =
      (-1 : ℝ) ^ k * T (alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x))) := by
    rw [extDeriv_smul_const (χ.contDiff.differentiable (by simp) x), hT,
      wedge_alternatizeUncurryFin_smulRight_apply, ← mul_assoc, hsign, one_mul]
  have hI := χ.integrable_smul hβ
  have hI' := χ.integrable_alternatizeUncurryFin_fderiv_smulRight le_top hα
  simp only [h₁, h₂]
  refine ⟨T.integrable_comp hI, (T.integrable_comp hI').const_mul _, ?_⟩
  rw [integral_const_mul, T.integral_comp_comm hI, T.integral_comp_comm hI', ← hT, map_add,
    pow_succ]
  linear_combination (-1 : ℝ) * T (∫ x, alternatizeUncurryFin
    ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ) * hsign

/-- **Testing against forms.** If `β` is a weak exterior derivative of the real `k`-form `α` on
`Ω`, then `∫ β ∧ ψ = (-1) ^ (k + 1) ∫ α ∧ dψ` for every smooth `l`-form `ψ` compactly supported in
`Ω`, the top-degree forms being evaluated on any tuple `v` of `k + l + 1` vectors. -/
theorem HasWeakExtDerivFormOn.integral_wedge [FiniteDimensional ℝ E]
    (h : HasWeakExtDerivFormOn μ Ω α β) {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) (v : Fin (k + (l + 1)) → E) :
    ∫ x, wedge (β x) (ψ x) (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∂μ =
      (-1) ^ (k + 1) * ∫ x, wedge (α x) (extDeriv ψ x) v ∂μ := by
  -- Expand `ψ` in a basis `c` of the constant forms; its coordinates are test functions.
  let c := Module.finBasis ℝ (E [⋀^Fin l]→L[ℝ] ℝ)
  let L i : (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (c.coord i)
  let χ i : 𝓓(Ω, ℝ) := ⟨fun x ↦ L i (ψ x), (L i).contDiff.comp hψ,
    hψc.comp_left (map_zero (L i)), (tsupport_comp_subset (map_zero (L i)) ψ).trans hψs⟩
  have hsum : ψ = fun x ↦ ∑ i, χ i x • c i := funext fun x ↦ (c.sum_repr (ψ x)).symm
  have hd (x : E) : extDeriv ψ x = ∑ i, extDeriv (fun y ↦ χ i y • c i) x := by
    have hdiff i : DifferentiableAt ℝ (fun y ↦ χ i y • c i) x :=
      ((χ i).contDiff.differentiable (by simp) x).smul_const (c i)
    rw [hsum, extDeriv, fderiv_fun_sum fun i _ ↦ hdiff i]
    exact map_sum (alternatizeUncurryFinCLM ℝ E ℝ) _ _
  have key i := integral_wedge_testFunction_smul h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv (χ i) (c i) v
  have hterm i : ∫ x, wedge (β x) (χ i x • c i)
      (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∂μ =
        (-1) ^ (k + 1) * ∫ x, wedge (α x) (extDeriv (fun y ↦ χ i y • c i) x) v ∂μ := by
    have h0 := (key i).2.2
    rw [h.integral_smul (χ i), neg_add_cancel, wedge_zero_left, zero_apply] at h0
    exact (sub_eq_zero.1 h0.symm)
  have hψx (x : E) : ψ x = ∑ i, χ i x • c i := congrFun hsum x
  simp only [hd, hψx, wedge_sum_right, sum_apply]
  rw [integral_finsetSum _ fun i _ ↦ (key i).1, integral_finsetSum _ fun i _ ↦ (key i).2.1,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- **The weak exterior derivative by testing against forms.** On a space of dimension `k + l + 1`
with a basis `b`, let `α` and `β` be locally integrable real forms of degrees `k` and `k + 1` on
`Ω`. Then `β` is a weak exterior derivative of `α` exactly when
`∫ β ∧ ψ = (-1) ^ (k + 1) ∫ α ∧ dψ` for every smooth `l`-form `ψ` compactly supported in `Ω`, the
top-degree forms being evaluated on `b`. The forms `ψ = χ θ` with `θ` constant suffice. -/
theorem hasWeakExtDerivFormOn_iff_forall_wedge (hα : LocallyIntegrableOn α Ω μ)
    (hβ : LocallyIntegrableOn β Ω μ) (b : Module.Basis (Fin (k + (l + 1))) ℝ E) :
    HasWeakExtDerivFormOn μ Ω α β ↔ ∀ (χ : 𝓓(Ω, ℝ)) (θ : E [⋀^Fin l]→L[ℝ] ℝ),
      ∫ x, wedge (β x) (χ x • θ) (b ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∂μ =
        (-1) ^ (k + 1) * ∫ x, wedge (α x) (extDeriv (fun y ↦ χ y • θ) x) b ∂μ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine ⟨fun h χ θ ↦ ?_, fun h ↦ hasWeakExtDerivFormOn_iff.2 ⟨inferInstance, hα, hβ, fun χ ↦
    eq_neg_of_add_eq_zero_left ?_⟩⟩
  · exact h.integral_wedge (χ.contDiff.smul contDiff_const) χ.hasCompactSupport.smul_right
      ((tsupport_smul_subset_left _ _).trans χ.tsupport_subset) b
  · have hdeg : k + (l + 1) = k + 1 + l := by omega
    refine eq_zero_of_forall_wedge_apply_basis_eq_zero (l := l) (b.reindex (finCongr hdeg))
      fun θ ↦ ?_
    have h0 := (integral_wedge_testFunction_smul hα hβ χ θ b).2.2
    rw [h χ θ, sub_self] at h0
    rw [← h0]
    congr 1
    ext i
    simp

end TauCeti
