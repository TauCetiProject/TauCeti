/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge
public import TauCeti.Analysis.Sobolev.DifferentialForm.VectorValued
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Nondegenerate
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Weak exterior derivatives and wedge products with test forms

Let `α` and `β` be locally integrable forms of degrees `k` and `k + 1` on an open subset `Ω` of a
real normed space of dimension `k + l + 1`, with values in a Banach space `F`. This file rewrites
the weak exterior derivative `TauCeti.HasWeakExtDerivFormOn`, which is tested against scalar
functions, as an identity of integrals of top-degree forms tested against real `l`-forms: `β` is a
weak exterior derivative of `α` exactly when

`∫ β ∧ ψ = (-1) ^ (k + 1) ∫ α ∧ dψ`

for every smooth real `l`-form `ψ` compactly supported in `Ω`. The top-degree forms are evaluated on
a fixed basis `b` of `E`, which is the coordinate expression of integration against an orientation.
This is the form of the definition that makes sense on a manifold.

The wedge product is `ContinuousAlternatingMap.pairedWedge μ`, for a continuous bilinear pairing
`μ : F → ℝ → G` of the coefficients. With `G = F` and scalar multiplication the integrals lie in
`F`; for `F = G = ℝ` and multiplication the wedge product is `ContinuousAlternatingMap.wedge`.

The equivalence is the combination of two theorems. A weak exterior derivative satisfies the
identity for every `ψ` (`TauCeti.HasWeakExtDerivFormOn.integral_pairedWedge`). Conversely, the
identity for the forms `ψ = χ θ`, with `χ` a test function and `θ` a constant form, is enough
(`TauCeti.hasWeakExtDerivFormOn_iff_forall_pairedWedge`). Indeed every smooth compactly supported
form is a finite sum of such products, and for them the two identities are related by
`(dχ ∧ α) ∧ θ = (-1) ^ k α ∧ (dχ ∧ θ)`. The converse uses that the wedge pairing is nondegenerate
(`ContinuousAlternatingMap.eq_zero_of_forall_pairedWedge_apply_basis_eq_zero`).
-/

public section

noncomputable section

open ContinuousAlternatingMap MeasureTheory TopologicalSpace
open scoped Distributions ContDiff

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k l : ℕ} [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {α : E → E [⋀^Fin k]→L[ℝ] F}
  {β : E → E [⋀^Fin (k + 1)]→L[ℝ] F}

/-- On an open set, the wedge product of a locally integrable form with a continuous real form with
compact support in that set has integrable coefficients. The wedge product is taken for a pairing
`B` of the coefficients. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.integrable_pairedWedge_apply
    [FiniteDimensional ℝ E] (hα : LocallyIntegrableOn α Ω μ) (B : F →L[ℝ] ℝ →L[ℝ] G)
    {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ω) (v : Fin (k + l) → E) :
    Integrable (fun x ↦ pairedWedge B B.continuous₂ (α x) (ψ x) v) μ := by
  -- Expand `ψ` in a basis `c` of the constant forms.
  let c := Module.finBasis ℝ (E [⋀^Fin l]→L[ℝ] ℝ)
  let L i : (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (c.coord i)
  have hL i (η : E [⋀^Fin l]→L[ℝ] ℝ) : L i η = c.repr η i := by simp [L]
  let T i : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] G := pairedWedgeApplyCLM B v (c i)
  have hsum (x : E) :
      pairedWedge B B.continuous₂ (α x) (ψ x) v = ∑ i, T i (L i (ψ x) • α x) := by
    rw [← pairedWedgeApplyCLM_apply]
    conv_lhs => rw [← c.sum_repr (ψ x)]
    simp only [_root_.map_sum, _root_.map_smul, sum_apply, smul_apply, T, hL]
  simp only [hsum]
  refine integrable_finsetSum _ fun i _ ↦ (T i).integrable_comp ?_
  exact hα.integrable_smul_left_of_hasCompactSupport ((L i).continuous.comp hψ).continuousOn
    (hψc.comp_left (_root_.map_zero (L i)))
    ((tsupport_comp_subset (_root_.map_zero (L i)) ψ).trans hψs)

/-- For the test form `χ θ`, both integrands of the wedge identity are integrable, and the defect
of the identity is the wedge product with `θ` of the defect of the scalar identity for `χ`. -/
private theorem integral_pairedWedge_testFunction_smul [CompleteSpace F] [CompleteSpace G]
    (hα : LocallyIntegrableOn α Ω μ) (hβ : LocallyIntegrableOn β Ω μ) (B : F →L[ℝ] ℝ →L[ℝ] G)
    (χ : 𝓓(Ω, ℝ)) (θ : E [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k + (l + 1)) → E) :
    Integrable (fun x ↦ pairedWedge B B.continuous₂ (β x) (χ x • θ)
        (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega))) μ ∧
      Integrable (fun x ↦
        pairedWedge B B.continuous₂ (α x) (extDeriv (fun y ↦ χ y • θ) x) v) μ ∧
      pairedWedge B B.continuous₂ (∫ x, χ x • β x ∂μ +
          ∫ x, alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x)) ∂μ) θ
          (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) =
        ∫ x, pairedWedge B B.continuous₂ (β x) (χ x • θ)
            (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∂μ -
          (-1 : ℝ) ^ (k + 1) •
            ∫ x, pairedWedge B B.continuous₂ (α x) (extDeriv (fun y ↦ χ y • θ) x) v ∂μ := by
  -- Wedging with `θ` and evaluating on `v` is a continuous linear map.
  let T : (E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G :=
    pairedWedgeApplyCLM B (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) θ
  have h₁ (x : E) : pairedWedge B B.continuous₂ (β x) (χ x • θ)
      (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) = T (χ x • β x) := by
    rw [← pairedWedgeApplyCLM_apply, _root_.map_smul, _root_.map_smul, smul_apply]
  have hsign : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have h₂ (x : E) : pairedWedge B B.continuous₂ (α x) (extDeriv (fun y ↦ χ y • θ) x) v =
      (-1 : ℝ) ^ k • T (alternatizeUncurryFin ((fderiv ℝ (χ : E → ℝ) x).smulRight (α x))) := by
    rw [extDeriv_smul_const (χ.contDiff.differentiable (by simp) x), pairedWedgeApplyCLM_apply,
      pairedWedge_alternatizeUncurryFin_smulRight_apply, smul_smul, hsign, one_smul]
  have hI := χ.integrable_smul hβ
  have hI' := χ.integrable_alternatizeUncurryFin_fderiv_smulRight le_top hα
  simp only [h₁, h₂]
  refine ⟨T.integrable_comp hI, (T.integrable_comp hI').smul _, ?_⟩
  rw [integral_smul, T.integral_comp_comm hI, T.integral_comp_comm hI', smul_smul, pow_succ,
    mul_right_comm, hsign, one_mul, neg_one_smul, sub_neg_eq_add, ← _root_.map_add,
    pairedWedgeApplyCLM_apply]

/-- **Testing against forms.** If `β` is a weak exterior derivative of the `k`-form `α` on `Ω`, then
`∫ β ∧ ψ = (-1) ^ (k + 1) ∫ α ∧ dψ` for every smooth real `l`-form `ψ` compactly supported in `Ω`.
The wedge product is taken for a pairing `B` of the coefficients, and the forms of degree
`k + l + 1` are evaluated on any tuple `v` of vectors. -/
theorem HasWeakExtDerivFormOn.integral_pairedWedge [FiniteDimensional ℝ E] [CompleteSpace G]
    (h : HasWeakExtDerivFormOn μ Ω α β) (B : F →L[ℝ] ℝ →L[ℝ] G) {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω)
    (v : Fin (k + (l + 1)) → E) :
    ∫ x, pairedWedge B B.continuous₂ (β x) (ψ x)
        (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∂μ =
      (-1 : ℝ) ^ (k + 1) • ∫ x, pairedWedge B B.continuous₂ (α x) (extDeriv ψ x) v ∂μ := by
  have := h.completeSpace
  -- Expand `ψ` in a basis `c` of the constant forms; its coordinates are test functions.
  let c := Module.finBasis ℝ (E [⋀^Fin l]→L[ℝ] ℝ)
  let L i : (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (c.coord i)
  let χ i : 𝓓(Ω, ℝ) := ⟨fun x ↦ L i (ψ x), (L i).contDiff.comp hψ,
    hψc.comp_left (_root_.map_zero (L i)),
    (tsupport_comp_subset (_root_.map_zero (L i)) ψ).trans hψs⟩
  have hχ i (x : E) : χ i x = c.repr (ψ x) i :=
    -- `χ i` is the function `x ↦ L i (ψ x)`, and `L i` is the `i`-th coordinate in the basis `c`.
    show L i (ψ x) = c.repr (ψ x) i by simp [L]
  have hψx (x : E) : ψ x = ∑ i, χ i x • c i := by simp only [hχ, c.sum_repr]
  have hd (x : E) : extDeriv ψ x = ∑ i, extDeriv (fun y ↦ χ i y • c i) x := by
    have hdiff i : DifferentiableAt ℝ (fun y ↦ χ i y • c i) x :=
      ((χ i).contDiff.differentiable (by simp) x).smul_const (c i)
    rw [funext hψx, extDeriv, fderiv_fun_sum fun i _ ↦ hdiff i]
    exact _root_.map_sum (alternatizeUncurryFinCLM ℝ E ℝ) _ _
  have key i := integral_pairedWedge_testFunction_smul h.locallyIntegrableOn
    h.locallyIntegrableOn_deriv B (χ i) (c i) v
  have hterm i : ∫ x, pairedWedge B B.continuous₂ (β x) (χ i x • c i)
      (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∂μ = (-1 : ℝ) ^ (k + 1) •
        ∫ x, pairedWedge B B.continuous₂ (α x) (extDeriv (fun y ↦ χ i y • c i) x) v ∂μ := by
    have h0 := (key i).2.2
    rw [h.integral_smul (χ i), neg_add_cancel, ← pairedWedgeApplyCLM_apply, _root_.map_zero] at h0
    exact sub_eq_zero.1 h0.symm
  have hsum {m : ℕ} (η : E [⋀^Fin m]→L[ℝ] F) {j : ℕ} (ζ : _ → E [⋀^Fin j]→L[ℝ] ℝ)
      (w : Fin (m + j) → E) : pairedWedge B B.continuous₂ η (∑ i, ζ i) w =
        ∑ i : Fin (Module.finrank ℝ (E [⋀^Fin l]→L[ℝ] ℝ)),
          pairedWedge B B.continuous₂ η (ζ i) w := by
    simp only [← pairedWedgeApplyCLM_apply, _root_.map_sum, sum_apply]
  simp only [hd, hψx, hsum]
  rw [integral_finsetSum _ fun i _ ↦ (key i).1, integral_finsetSum _ fun i _ ↦ (key i).2.1,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- **The weak exterior derivative by testing against forms.** On a space of dimension `k + l + 1`
with a basis `b`, let `α` and `β` be locally integrable forms of degrees `k` and `k + 1` on `Ω` with
values in a Banach space. Then `β` is a weak exterior derivative of `α` exactly when
`∫ β ∧ ψ = (-1) ^ (k + 1) ∫ α ∧ dψ` for the real `l`-forms `ψ = χ θ`, with `χ` a test function on
`Ω` and `θ` a constant form. The wedge product is taken for a pairing `B` of the coefficients such
that `B y 1 = 0` only for `y = 0`, and the top-degree forms are evaluated on `b`. The identity then
holds for every smooth `ψ` compactly supported in `Ω`:
`HasWeakExtDerivFormOn.integral_pairedWedge`. -/
theorem hasWeakExtDerivFormOn_iff_forall_pairedWedge [CompleteSpace F] [CompleteSpace G]
    (hα : LocallyIntegrableOn α Ω μ) (hβ : LocallyIntegrableOn β Ω μ) (B : F →L[ℝ] ℝ →L[ℝ] G)
    (hB : ∀ y, B y 1 = 0 → y = 0) (b : Module.Basis (Fin (k + (l + 1))) ℝ E) :
    HasWeakExtDerivFormOn μ Ω α β ↔ ∀ (χ : 𝓓(Ω, ℝ)) (θ : E [⋀^Fin l]→L[ℝ] ℝ),
      ∫ x, pairedWedge B B.continuous₂ (β x) (χ x • θ)
          (b ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) ∂μ =
        (-1 : ℝ) ^ (k + 1) •
          ∫ x, pairedWedge B B.continuous₂ (α x) (extDeriv (fun y ↦ χ y • θ) x) b ∂μ := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine ⟨fun h χ θ ↦ ?_, fun h ↦ hasWeakExtDerivFormOn_iff.2 ⟨inferInstance, hα, hβ, fun χ ↦
    eq_neg_of_add_eq_zero_left ?_⟩⟩
  · exact h.integral_pairedWedge B (χ.contDiff.smul contDiff_const) χ.hasCompactSupport.smul_right
      ((tsupport_smul_subset_left _ _).trans χ.tsupport_subset) b
  · have hdeg : k + (l + 1) = k + 1 + l := by omega
    refine eq_zero_of_forall_pairedWedge_apply_basis_eq_zero (l := l) B hB
      (b.reindex (finCongr hdeg)) fun θ ↦ ?_
    have h0 := (integral_pairedWedge_testFunction_smul hα hβ B χ θ b).2.2
    rw [h χ θ, sub_self] at h0
    rw [← h0]
    congr 1
    ext i
    simp

end TauCeti
