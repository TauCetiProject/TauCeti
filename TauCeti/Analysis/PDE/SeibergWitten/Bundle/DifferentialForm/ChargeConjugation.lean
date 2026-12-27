/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SelfDualQuadraticTwoForm

/-!
# Charge conjugation and self-dual two-forms

Let `s` be a `Spinᶜ` structure of rank four and `s'` its charge conjugate. The two structures have
the same orthonormal frames, so the bundles `Λ⁺_s` and `Λ⁺_{s'}` of self-dual two-forms, although
associated to different principal bundles, have the same underlying alternating forms, and the
self-dual part of a form is the same for both. With the identity `q(j ψ) = -q(ψ)` for charge
conjugation of positive spinors, this compares the curvature equations of the two structures:

`(-η)⁺ = q(j ψ)` in `Λ⁺_{s'}` if and only if `η⁺ = q(ψ)` in `Λ⁺_s`.

## Main results

* `TauCeti.SpinCStructure.twoFormBundleEquivAlternatingForm_chargeConj_selfDualPartForm`: the
  self-dual parts for `s` and `s'` are the same form.
* `TauCeti.SpinCStructure.selfDualPartForm_chargeConj_neg_eq_quadraticTwoFormSelfDual_iff`: the
  comparison of the curvature equations at a point.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra TauCeti.CliffordAlgebra

namespace TauCeti.SpinCStructure

open TwoFormModel

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  {hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)}
  {j : W ≃ₗᵢ⋆[ℂ] W'} {hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)}

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E 4) {x : X} [FiniteDimensional ℝ (E x)]

/-- The class of a model two-vector in the frame `[p, 1]` of the charge conjugate has the same form
as its class in the frame `p` of `s`. -/
theorem twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl (p : s.P x)
    (α : TwoFormModel hQ b) :
    s.chargeConj.twoFormBundleEquivAlternatingForm hQ b x
        (AssociatedBundle.mk (P := s.chargeConj.P) SpinC (s.chargeConjInl x p) α) =
      s.twoFormBundleEquivAlternatingForm hQ b x (AssociatedBundle.mk SpinC p α) := by
  ext v
  rw [twoFormBundleEquivAlternatingForm_mk_apply, twoFormBundleEquivAlternatingForm_mk_apply,
    vectorFrame_chargeConjInl]

/-- **A `Spinᶜ` structure and its charge conjugate have the same self-dual parts**: the element
`η⁺` of `Λ⁺_{s'}` and the element `η⁺` of `Λ⁺_s` are the same alternating two-form. -/
theorem twoFormBundleEquivAlternatingForm_chargeConj_selfDualPartForm
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) :
    s.chargeConj.twoFormBundleEquivAlternatingForm hQ b x
        (s.chargeConj.selfDualTwoFormBundleInclusion o hQ b
          (s.chargeConj.selfDualPartForm o hQ b x η)) =
      s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b (s.selfDualPartForm o hQ b x η)) := by
  obtain ⟨α, rfl⟩ := (s.twoFormBundleEquivAlternatingForm hQ b x).surjective η
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  rw [selfDualTwoFormBundleInclusion_selfDualPartForm,
    selfDualTwoFormBundleInclusion_selfDualPartForm, LinearEquiv.symm_apply_apply,
    ← twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl, LinearEquiv.symm_apply_apply,
    selfDualPartTwoFormBundle_mk, selfDualPartTwoFormBundle_mk,
    twoFormBundleEquivAlternatingForm_chargeConj_mk_chargeConjInl]

/-- **Charge conjugation of the curvature equation, at a point.** For an alternating two-form `η`
and a positive spinor `ψ`, `(-η)⁺ = q(j ψ)` in `Λ⁺_{s'}` if and only if `η⁺ = q(ψ)` in `Λ⁺_s`. -/
theorem selfDualPartForm_chargeConj_neg_eq_quadraticTwoFormSelfDual_iff
    (η : E x [⋀^Fin 2]→L[ℝ] ℝ) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.chargeConj.selfDualPartForm o hQ b x (-η) =
        s.chargeConj.quadraticTwoFormSelfDual o hQ b ρ' hρ'
          (s.halfSpinorBundleChargeConjEquiv o hQ b hρ hρ' j hj (map_one _) x ψ) ↔
      s.selfDualPartForm o hQ b x η = s.quadraticTwoFormSelfDual o hQ b ρ hρ ψ := by
  -- Compare both sides as alternating two-forms on `E x`.
  have hinj (t : SpinCStructure F E 4) : Function.Injective fun a ↦
      t.twoFormBundleEquivAlternatingForm hQ b x (t.selfDualTwoFormBundleInclusion o hQ b a) :=
    (t.twoFormBundleEquivAlternatingForm hQ b x).injective.comp
      (t.selfDualTwoFormBundleInclusion_injective x)
  rw [← (hinj s.chargeConj).eq_iff, ← (hinj s).eq_iff]
  simp only [map_neg,
    twoFormBundleEquivAlternatingForm_chargeConj_selfDualPartForm,
    selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
    twoFormBundleEquivAlternatingForm_twoFormEquiv,
    quadraticTwoForm_halfSpinorBundleChargeConjEquiv, neg_inj]

end TauCeti.SpinCStructure
