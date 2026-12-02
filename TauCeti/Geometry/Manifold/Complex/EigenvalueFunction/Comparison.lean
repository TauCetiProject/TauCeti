/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FullyNonlinear.AdmissiblePair
public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
import TauCeti.Analysis.Convex.SpectralFunction.Monotone

/-!
# Pointwise comparison for complex Hessian operators

At a local maximum of `ψ - φ`, the Levi form of the difference is nonpositive, so each
eigenvalue of `α + i ∂∂bar ψ` is bounded above by the corresponding eigenvalue of
`α + i ∂∂bar φ`. A differentiable function with nonnegative coordinate derivatives preserves
the inequality on an open domain stable under adding the positive orthant.

* `TauCeti.SmoothTwoForm.Compatible.relEigenvalueFunction_le_of_isLocalMax_sub` compares the
  eigenvalue vectors.
* `Compatible.apply_relEigenvalueFunction_le_of_isLocalMax_sub_of_nonneg_partials`
  compares their values under any such function.
* `TauCeti.SmoothTwoForm.Compatible.apply_relEigenvalueFunction_le_of_isLocalMax_sub` compares
  their values under an admissible function.
-/

public section

open Complex Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {α : RoughForm 𝓘(ℝ, E) X ℝ 2} {φ ψ : X → ℝ} {x : X}

/-- At a local maximum of `ψ - φ`, each relative eigenvalue for `ψ` is at most the
corresponding relative eigenvalue for `φ`. -/
theorem Compatible.relEigenvalueFunction_le_of_isLocalMax_sub
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ x)
    (hmax : IsLocalMax (ψ - φ) x) :
    relEigenvalueFunction E κ α ψ x ≤ relEigenvalueFunction E κ α φ x := by
  have hκinv := hκ.invariant.apply_I_smul_I_smul x
  rw [relEigenvalueFunction_def, relEigenvalueFunction_def,
    ← coe_twoFormSesqForm hκinv, ← coe_ddbarSesqForm (φ := ψ) hα,
    ← coe_ddbarSesqForm (φ := φ) hα]
  refine relEigenvalueVector_mono (isSymm_twoFormSesqForm hκinv)
    (fun _ ↦ hκ.re_twoFormSesqForm_apply_self_pos x)
    (isSymm_ddbarSesqForm hα hψ) (isSymm_ddbarSesqForm hα hφ) fun v ↦ ?_
  have hlevi := re_manifoldLeviForm_apply_self_nonpos_of_isLocalMax (f := ψ - φ) (hψ.sub hφ) hmax v
  rw [sub_eq_add_neg, manifoldLeviForm_add (g := -φ) hψ hφ.neg, manifoldLeviForm_neg] at hlevi
  simp only [LinearMap.add_apply, LinearMap.neg_apply, add_re, neg_re] at hlevi
  -- For complex forms the generic real part is `Complex.re`.
  change (ddbarSesqForm E ψ hα v v).re ≤ (ddbarSesqForm E φ hα v v).re
  simp only [ddbarSesqForm_apply, ddbarHermitianForm_def, two_mul, add_re]
  linarith

/-- At a local maximum of `ψ - φ`, comparison of the relative spectra is preserved by a
differentiable function with nonnegative coordinate derivatives. Openness and stability under
positive increments put the larger spectrum in the domain once the smaller spectrum belongs. -/
theorem Compatible.apply_relEigenvalueFunction_le_of_isLocalMax_sub_of_nonneg_partials
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ x)
    (hmax : IsLocalMax (ψ - φ) x) {Γ : Set (Fin (finrank ℂ E) → ℝ)}
    {f : (Fin (finrank ℂ E) → ℝ) → ℝ}
    (hΓo : IsOpen Γ)
    (hΓ : ∀ μ ∈ Γ, ∀ d : Fin (finrank ℂ E) → ℝ, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hf : DifferentiableOn ℝ f Γ)
    (hf' : ∀ μ ∈ Γ, ∀ i, 0 ≤ fderiv ℝ f μ (Pi.single i 1))
    (hψΓ : relEigenvalueFunction E κ α ψ x ∈ Γ) :
    f (relEigenvalueFunction E κ α ψ x) ≤ f (relEigenvalueFunction E κ α φ x) :=
  le_of_le_of_forall_fderiv_single_nonneg hΓo hΓ hf hf' hψΓ
    (hκ.relEigenvalueFunction_le_of_isLocalMax_sub hα hφ hψ hmax)

/-- At a local maximum of `ψ - φ`, an elliptic admissible function evaluated on the relative
spectrum for `ψ` is bounded above by its value for `φ`. Membership of the former spectrum in the
domain suffices, since stability under positive increments and openness imply upward closure. -/
theorem Compatible.apply_relEigenvalueFunction_le_of_isLocalMax_sub
    (hκ : κ.Compatible (SmoothAlmostComplexStructure.ofComplexManifold E X))
    (hα : ∀ u v : E, α x ![I • u, I • v] = α x ![u, v])
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ x)
    (hmax : IsLocalMax (ψ - φ) x) {Γ : Set (Fin (finrank ℂ E) → ℝ)}
    {f : (Fin (finrank ℂ E) → ℝ) → ℝ}
    (hf : IsAdmissiblePair Γ f)
    (hΓ : ∀ μ ∈ Γ, ∀ d : Fin (finrank ℂ E) → ℝ, (∀ i, 0 < d i) → μ + d ∈ Γ)
    (hψΓ : relEigenvalueFunction E κ α ψ x ∈ Γ) :
    f (relEigenvalueFunction E κ α ψ x) ≤ f (relEigenvalueFunction E κ α φ x) :=
  hκ.apply_relEigenvalueFunction_le_of_isLocalMax_sub_of_nonneg_partials hα hφ hψ hmax
    hf.isAdmissibleCone.isOpen hΓ (hf.contDiffOn.differentiableOn (by decide))
    (fun _ hμ i ↦ (hf.fderiv_single_pos hμ i).le) hψΓ

end TauCeti.SmoothTwoForm
