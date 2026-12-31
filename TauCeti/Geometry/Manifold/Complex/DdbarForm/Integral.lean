/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Twisted
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Real

/-!
# Integration by parts for `i∂∂bar`

Let `X` be an oriented complex manifold of real dimension `k + 2`, let `u` be a real `C²` function
and let `Θ` be a compactly supported smooth real `k`-form of type `(p,p)`. This file proves

`∫ i∂∂bar u ∧ Θ = ∫ u · i∂∂bar Θ`

(`TauCeti.integralTopForm_ddbarForm_wedge`). For `k = 2(n - 1)` and `Θ = ω^(n-1)`, a power of a
Hermitian metric, it computes the integral of the complex Laplacian of `u`
(`TauCeti.SmoothTwoForm.Compatible.formPowIntegral_complexLaplacian_eq`, in
`TauCeti.Geometry.Manifold.Complex.FormPowIntegral.Laplacian`).

The proof integrates by parts twice. Since `i∂∂bar u = d(d^c_J u)` for the twisted differential
`d^c_J u = -(1/2) du ∘ J` (`TauCeti.ddbarForm_eq_mextDeriv_twistedDifferential`), Stokes's theorem
gives `∫ i∂∂bar u ∧ Θ = ∫ d^c_J u ∧ dΘ`. The integration by parts for the twisted differential
(`TauCeti.SmoothAlmostComplexStructure.integralTopForm_twistedDifferential_wedge_eq`) turns this
into `(1/2) ∫ u d((-J)^* dΘ)`, and `d((-J)^* dΘ) = 2 i∂∂bar Θ` because `Θ` has type `(p,p)`. Only
first derivatives of the one-form `d^c_J u` occur, so `u` need only be `C²`.

## Main results

* `TauCeti.integralTopForm_ddbarForm_wedge`: `∫ i∂∂bar u ∧ Θ = ∫ u · i∂∂bar Θ`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005.
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 16.11 (Stokes' theorem).
-/

public section

noncomputable section

open Complex
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [SigmaCompactSpace X] {k p : ℕ}

/-- **Integration by parts for `i∂∂bar`.** On an oriented complex manifold of real dimension
`k + 2`, a real `C²` function `u` and a compactly supported smooth real `k`-form `Θ` of type `(p,p)`
satisfy

`∫ i∂∂bar u ∧ Θ = ∫ u · i∂∂bar Θ`.

The wedge has degree `2 + k`, and is integrated against the orientation reindexed to that
degree. -/
theorem integralTopForm_ddbarForm_wedge (o : Manifold.Orientation 𝓘(ℝ, E) X (Fin (k + 2)))
    {u : X → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) {Θ : SmoothForm 𝓘(ℝ, E) X ℝ k}
    (hΘ : (SmoothForm.mapCoeff ofRealCLM Θ).IsOfType (ofComplexManifold E X) p p)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) Θ.val)) :
    integralTopForm (o.reindex (finCongr (Nat.add_comm k 2))) ((ddbarForm E u).wedge Θ.val) =
      integralTopForm o (fun x ↦ u x • ((ofComplexManifold E X).iDelDelBar Θ).val x) := by
  set J := ofComplexManifold E X
  have hη : IsSmoothForm 𝓘(ℝ, E) 1 (J.twistedDifferential u) :=
    J.isSmoothForm_twistedDifferential_of_le (by simp) (by norm_num) hu
  -- Move one derivative off `d(d^c_J u) = i∂∂bar u`.
  have h₁ := integralTopForm_wedge_mextDeriv (j := 1) (k := k)
    (o.reindex (finCongr (Nat.add_comm (k + 1) 1))) hη (Θ.isSmoothForm.of_le (by simp)) hc
  -- Move the other derivative off `d^c_J u`.
  have hdc : IsCompact (_root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (mextDerivₗ 𝓘(ℝ, E) k Θ).val) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (by
      rw [mextDerivₗ_apply]
      exact RoughForm.tsupport_mextDeriv_subset _)
  have h₂ := J.integralTopForm_twistedDifferential_wedge_eq o (hu.of_le (by norm_num))
    ((mextDerivₗ 𝓘(ℝ, E) k Θ).isSmoothForm.of_le (by simp)) hdc
  have hd : mextDeriv (J.twistedDifferential u) = ddbarForm E u :=
    funext fun x ↦ (ddbarForm_eq_mextDeriv_twistedDifferential (hu x)).symm
  rw [hΘ.mextDeriv_compContinuousLinearMap_neg_mextDerivₗ_eq_two_smul_iDelDelBar_ofComplexManifold,
    mextDerivₗ_apply, h₁, hd] at h₂
  have h₃ : (fun x ↦ u x • ((2 : ℝ) • (J.iDelDelBar Θ).val) x) =
      (2 : ℝ) • (fun x ↦ u x • (J.iDelDelBar Θ).val x) :=
    funext fun x ↦ by
      rw [Pi.smul_apply, Pi.smul_apply]
      exact smul_comm _ _ _
  rw [h₃, integralTopForm_smul, inv_mul_cancel_left₀ two_ne_zero] at h₂
  refine Eq.trans ?_ h₂
  rw [show ((-1 : ℝ) ^ (1 + 1)) = 1 by norm_num, one_mul,
    Manifold.Orientation.reindex_reindex]
  -- The composite `(finCongr _).trans (finCongr _)` and `finCongr (Nat.add_comm k 2)` agree as
  -- equivalences between the same `Fin` types (the degrees `1 + 1 + k` and `2 + k` coincide by
  -- evaluating `1 + 1 = 2`), which `congr` closes.
  congr 1

end TauCeti
