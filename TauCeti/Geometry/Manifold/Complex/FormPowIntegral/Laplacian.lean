/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Integral
public import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction
public import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
import TauCeti.Geometry.Manifold.Complex.EigenvalueFunction.Trace
import TauCeti.Geometry.Manifold.DeRham.Wedge

/-!
# The integral of the complex Laplacian

Let `X` be a compact complex manifold of dimension `n` with a Hermitian metric `κ`. The complex
Laplacian `Δ_κ u = tr_κ(i∂∂bar u)` of a real `C²` function `u` satisfies
`(Δ_κ u) κ^n = n i∂∂bar u ∧ κ^(n-1)` at every point, so that integrating by parts gives

`∫ (Δ_κ u) κ^n = n ∫ u · i∂∂bar(κ^(n-1))`

(`TauCeti.SmoothTwoForm.Compatible.formPowIntegral_complexLaplacian_eq`, with `n = m + 1`). The
right side vanishes when `κ` is closed, that is, in the Kähler case
(`TauCeti.SmoothTwoForm.Compatible.formPowIntegral_complexLaplacian_eq_zero`). For a metric which
is not closed the integral of a Laplacian need not vanish.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.isOfType_ofReal_wedgePow`: the powers `κ^m` of a Hermitian
  metric have type `(m,m)`.
* `TauCeti.SmoothTwoForm.Compatible.complexLaplacian_smul_wedgePow_apply`: the pointwise identity.
* `TauCeti.SmoothTwoForm.Compatible.formPowIntegral_complexLaplacian_eq`: the integral of the
  complex Laplacian.
* `TauCeti.SmoothTwoForm.Compatible.formPowIntegral_complexLaplacian_eq_zero`: it vanishes for a
  closed metric.

## References

* G. Székelyhidi, *Fully non-linear elliptic equations on compact Hermitian manifolds*,
  J. Differential Geom. 109 (2018), Section 2.
-/

public section

noncomputable section

open Complex Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {κ : SmoothTwoForm 𝓘(ℝ, E) X} {u : X → ℝ}

/-- The integral `∫_X g·κ^n`, with the complex dimension of `X` named `n`. -/
theorem formPowIntegral_eq_integralTopForm_reindex [FiniteDimensional ℂ E]
    (κ : SmoothTwoForm 𝓘(ℝ, E) X) (g : X → ℝ)
    {n : ℕ} (hn : finrank ℂ E = n) :
    formPowIntegral κ g = integralTopForm ((complexManifoldOrientation E X).reindex
      (finCongr (congrArg (2 * ·) hn))) (fun x ↦ g x • (SmoothForm.wedgePow κ n).val x) := by
  subst hn
  rw [formPowIntegral_def, finCongr_refl, Manifold.Orientation.reindex_refl]

namespace SmoothTwoForm

/-- The powers of a Hermitian metric have type `(m,m)`. -/
theorem Compatible.isOfType_ofReal_wedgePow (hκ : κ.Compatible (ofComplexManifold E X)) (m : ℕ) :
    (SmoothForm.mapCoeff ofRealCLM (SmoothForm.wedgePow κ m)).IsOfType
      (ofComplexManifold E X) m m :=
  (SmoothForm.isOfType_ofReal_one_one fun x v w ↦
    (SmoothBundleForm.eval₂_apply κ x _ _).symm.trans ((hκ.invariant.apply x v w).trans
      (SmoothBundleForm.eval₂_apply κ x v w))).ofReal_wedgePow m

/-- **The complex Laplacian against the volume form**: on a complex manifold of dimension `m + 1`
with a Hermitian metric `κ`, `(Δ_κ u) κ^(m+1) = (m + 1) i∂∂bar u ∧ κ^m` at a point where `u` is
`C²`. -/
theorem Compatible.complexLaplacian_smul_wedgePow_apply
    (hκ : κ.Compatible (ofComplexManifold E X)) {m : ℕ} (hm : finrank ℂ E = m + 1) {x : X}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u x) :
    complexLaplacian E κ u x • (SmoothForm.wedgePow κ (m + 1)).val x =
      (m + 1) • RoughForm.wedge (SmoothForm.wedgePow κ m).val (ddbarForm E u) x := by
  rw [hκ.nsmul_wedge_wedgePow_apply hm (ddbarForm_apply_I_smul u x), complexLaplacian_def]
  congr 2
  funext j
  rw [← relEigenvalueFunction_add_ddbarForm κ 0 hu, zero_add]

variable [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]

/-- **The integral of the complex Laplacian.** On a compact complex manifold of dimension `m + 1`
with a Hermitian metric `κ`, a real `C²` function `u` satisfies
`∫ (Δ_κ u) κ^(m+1) = (m + 1) ∫ u · i∂∂bar(κ^m)`. -/
theorem Compatible.formPowIntegral_complexLaplacian_eq
    (hκ : κ.Compatible (ofComplexManifold E X)) {m : ℕ} (hm : finrank ℂ E = m + 1)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    formPowIntegral κ (complexLaplacian E κ u) = (m + 1) *
      integralTopForm ((complexManifoldOrientation E X).reindex
          (finCongr (show 2 * finrank ℂ E = 2 * m + 2 by omega)))
        (fun x ↦ u x • ((ofComplexManifold E X).iDelDelBar (SmoothForm.wedgePow κ m)).val x) := by
  rw [formPowIntegral_eq_integralTopForm_reindex κ _ hm,
    ← integralTopForm_ddbarForm_wedge _ hu (hκ.isOfType_ofReal_wedgePow m)
      (isClosed_tsupport _).isCompact, integralTopForm_reindex_finCongr (Nat.add_comm (2 * m) 2)]
  have h : (fun x ↦ complexLaplacian E κ u x • (SmoothForm.wedgePow κ (m + 1)).val x) =
      ((m : ℝ) + 1) • LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm 𝓘(ℝ, E) X ℝ q)
        (Nat.add_comm (2 * m) 2).symm
        ((ddbarForm E u).wedge (SmoothForm.wedgePow κ m).val) := by
    funext x
    refine (hκ.complexLaplacian_smul_wedgePow_apply hm (hu x)).trans ?_
    ext v
    rw [Pi.smul_apply, _root_.smul_apply, _root_.smul_apply, RoughForm.cast_apply,
      RoughForm.wedge_comm, Even.neg_one_pow ⟨2 * m, by ring⟩]
    simp
  rw [h]
  exact integralTopForm_smul _ _ _

/-- **The integral of the complex Laplacian vanishes in the Kähler case.** On a compact complex
manifold with a closed Hermitian metric `κ`, `∫ (Δ_κ u) κ^n = 0` for every real `C²` function
`u`. -/
theorem Compatible.formPowIntegral_complexLaplacian_eq_zero
    (hκ : κ.Compatible (ofComplexManifold E X)) (hdκ : κ.IsClosed)
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u) :
    formPowIntegral κ (complexLaplacian E κ u) = 0 := by
  rcases Nat.eq_zero_or_eq_succ_pred (finrank ℂ E) with h0 | hm
  · have : IsEmpty (Fin (finrank ℂ E)) := by rw [h0]; infer_instance
    have h : complexLaplacian E κ u = 0 := funext fun x ↦ by simp [complexLaplacian_def]
    rw [h, formPowIntegral_zero]
  · rw [hκ.formPowIntegral_complexLaplacian_eq hm hu, iDelDelBar_eq_zero_of_mem_closedForms
      (SmoothForm.wedgePow_mem_closedForms (SmoothForm.mem_closedForms_iff_isClosed.2 hdκ) _)]
    have h : (fun x ↦ u x • (0 : SmoothForm 𝓘(ℝ, E) X ℝ (2 * (finrank ℂ E).pred + 2)).val x) =
        0 := funext fun x ↦ smul_zero (u x)
    rw [h, integralTopForm_zero, mul_zero]

end SmoothTwoForm

end TauCeti
