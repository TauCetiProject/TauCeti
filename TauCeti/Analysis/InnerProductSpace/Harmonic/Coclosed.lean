/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-!
# Coclosed exterior derivatives are weakly harmonic

Let `A` be a one-form on an open subset `Ω` of a finite-dimensional real inner product space `E`,
with values in a real normed space and with a weak derivative `D`. Its weak exterior derivative is
the two-form `(dA)_{vw} = D x v w - D x w v`, that is `x ↦ D x - (D x).flip`. If `dA` is coclosed,
`∑ l, ∂_l (dA)_{lk} = 0` for every `k` in the sense of distributions, then `dA` is weakly harmonic:
`Δ = d d* + d* d` vanishes on a closed and coclosed form.

No second weak derivative of `A` is assumed: both the closedness of `dA` and its coclosedness are
used in distributional form.

## Main results

* `TauCeti.HasWeakFDerivOn.weaklyHarmonicOn_sub_flip`: a coclosed weak exterior derivative is
  weakly harmonic.
-/

public section

open InnerProductSpace Laplacian LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
  {A : E → E →L[ℝ] F} {D : E → E →L[ℝ] E →L[ℝ] F}

section OperatorValued

-- These shortcuts keep instance search through the nested spaces of linear maps short.
private noncomputable local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private noncomputable local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
private noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

omit [OpensMeasurableSpace E] in
/-- The weak exterior derivative `dA = D - D.flip` of a one-form is locally integrable. -/
private theorem HasWeakFDerivOn.locallyIntegrableOn_sub_flip (hD : HasWeakFDerivOn μ Ω A D) :
    LocallyIntegrableOn (fun x => D x - (D x).flip) Ω μ := by
  let Φ : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] E →L[ℝ] E →L[ℝ] F :=
    .id ℝ _ - (ContinuousLinearMap.flipₗᵢ ℝ E E F).toContinuousLinearEquiv
  exact Φ.locallyIntegrableOn_comp hD.locallyIntegrableOn_deriv

/-- The components of the distributional Laplacian of `dA = D - D.flip`. -/
private theorem HasWeakFDerivOn.integral_laplacian_smul_sub_flip_apply_apply
    (hD : HasWeakFDerivOn μ Ω A D) (φ : 𝓓(Ω, ℝ)) (v w : E) :
    (∫ x, Δ (φ : E → ℝ) x • (D x - (D x).flip) ∂μ) v w =
      ∫ x, Δ (φ : E → ℝ) x • D x v w ∂μ - ∫ x, Δ (φ : E → ℝ) x • D x w v ∂μ := by
  have hi := φ.integrable_laplacian_smul le_top hD.locallyIntegrableOn_sub_flip
  have hD' (v w : E) :=
    φ.integrable_laplacian_smul le_top (hD.locallyIntegrableOn_deriv_apply_apply v w)
  rw [ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap v),
    ← integral_sub (hD' v w) (hD' w v)]
  simp only [_root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.flip_apply, smul_sub]

end OperatorValued

/-- The Laplacian of `∂_w A_u`, as a sum over an orthonormal basis in which the derivative `∂_w`
has been moved to the test function: `⟨Δ ∂_w A_u, φ⟩ = ∑ l, ⟨∂_l A_u, ∂_l ∂_w φ⟩`. -/
private theorem HasWeakFDerivOn.integral_laplacian_smul_apply₂_eq_sum [CompleteSpace F]
    (hD : HasWeakFDerivOn μ Ω A D) (e : OrthonormalBasis ι ℝ E) (w u : E) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • D x w u ∂μ =
      ∑ l, ∫ x, lineDeriv ℝ (∂_{w} φ : 𝓓(Ω, ℝ)) x (e l) • D x (e l) u ∂μ := by
  have hu := hD.clm_comp (ContinuousLinearMap.apply ℝ F u)
  have hΔ (x : E) : Δ (φ : E → ℝ) x = ∑ l, lineDeriv ℝ (∂_{e l} φ : 𝓓(Ω, ℝ)) x (e l) := by
    rw [← TestFunction.laplacianCLM_apply, LineDeriv.laplacianCLM_eq_sum e]
    simp [TestFunction.lineDerivOp_apply]
  simp_rw [hΔ, Finset.sum_smul]
  rw [integral_finsetSum _ fun l _ => integrable_lineDeriv_smul_of_locallyIntegrableOn
    (hD.locallyIntegrableOn_deriv_apply_apply w u) _ _]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [TestFunction.lineDeriv_lineDerivOp_comm φ w (e l)]
  exact (hu.hasWeakLineDerivOn w).integral_lineDeriv_smul_comm (hu.hasWeakLineDerivOn (e l))
    (∂_{e l} φ)

/-- **A coclosed weak exterior derivative is weakly harmonic.** Let the one-form `A` have weak
derivative `D` on `Ω`, and let `e` be an orthonormal basis. If the weak exterior derivative
`dA = D - D.flip` satisfies `∑ l, ∂_l (dA)_{lk} = 0` on `Ω` for every `k`, in the sense of
distributions, then `dA` is weakly harmonic on `Ω`. -/
theorem HasWeakFDerivOn.weaklyHarmonicOn_sub_flip (hD : HasWeakFDerivOn μ Ω A D)
    (e : OrthonormalBasis ι ℝ E)
    (h : ∀ k (η : 𝓓(Ω, ℝ)), ∑ l, ∫ x, fderiv ℝ (η : E → ℝ) x (e l) •
      (D x (e l) (e k) - D x (e k) (e l)) ∂μ = 0) :
    WeaklyHarmonicOn μ Ω (fun x => D x - (D x).flip) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (fun x => D x - (D x).flip) fun _ => 0]
    exact weaklyHarmonicOn_zero
  have := hD.completeSpace
  have : CompleteSpace F := SeparatingDual.completeSpace_of_completeSpace_continuousLinearMap ℝ E F
  have hint (η : 𝓓(Ω, ℝ)) (v w u : E) :
      Integrable (fun x => lineDeriv ℝ (η : E → ℝ) x v • D x w u) μ :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hD.locallyIntegrableOn_deriv_apply_apply w u) η v
  -- The coclosedness of `dA`, with its two terms separated.
  have hco (k) (η : 𝓓(Ω, ℝ)) :
      ∑ l, ∫ x, lineDeriv ℝ (η : E → ℝ) x (e l) • D x (e l) (e k) ∂μ =
        ∑ l, ∫ x, lineDeriv ℝ (η : E → ℝ) x (e l) • D x (e k) (e l) ∂μ := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h k η]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_sub (hint η _ _ _) (hint η _ _ _)]
    simp only [smul_sub, TestFunction.lineDeriv_eq_fderiv η le_top]
  -- So `⟨Δ ∂_j A_k, φ⟩ = ∑ l, ⟨∂_k A_l, ∂_l ∂_j φ⟩`, which is symmetric in `j` and `k`.
  have hsymm (j k) (φ : 𝓓(Ω, ℝ)) : ∫ x, Δ (φ : E → ℝ) x • D x (e j) (e k) ∂μ =
      ∫ x, Δ (φ : E → ℝ) x • D x (e k) (e j) ∂μ := by
    rw [hD.integral_laplacian_smul_apply₂_eq_sum e, hD.integral_laplacian_smul_apply₂_eq_sum e,
      hco, hco]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl := hD.clm_comp (ContinuousLinearMap.apply ℝ F (e l))
    simp_rw [TestFunction.lineDeriv_lineDerivOp_comm φ _ (e l)]
    exact (hl.hasWeakLineDerivOn (e k)).integral_lineDeriv_smul_comm (hl.hasWeakLineDerivOn (e j))
      (∂_{e l} φ)
  refine weaklyHarmonicOn_iff.2 ⟨hD.locallyIntegrableOn_sub_flip, fun φ => ?_⟩
  refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun j => ?_)
  refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun k => ?_)
  simpa [sub_eq_zero, hsymm j k φ] using
    hD.integral_laplacian_smul_sub_flip_apply_apply φ (e j) (e k)

end TauCeti
