/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.KahlerMetric.Ricci
public import TauCeti.Geometry.Manifold.Instances.ComplexTorus.Kahler

/-!
# Flat complex tori are Ricci flat

Let `E` be a finite-dimensional complex vector space and `L` a discrete subgroup. A symplectic form
`σ` on `E` compatible with multiplication by `i` induces a Kähler form on `E / L`
(`Submodule.isKahler_orbitRelQuotientSymplecticForm_iff`), the fundamental form of the flat metric
`σ(v, i w)`. In the coordinates given by the projection `E → E / L`, the matrix of this metric is
constant, so its Ricci form `-i∂∂bar log det H` vanishes.

## Main results

* `Submodule.ricciForm_eq_zero_of_fundamentalForm_eq`: the Ricci form of a flat metric on `E / L`
  is zero.

## References

* D. H. Phong, J. Song and J. Sturm, *Complex Monge–Ampère equations*, Section 2 (whose Ricci form
  is half of the one here).
-/

public section

open Function TauCeti Module
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-- **Flat complex tori are Ricci flat.** If the fundamental form of a Hermitian metric on `E / L`
is induced by a constant form `σ` on `E`, then the Ricci form of the metric is zero. -/
theorem ricciForm_eq_zero_of_fundamentalForm_eq
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun x : AddAction.orbitRel.Quotient L E ↦ TangentSpace 𝓘(ℝ, E) x)}
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {σ : SymplecticForm E} (hσ : g.fundamentalForm hg = L.orbitRelQuotientSymplecticForm σ) :
    g.ricciForm hg = 0 := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  obtain ⟨z, rfl⟩ := _root_.Quotient.mk_surjective x
  let ψ : E → AddAction.orbitRel.Quotient L E := _root_.Quotient.mk (AddAction.orbitRel L E)
  have hψ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ :=
    (isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, E)) (n := ∞)).contMDiff
  have hd (y : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ y = ContinuousLinearMap.id ℝ E :=
    L.mfderiv_orbitRelQuotient_mk y
  -- The matrix of the metric in the coordinates `ψ` is constant.
  have hM (y : E) : g.metricMatrix (finBasis ℂ E) ψ y = Matrix.of fun j k ↦
      ⟨σ (finBasis ℂ E j) (Complex.I • finBasis ℂ E k), σ (finBasis ℂ E j) (finBasis ℂ E k)⟩ := by
    ext j k
    have hω (a b : E) : (L.orbitRelQuotientSymplecticForm σ).val (ψ y) ![a, b] = σ a b :=
      (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans
        (L.eval₂_orbitRelQuotientSymplecticForm_mk σ y a b)
    rw [g.metricMatrix_apply_eq_twoFormHermitianForm hg _ (hψ.mdifferentiable (by simp) y), hd, hσ]
    exact (twoFormHermitianForm_def _ _).trans (congrArg₂ Complex.mk (hω _ _) (hω _ _))
  have hconst : g.logDet (finBasis ℂ E) ψ = fun _ ↦ g.logDet (finBasis ℂ E) ψ 0 := by
    funext y
    rw [g.logDet_def, g.logDet_def, hM, hM]
  have h := Bundle.ContMDiffRiemannianMetric.ricciForm_apply_mfderiv hg (finBasis ℂ E) (hψ z)
    (by rw [hd]; exact injective_id) v w
  rw [hconst, ddbarForm_const, hd] at h
  rw [SmoothBundleForm.eval₂_apply]
  refine h.trans ?_
  simp

end Submodule
