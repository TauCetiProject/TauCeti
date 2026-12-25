/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ModelSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Straight geodesics for metrics satisfying the radial Gauss identity

Suppose a Riemannian metric on a normed space satisfies `g_x(x, w) = g_0(x, w)`
for every `x` and `w`. The rays from zero are geodesics, the exponential map at zero is
the identity under the model identification, and the entire tangent space is a normal domain.
`expDomain_zero_eq_univ_of_gauss` gives the domain statement independently of the normal-domain
structure.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
-/

public noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)]

section COne

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)]

private theorem christoffelSecondKind_smul_self_of_gauss
    (hgauss : ∀ x w, metricCoeff E x x w = metricCoeff E 0 x w) (v : E) (t : ℝ) :
    christoffelSecondKind (metricCoeff E) (t • v) v v = 0 := by
  have hg : ContDiff ℝ 1 (metricCoeff E) := contDiff_metricCoeff
  have hd (x d w : E) :
      fderiv ℝ (metricCoeff E) x d x w + metricCoeff E x d w = metricCoeff E 0 d w := by
    have h := fderiv_bilin_apply (c := metricCoeff E) (A := id) (B := fun _ ↦ w)
      ((hg.differentiable one_ne_zero).differentiableAt (x := x))
      differentiableAt_id (differentiableAt_const w) d
    have heq : (fun y ↦ metricCoeff E y (id y) w) = (metricCoeff E 0).flip w :=
      funext fun y ↦ hgauss y w
    rw [heq, ContinuousLinearMap.fderiv] at h
    simpa only [ContinuousLinearMap.flip_apply, id_eq, fderiv_id,
      ContinuousLinearMap.id_apply, fderiv_const_apply, map_zero, zero_apply, add_zero] using h.symm
  have hdiag (x : E) : christoffelSecondKind (metricCoeff E) x x x = 0 := by
    have h₁ (w : E) : fderiv ℝ (metricCoeff E) x x x w = 0 := by
      have h := hd x x w
      rwa [hgauss, add_eq_right] at h
    have h₂ (w : E) : fderiv ℝ (metricCoeff E) x w x x = 0 := by
      have h := hd x w x
      rw [metricCoeff_comm x w x, hgauss, metricCoeff_comm 0 x w, add_eq_right] at h
      exact h
    have hfirst : christoffelFirstKind (metricCoeff E) x x x = 0 := by
      ext w
      simp only [christoffelFirstKind_apply, h₁, h₂, add_zero, sub_zero, zero_div, zero_apply]
    rw [christoffelSecondKind_apply, hfirst, map_zero]
  have hΓ : Continuous (christoffelSecondKind (metricCoeff E)) :=
    (contDiff_christoffelSecondKind_metricCoeff (m := 1) (n := 0) (E := E) (by simp)).continuous
  have hc : Continuous (fun s : ℝ ↦ christoffelSecondKind (metricCoeff E) (s • v) v v) :=
    ((hΓ.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).clm_apply
      continuous_const
  have heq : (fun s : ℝ ↦ christoffelSecondKind (metricCoeff E) (s • v) v v) = fun _ ↦ 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc continuous_const
    intro s hs
    have hs' : s ≠ 0 := hs
    simpa only [map_smul, smul_apply, smul_eq_zero_iff_right hs'] using hdiag (s • v)
  exact congrFun heq t

/-- For a metric satisfying the radial Gauss identity, every straight ray from zero is
a geodesic with its prescribed initial velocity, for all real parameters. -/
theorem isGeodesicCurveOnFrom_smul_of_gauss
    (hgauss : ∀ x w, metricCoeff E x x w = metricCoeff E 0 x w) (v : E) :
    IsGeodesicCurveOnFrom 𝓘(ℝ, E) (fun t : ℝ ↦ t • v) univ 0 v := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have hderiv : deriv (fun t : ℝ ↦ t • v) = fun _ : ℝ ↦ v := funext fun t ↦ (hline t).deriv
  refine ⟨?_, mem_univ 0, ?_⟩
  · rw [isGeodesicCurveOn_iff_chart (I := 𝓘(ℝ, E)) uniqueDiffOn_univ]
    refine ⟨?_, fun t _ ↦ ?_⟩
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      fun_prop
    · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
        derivWithin_univ, hderiv, deriv_const',
        Module.Basis.christoffelMap_leviCivita_eq_christoffelSecondKind,
        christoffelSecondKind_smul_self_of_gauss hgauss, add_zero]
  · apply TotalSpace.ext
    · simp
    · refine heq_of_eq ?_
      rw [curveVelocityWithin_eq_derivWithin, derivWithin_univ, hderiv]

end COne

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)]
  (hgauss : ∀ x w, metricCoeff E x x w = metricCoeff E 0 x w)

include hgauss

/-- The maximal geodesic starting at zero for a smooth metric satisfying the radial Gauss
identity is the straight ray with the given initial velocity. -/
theorem maximalGeodesic_zero_eq_smul_of_gauss (v : TangentSpace 𝓘(ℝ, E) (0 : E)) (t : ℝ) :
    maximalGeodesic 𝓘(ℝ, E) E (0 : E) v t = t • (v : E) :=
  IsGeodesicCurveOnFrom.eq_maximalGeodesic_of_univ
    (isGeodesicCurveOnFrom_smul_of_gauss hgauss (v : E)) t

/-- The exponential map at zero for a smooth metric satisfying the radial Gauss identity is
the identity in the model coordinates. -/
theorem riemannianExp_zero_eq_id_of_gauss :
    riemannianExp 𝓘(ℝ, E) E (0 : E) = (id : E → E) := by
  funext v
  rw [riemannianExp_def, maximalGeodesic_zero_eq_smul_of_gauss hgauss]
  exact one_smul ℝ (v : E)

/-- For a smooth metric satisfying the radial Gauss identity, the exponential map at zero
is defined on its entire tangent space. -/
theorem expDomain_zero_eq_univ_of_gauss : expDomain 𝓘(ℝ, E) E (0 : E) = univ := by
  apply eq_univ_of_forall
  intro v
  rw [mem_expDomain_iff]
  have h := isGeodesicCurveOnFrom_smul_of_gauss hgauss (v : E)
  exact h.subset_geodesicInterval_of_isPreconnected isPreconnected_univ (mem_univ 1)

/-- For a smooth metric satisfying the radial Gauss identity, the whole tangent space at zero
is a normal domain. -/
theorem isNormalDomain_univ_zero_of_gauss :
    IsNormalDomain 𝓘(ℝ, E) E (0 : E) univ := by
  have hdom := expDomain_zero_eq_univ_of_gauss hgauss
  have hexp := riemannianExp_zero_eq_id_of_gauss hgauss
  refine ⟨isOpen_univ, mem_univ 0, convex_univ.starConvex (mem_univ 0), ?_, ?_, ?_⟩
  · simp only [hdom, Subset.rfl]
  · exact hexp.symm ▸ Function.injective_id.injOn
  · let e := tangentSpaceCastModel 𝓘(ℝ, E) (0 : E)
    -- The tangent cast at zero is the identity on the underlying model space.
    have he : riemannianExp 𝓘(ℝ, E) E (0 : E) = ⇑e := hexp.trans (funext fun _ ↦ rfl)
    rw [he]
    exact e.toDiffeomorph.isLocalDiffeomorph.isLocalDiffeomorphOn univ

end TauCeti.Manifold
