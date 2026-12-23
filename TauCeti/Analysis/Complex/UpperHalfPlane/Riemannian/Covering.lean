/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry.Orientation
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# Based comparison of local isometric coverings of the upper half-plane

A local Riemannian isometry `p : ℍ → X` and a Riemannian covering `q : ℍ → X`
have a based comparison; completeness of `ℍ` makes it an isometry. If their
real differentials have compatible orientation signs at the chosen basepoints, this comparison
is the action of an element of `PSL(2, ℝ)`.

## Main results

* `TauCeti.UpperHalfPlane.existsUnique_psl_comp_eq`: the unique based `PSL(2, ℝ)` comparison
  when the relative differential preserves orientation.

The target need not carry a chosen orientation or a distance realizing its Riemannian metric.

## References

Mathematical analogues in Lean Low-Dimensional Topology include the
[based analytic comparison of universal covers](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Riemann/AnalyticLifting.lean#L108)
and the
[comparison of uniformizing covers by a Möbius isometry](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/UniformizationCoveringIsometry.lean#L21).
The reference development is released under the
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

noncomputable section

open Bundle Manifold UpperHalfPlane
open scoped Manifold MatrixGroups ContDiff

namespace TauCeti.UpperHalfPlane

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold J ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  {p q : ℍ → X} {a b : ℍ}

/-- A local Riemannian isometry and a local isometric covering out of `ℍ`, with matching
basepoints and compatible orientation signs, differ by a unique based element of `PSL(2, ℝ)`.

The orientation hypothesis is positivity of the determinant of the relative differential
`(dq_b)⁻¹ ∘ dp_a`. The equal target fibers are identified explicitly; the source tangent
spaces are read in the canonical inclusion coordinates of `ℍ`. Thus this condition requires
no orientation or frame on the target and also allows both covering maps to reverse orientation. -/
theorem existsUnique_psl_comp_eq
    (hq : IsCoveringMap q)
    (hp' : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) J p)
    (hq' : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) J q) (hab : p a = q b)
    (horient : 0 < ((tangentSpaceCastModel 𝓘(ℝ, ℂ) b).toContinuousLinearMap ∘L
      (mfderiv 𝓘(ℝ, ℂ) J q b).inverse ∘L
      (tangentSpaceCast J (p a) (q b)).toContinuousLinearMap ∘L
      mfderiv 𝓘(ℝ, ℂ) J p a ∘L
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) a).symm.toContinuousLinearMap).det) :
    ∃! g : PSL(2, ℝ), g • a = b ∧ ∀ z, q (g • z) = p z := by
  obtain ⟨F, hFa, hF⟩ := hp'.exists_riemannianIsometry_comp_eq hq hq' hab
  have hderiv : fderiv ℝ (fun w : ℂ ↦ (F (ofComplex w) : ℂ)) a =
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) b).toContinuousLinearMap ∘L
        (mfderiv 𝓘(ℝ, ℂ) J q b).inverse ∘L
        (tangentSpaceCast J (p a) (q b)).toContinuousLinearMap ∘L
        mfderiv 𝓘(ℝ, ℂ) J p a ∘L
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) a).symm.toContinuousLinearMap := by
    rw [← hFa, ← hF]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Function.comp_apply, tangentSpaceCast_self]
    rw [mfderiv_comp_apply a (hq'.mdifferentiableAt (F a))
      (F.isLocalRiemannianIsometry.mdifferentiableAt a),
      (hq'.isInvertible_mfderiv (F a)).inverse_apply_self]
    have hchart : ⇑(extChartAt 𝓘(ℝ, ℂ) (F a)) = _root_.UpperHalfPlane.coe := by simp
    have hcoordMap : extChartAt 𝓘(ℝ, ℂ) (F a) ∘ F ∘ ofComplex =
        (fun w : ℂ ↦ (F (ofComplex w) : ℂ)) := by
      funext w
      simp only [hchart, Function.comp_apply]
    have hcoord := a.tangentSpaceCastModel_mfderiv_apply
      (F.isLocalRiemannianIsometry.mdifferentiableAt a)
      ((tangentSpaceCastModel 𝓘(ℝ, ℂ) a).symm v)
    rw [hcoordMap, ContinuousLinearEquiv.apply_symm_apply] at hcoord
    exact hcoord.symm
  obtain ⟨g, hg⟩ := ((IsometryClass.isometry F).exists_psl_smul_eq_iff_det_fderiv_pos a).mpr
    (by rwa [hderiv])
  refine ⟨g, ⟨(hg a).trans hFa, fun z ↦ ?_⟩, fun k hk ↦ ?_⟩
  · rw [hg z]
    exact congrFun hF z
  · apply eq_of_smul_eq_smul (α := ℍ)
    have heq : (k • · : ℍ → ℍ) = F :=
      hq.eq_of_comp_eq (by fun_prop) F.continuous
        (by funext z; exact (hk.2 z).trans (congrFun hF z).symm) a
        (hk.1.trans hFa.symm)
    intro z
    exact (congrFun heq z).trans (hg z).symm

end TauCeti.UpperHalfPlane
