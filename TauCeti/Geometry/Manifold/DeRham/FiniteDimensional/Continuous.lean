/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The de Rham class of a continuous family of closed one-forms is continuous

Let `M` be a manifold whose first de Rham cohomology `H¹_dR(M)` is finite-dimensional, for
instance a compact boundaryless one, and let `θ_p`, for `p` in an arbitrary topological space
`P`, be closed one-forms on `M` whose sections `(p, x) ↦ θ_p x` of the cotangent bundle are
jointly continuous. This file shows that the de Rham class `[θ_p] ∈ H¹_dR(M)` depends continuously
on `p` (`TauCeti.deRhamCohomology.continuous_mk_of_continuous_degreeOneEquiv`), for the canonical
topology of the finite-dimensional space `H¹_dR(M)`, that of any Hausdorff topological vector space
structure. No derivative of the forms in the parameter, and no smoothness of the parameter space,
is needed: only the values of the forms enter.

The proof reads the class through finitely many line integrals. Every linear functional on
`H¹_dR(M)` is a finite combination `[θ] ↦ Σ_j c_j ∫_{γ_j} θ` of line integrals along smooth loops
`γ_j` (`TauCeti.deRhamCohomology.exists_apply_mk_eq_sum_loop_pathIntegral`), and a line integral
along a fixed `C¹` curve `γ` depends continuously on the form
(`TauCeti.continuous_pathIntegral_of_continuous_degreeOneEquiv`): the integrand
`(p, t) ↦ θ_p(γ t)(γ' t)` is the pairing of the jointly continuous sections `(p, t) ↦ θ_p(γ t)` of
the cotangent bundle and `t ↦ γ' t` of the tangent bundle, which is continuous
(`Continuous.clm_bundle_apply`), and parametric interval integrals of jointly continuous functions
are continuous. A map into the finite-dimensional space `H¹_dR(M)` is continuous as soon as its
coordinates in a basis are.

The section of a one-form is a smooth map `M → T*M`, and on the space `C^∞(M, T*M)` of such
maps the weak Whitney `C^∞` topology (`ContMDiffMap.manifoldWeakWhitneyTopology`, selected by
`open scoped TauCeti.ManifoldWeakWhitney`) is the topology in which the Weinstein chart of the
diagonal reads symplectomorphisms near the identity as small closed one-forms. When the model
space of `M` is locally compact, evaluation is jointly continuous for this topology
(`ContMDiffMap.continuous_eval_manifoldWeakWhitney`), so the de Rham class of a closed one-form
depends continuously on its section in the weak Whitney topology
(`TauCeti.deRhamCohomology.continuous_mk_of_continuous_manifoldWeakWhitney`). This is the continuity
of the class projection from closed one-forms to `H¹_dR(M)` that the comparison of the flux of a
symplectomorphism near the identity with the class of its one-form in the diagonal chart needs.

## Main results

* `TauCeti.continuous_pathIntegral_of_continuous_degreeOneEquiv`: the line integral along a fixed
  `C¹` curve of a family of one-forms with jointly continuous sections depends continuously on the
  parameter.
* `TauCeti.deRhamCohomology.continuous_mk_of_continuous_degreeOneEquiv`: the de Rham class of a
  family of closed one-forms with jointly continuous sections depends continuously on the
  parameter.
* `TauCeti.deRhamCohomology.continuous_mk_of_continuous_manifoldWeakWhitney`: the de Rham class of
  a closed one-form depends continuously on its section in the weak Whitney topology.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Mathematics and its
  Applications 400, Kluwer, 1997, Section 3.1 (the flux homomorphism and its continuity).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (the flux
  homomorphism and the Weinstein chart of the diagonal).
-/

public section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Type*} [TopologicalSpace P]

/-- **Line integrals depend continuously on the form.** Let `θ_p`, for `p` in a topological space,
be smooth one-forms whose sections `(p, x) ↦ θ_p x` of the bundle of linear maps
`T_x M →L[ℝ] F` are jointly continuous. Then the line integral of `θ_p` along a fixed `C¹` curve
over a fixed interval depends continuously on `p`. -/
theorem continuous_pathIntegral_of_continuous_degreeOneEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [IsManifold I 1 M] {θ : P → SmoothForm I M F 1}
    (hθ : Continuous fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] F) q.2 (SmoothForm.degreeOneEquiv (θ q.1) q.2))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    Continuous fun p ↦ pathIntegral (θ p : RoughForm I M F 1) γ a b := by
  simp only [pathIntegral_def]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
  -- The integrand pairs the section `(p, t) ↦ θ_p(γ t)` of the cotangent bundle with the
  -- velocity `t ↦ γ' t`, a section of the tangent bundle over the same base point.
  have hϕ : Continuous fun q : P × ℝ ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M F x) (γ q.2)
        (SmoothForm.degreeOneEquiv (θ q.1) (γ q.2)) :=
    hθ.comp (continuous_fst.prodMk (hγ.continuous.comp continuous_snd))
  have hv : Continuous fun q : P × ℝ ↦
      TotalSpace.mk' E (E := TangentSpace I) (γ q.2) (Manifold.curveVelocity I γ q.2) := by
    simpa only [Function.comp_def, Manifold.curveVelocityLift_apply] using
      hγ.continuous_curveVelocityLift.comp continuous_snd
  have h := (Trivial.homeomorphProd M F).continuous.snd.comp (hϕ.clm_bundle_apply hv)
  refine h.congr fun q ↦ ?_
  simp [Trivial.homeomorphProd, Matrix.vec_single_eq_const, Function.uncurry_def]

namespace deRhamCohomology

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ (deRhamCohomology I M 1)] [TopologicalSpace (deRhamCohomology I M 1)]
  [IsTopologicalAddGroup (deRhamCohomology I M 1)] [ContinuousSMul ℝ (deRhamCohomology I M 1)]
  [T2Space (deRhamCohomology I M 1)]

/-- **The de Rham class depends continuously on the form.** On a manifold with finite-dimensional
`H¹_dR(M)`, for instance a compact boundaryless one, let `θ_p`, for `p` in a topological space, be
closed one-forms whose sections `(p, x) ↦ θ_p x` of the cotangent bundle are jointly continuous.
Then their classes `[θ_p]` depend continuously on `p`, for any Hausdorff topological vector space
structure on `H¹_dR(M)`. -/
theorem continuous_mk_of_continuous_degreeOneEquiv {θ : P → closedForms I M 1}
    (hθ : Continuous fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (θ q.1).val q.2)) :
    Continuous fun p ↦ mk I 1 (θ p) := by
  -- Read the class in the coordinates of a basis; each coordinate is a finite combination of line
  -- integrals along smooth loops.
  let b := Module.finBasis ℝ (deRhamCohomology I M 1)
  refine b.equivFunL.symm.continuous.comp (continuous_pi fun i ↦ ?_) |>.congr fun p ↦
    b.equivFunL.symm_apply_apply _
  obtain ⟨n, γ, c, hγ, hf⟩ := exists_apply_mk_eq_sum_loop_pathIntegral (b.coord i)
  simp only [Basis.equivFunL_apply, ← Basis.coord_apply, hf]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul <|
    continuous_pathIntegral_of_continuous_degreeOneEquiv hθ ((hγ j).1.of_le (by simp)) 0 1

open scoped TauCeti.ManifoldWeakWhitney in
/-- **The de Rham class depends continuously on the section in the weak Whitney topology.** On a
manifold with locally compact model space and finite-dimensional `H¹_dR(M)`, for instance a compact
boundaryless finite-dimensional one, let `f_p`, for `p` in a topological space, be the sections
`x ↦ θ_p x` of the cotangent bundle of closed one-forms `θ_p`, as smooth maps `M → T*M`. If
`p ↦ f_p` is continuous for the weak Whitney topology, then the classes `[θ_p]` depend continuously
on `p`. -/
theorem continuous_mk_of_continuous_manifoldWeakWhitney [LocallyCompactSpace E]
    {f : P → C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hf : Continuous f) {θ : P → closedForms I M 1}
    (hfθ : ∀ p x, f p x = TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (θ p).val x)) :
    Continuous fun p ↦ mk I 1 (θ p) :=
  continuous_mk_of_continuous_degreeOneEquiv <|
    (ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      (hf.prodMap continuous_id)).congr fun q ↦ by simpa using hfθ q.1 q.2

end deRhamCohomology

end TauCeti
