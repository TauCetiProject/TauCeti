/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional
public import TauCeti.Geometry.Manifold.DifferentialForm.ParametricIntegral
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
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
diagonal reads symplectomorphisms near the identity as small closed one-forms. The model space
of `M` being finite-dimensional, hence locally compact, evaluation is jointly continuous for this
topology (`ContMDiffMap.continuous_eval_manifoldWeakWhitney`), so the de Rham class of a closed
one-form depends continuously on its section in the weak Whitney topology
(`TauCeti.deRhamCohomology.continuous_mk_of_continuous_manifoldWeakWhitney`). This is the continuity
of the class projection from closed one-forms to `H¹_dR(M)` that the comparison of the flux of a
symplectomorphism near the identity with the class of its one-form in the diagonal chart needs.

## Main results

* `TauCeti.deRhamCohomology.continuous_mk_of_continuous_degreeOneEquiv`: the de Rham class of a
  family of closed one-forms with jointly continuous sections depends continuously on the
  parameter.
* `TauCeti.deRhamCohomology.continuous_mk_of_continuous_manifoldWeakWhitney`: the de Rham class of
  a closed one-form depends continuously on its section in the weak Whitney topology.
* `TauCeti.deRhamCohomology.exists_mem_nhds_forall_mk_mem`: the closed one-forms whose sections are
  close to the zero section in the weak Whitney topology have de Rham classes close to `0`.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Mathematics and its
  Applications 400, Kluwer, 1997, Section 3.1 (the flux homomorphism and its continuity).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 10.2 (the flux
  homomorphism and the Weinstein chart of the diagonal).
-/

public section

open Bundle Module
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Type*} [TopologicalSpace P]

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
manifold with finite-dimensional `H¹_dR(M)`, for instance a compact boundaryless one, let `f_p`,
for `p` in a topological space, be the sections `x ↦ θ_p x` of the cotangent bundle of closed
one-forms `θ_p`, as smooth maps `M → T*M`. If `p ↦ f_p` is continuous for the weak Whitney
topology, then the classes `[θ_p]` depend continuously on `p`. -/
theorem continuous_mk_of_continuous_manifoldWeakWhitney
    {f : P → C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hf : Continuous f) {θ : P → closedForms I M 1}
    (hfθ : ∀ p x, f p x = TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (θ p).val x)) :
    Continuous fun p ↦ mk I 1 (θ p) :=
  continuous_mk_of_continuous_degreeOneEquiv <|
    (ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      (hf.prodMap continuous_id)).congr fun q ↦ by simpa using hfθ q.1 q.2

open scoped TauCeti.ManifoldWeakWhitney in
/-- **Closed one-forms near zero have de Rham classes near zero.** On a manifold with
finite-dimensional `H¹_dR(M)`, for every neighbourhood `W` of `0` in `H¹_dR(M)` there is a
neighbourhood `N` of the zero section, for the weak Whitney topology on the smooth maps `M → T*M`,
such that every closed one-form with section in `N` has its class in `W`. -/
theorem exists_mem_nhds_forall_mk_mem {W : Set (deRhamCohomology I M 1)} (hW : W ∈ 𝓝 0) :
    ∃ N ∈ 𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
        fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
      ∀ θ : closedForms I M 1, (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap ∈ N →
        mk I 1 θ ∈ W := by
  let sec : closedForms I M 1 → C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
    fun θ ↦ (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap
  let : TopologicalSpace (closedForms I M 1) := .induced sec inferInstance
  have hc : Continuous fun θ : closedForms I M 1 ↦ mk I 1 θ :=
    continuous_mk_of_continuous_manifoldWeakWhitney continuous_induced_dom (θ := id) fun θ x ↦
      ContMDiffSection.toContMDiffMap_apply (SmoothForm.degreeOneEquiv θ.val) x
  obtain ⟨N, hN, hNW⟩ := Filter.mem_comap.1 (nhds_induced sec (0 : closedForms I M 1) ▸
    hc.continuousAt (x := 0) (by simpa using hW))
  exact ⟨N, by simpa [sec] using hN, fun θ hθ ↦ hNW hθ⟩

end deRhamCohomology

end TauCeti
