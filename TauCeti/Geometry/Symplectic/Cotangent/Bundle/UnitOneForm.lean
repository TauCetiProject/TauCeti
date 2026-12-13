/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Parallelizable
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Metric
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# One-forms of length one, and their graphs in shells of covectors

On a Riemannian manifold `M` a smooth vector field `v` that vanishes nowhere gives a smooth one-form
of length one at every point (`TauCeti.CotangentBundle.exists_contMDiff_norm_eq_one`): lower the
index of `v` by the metric, `x ↦ ⟪v x, ·⟫`, which is the Legendre map of the kinetic Lagrangian and
has the length of `v` (`TauCeti.norm_legendreMap_mechanicalLagrangian_ofRiemannianBundle_snd`), and
divide by that length (`TauCeti.CotangentBundle.contMDiff_normalize`). Its graph lies in the unit
cosphere bundle `S*M`, so in every shell of covectors `{a < ‖p‖ < b}` with `a < 1 < b`, and the
bundle projection restricted to the graph is the identity of `M`
(`TauCeti.CotangentBundle.exists_graph_mem_shell`).

An odd-dimensional sphere `S²ᵏ⁺¹` carries such a vector field: an orthogonal complex structure `J`
of the ambient space `ℝ²ᵏ⁺²` turns every point `x` of the sphere by a right angle, so `x ↦ J x` is a
tangent field of length one (`ContinuousLinearMap.sphereSkewField`,
`TauCeti.CotangentBundle.exists_contMDiff_sphere_ne_zero`). So the round odd spheres have smooth
one-forms of length one (`TauCeti.CotangentBundle.exists_contMDiff_sphere_norm_eq_one`).

Theorem A of Barraud, Damian, Humilière and Oancea asks for a domain of `T*Q` containing the
image of a map `φ : S → T*Q` whose projection `π ∘ φ` has nonzero degree. For the round `S³`, and
more generally every odd sphere, the shell `U = {a < ‖p‖ < b}` with `a < 1 < b` contains the graph
`φ` of a smooth one-form of length one, with `π ∘ φ = id`, a map of degree `1`
(`TauCeti.CotangentBundle.exists_sphere_graph_mem_shell`). Yet when `0 < a < 1 < b` the radial
Liouville field `Z = p ∂_p` points into `U` along its inner boundary component `{‖p‖ = a}`
(for `a ≤ 0` there is no such component): the flow-out of `∂U` is not
injective (`TauCeti.CotangentBundle.not_injOn_flowOf_frontier_shell`), and `Ū` is not a Liouville
domain for `-λ` (`TauCeti.CotangentBundle.not_isLiouvilleDomain_of_forall_snd_ne_zero`). So the
outward direction of `Z` along `∂U`, which the graph construction behind their Corollary E uses,
is an additional hypothesis when `∂U` is disconnected.

## Main results

* `TauCeti.CotangentBundle.exists_contMDiff_norm_eq_one`: a smooth vector field that vanishes
  nowhere gives a smooth one-form of length one.
* `TauCeti.CotangentBundle.exists_graph_mem_shell`: on such a manifold every shell
  `{a < ‖p‖ < b}`, `a < 1 < b`, of the cotangent bundle contains the graph of a smooth one-form.
* `TauCeti.CotangentBundle.exists_contMDiff_sphere_ne_zero`: the round odd-dimensional spheres
  carry smooth tangent vector fields that vanish nowhere.
* `TauCeti.CotangentBundle.exists_contMDiff_sphere_norm_eq_one`: the round odd-dimensional spheres
  carry smooth one-forms of length one.
* `TauCeti.CotangentBundle.exists_sphere_graph_mem_shell`: every shell `{a < ‖p‖ < b}`,
  `a < 1 < b`, of the cotangent bundle of a round odd sphere contains the graph of a smooth
  one-form, over the identity of the sphere.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem A and Corollary E.
-/

public section

noncomputable section

open Bundle Module Metric
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

namespace CotangentBundle

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **A vector field that vanishes nowhere gives a one-form of length one.** On a smooth
Riemannian manifold, a smooth tangent vector field `v` with `v x ≠ 0` everywhere gives a smooth
one-form `σ` with `‖σ x‖ = 1` at every point: the covector `⟪v x, ·⟫` divided by its length. -/
theorem exists_contMDiff_norm_eq_one {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (hv₀ : ∀ x, v x ≠ 0) :
    ∃ σ : (x : M) → TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (σ x)) ∧ ∀ x, ‖σ x‖ = 1 := by
  -- Lower the index of `v` by the metric `g`: this is the Legendre map of the kinetic Lagrangian.
  set g := Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  have hw : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (g x (v x)) :=
    ((contMDiff_legendreMap (m := ∞) g.contMDiff_mechanicalLagrangian_zero (by simp)).comp
      hv).congr fun x ↦ (legendreMap_mechanicalLagrangian g.apply_comm 0 ⟨x, v x⟩).symm
  have hnorm (x : M) : ‖g x (v x)‖ = ‖v x‖ := by
    have h := norm_legendreMap_mechanicalLagrangian_ofRiemannianBundle_snd (I := I) (M := M) 0
      ⟨x, v x⟩
    rwa [legendreMap_mechanicalLagrangian g.apply_comm] at h
  have hw₀ (x : M) : g x (v x) ≠ 0 :=
    (norm_ne_zero_iff (a := g x (v x))).mp <| by rw [hnorm]; exact norm_ne_zero_iff.mpr (hv₀ x)
  -- Divide by the length.
  refine ⟨fun x ↦ ‖g x (v x)‖⁻¹ • g x (v x),
    (contMDiff_normalize hw hw₀).congr fun x ↦ ?_,
    fun x ↦ ?_⟩
  · rw [normalize_eq_mk_smul]
  · exact norm_smul_inv_norm (𝕜 := ℝ) (E := TangentSpace I x →L[ℝ] ℝ) (hw₀ x)

/-- **Shells of covectors contain the graph of a one-form.** On a smooth Riemannian manifold `M`
with a smooth tangent vector field `v` that vanishes nowhere, for `a < 1 < b` the graph `φ` of some
smooth one-form lies in the shell `{a < ‖p‖ < b}` of `T*M`, and `π ∘ φ` is the identity of `M`. -/
theorem exists_graph_mem_shell {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (hv₀ : ∀ x, v x ≠ 0)
    {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    ∃ φ : C(M, CotangentBundle I M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ φ ∧
      (⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ : C(CotangentBundle I M, M)).comp φ =
        ContinuousMap.id _ ∧
      ∀ x, a < ‖(φ x).snd‖ ∧ ‖(φ x).snd‖ < b := by
  obtain ⟨σ, hσ, hσ₁⟩ := exists_contMDiff_norm_eq_one hv hv₀
  refine ⟨⟨_, hσ.continuous⟩, hσ, ContinuousMap.ext fun x ↦ ?_, fun x ↦ ?_⟩
  · -- The graph of `σ` lies over the identity: `π (x, σ x) = x`.
    rfl
  · exact ⟨ha.trans_eq (hσ₁ x).symm, (hσ₁ x).trans_lt hb⟩

end Riemannian

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **The round odd-dimensional spheres carry vector fields that vanish nowhere.** On the unit
sphere `S²ᵏ⁺¹` of a real inner product space of even dimension, the field `x ↦ J x`, for an
orthogonal complex structure `J` of the ambient space, is a smooth tangent field with no zero. -/
theorem exists_contMDiff_sphere_ne_zero (hn : Odd n) :
    ∃ v : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x,
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        (fun x ↦ (⟨x, v x⟩ : TangentBundle (𝓡 n) (sphere (0 : E) 1))) ∧ ∀ x, v x ≠ 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hE : Even (finrank ℝ E) := by
    rw [(Fact.out : finrank ℝ E = n + 1)]
    exact hn.add_one
  obtain ⟨J, hJ⟩ := AlmostComplexStructure.exists_forall_norm_apply_eq hE
  -- A norm-preserving `J` preserves inner products, hence is skew-symmetric since `J² = -1`.
  have hJi (v w : E) : ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ :=
    (LinearIsometry.mk J.toLinearMap hJ).inner_map_map v w
  let L : E →L[ℝ] E := LinearMap.toContinuousLinearMap J.toLinearMap
  have hLJ (v : E) : L v = J v := by
    rw [LinearMap.coe_toContinuousLinearMap']
  have hL (v w : E) : ⟪L v, w⟫_ℝ = -⟪v, L w⟫_ℝ := by
    rw [hLJ, hLJ, AlmostComplexStructure.inner_apply_left_eq_neg_swap hJi, real_inner_comm]
  -- The field `x ↦ J x` has the length `‖J x‖ = ‖x‖ = 1` of the ambient vector.
  refine ⟨_, L.contMDiff_sphereSkewField hL, fun x hx ↦ ?_⟩
  have h := L.norm_sphereSkewField (n := n) hL x
  rw [hx, norm_zero, hLJ, hJ, norm_eq_of_mem_sphere] at h
  exact zero_ne_one h

/-- **The round odd-dimensional spheres carry one-forms of length one.** On the unit sphere
`S²ᵏ⁺¹` of a real inner product space of even dimension, with its round metric, some smooth
one-form has length one at every point. -/
theorem exists_contMDiff_sphere_norm_eq_one (hn : Odd n) :
    ∃ σ : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x →L[ℝ] ℝ,
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x (σ x)) ∧
        ∀ x, ‖σ x‖ = 1 :=
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have ⟨_, hv, hv₀⟩ := exists_contMDiff_sphere_ne_zero (E := E) hn
  exists_contMDiff_norm_eq_one hv hv₀

/-- **Shells of covectors over an odd sphere contain the graph of a one-form.** In the cotangent
bundle of the round sphere `S²ᵏ⁺¹`, for `a < 1 < b` the graph `φ` of some smooth one-form lies in
the shell `{a < ‖p‖ < b}`, and `π ∘ φ` is the identity of the sphere, a map of degree `1`. The
theorem proves only `π ∘ φ = id`. Taking for `S` the sphere itself, with the same orientation as
`Q`, the degree hypothesis of Theorem A of Barraud, Damian, Humilière and Oancea for the domain
`{a < ‖p‖ < b}`, in the form the DGFloer roadmap states it, follows from this by rewriting. -/
theorem exists_sphere_graph_mem_shell (hn : Odd n) {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    ∃ φ : C(sphere (0 : E) 1, CotangentBundle (𝓡 n) (sphere (0 : E) 1)),
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞ φ ∧
      (⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle (𝓡 n) (sphere (0 : E) 1), sphere (0 : E) 1)).comp φ =
        ContinuousMap.id _ ∧
      ∀ x, a < ‖(φ x).snd‖ ∧ ‖(φ x).snd‖ < b :=
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have ⟨_, hv, hv₀⟩ := exists_contMDiff_sphere_ne_zero (E := E) hn
  exists_graph_mem_shell hv hv₀ ha hb

end Sphere

end CotangentBundle

end TauCeti
