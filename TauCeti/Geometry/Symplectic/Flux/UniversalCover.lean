/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Geometry.Symplectic.Flux.PathClass
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.AlgebraicTopology.UniversalCover.Map.Embedding
import TauCeti.AlgebraicTopology.UniversalCover.ShortPath
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass.UniversalCover
import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional.Continuous
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.HomotopySmoothing
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.PathSmoothing
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.LocallyContractible
import TauCeti.Topology.PathComponent

/-!
# The flux homomorphism on the universal cover of `Symp₀(M, σ)`

Let `σ` be a symplectic form on a compact manifold `M`. The group `Symp(M, σ)` of symplectomorphisms
(`TauCeti.SmoothForm.diffeomorphStabilizer σ`) carries the weak Whitney (`C^∞`) topology, and its
identity path component `Symp₀(M, σ)` is the group `TauCeti.SmoothForm.isotopyStabilizer σ` of the
endpoints of smooth symplectic isotopies
(`TauCeti.SmoothTwoForm.IsSymplectic.stabilizerPathComponentOne_eq_isotopyStabilizer`). The flux of
a symplectic isotopy is defined by smooth data, and it is invariant under smooth homotopies, so it
is a homomorphism on the group of path classes `TauCeti.Diffeotopy.PathClass` of smooth symplectic
isotopies (`TauCeti.pathClassFlux`). This file identifies that group with a topological object, the
universal covering group of `Symp₀(M, σ)`, and shows that the flux is continuous on it.

**Path classes are the universal cover.** A point of `UniversalCover (1 : Symp₀(M, σ))` is a
*continuous* path of symplectomorphisms from the identity, modulo *continuous* homotopy with fixed
ends. Every such path is homotopic to a smooth symplectic isotopy
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic`), and smooth symplectic
isotopies which are continuously homotopic are smoothly homotopic
(`TauCeti.SmoothTwoForm.IsSymplectic.path_homotopic_iff_homotopicWith`). So sending an isotopy to
the path it traces is an isomorphism from the group of path classes to the universal covering group
(`TauCeti.SmoothTwoForm.IsSymplectic.pathClassEquivUniversalCover`). The two smoothing statements
are about paths in `Symp(M, σ)`; since `Symp₀(M, σ)` is an open subgroup, both groups have the same
universal covering group (`TauCeti.UniversalCover.equivOfIsEmbedding`). The endpoint of the
image of a path class is its final diffeomorphism, and since `Symp₀(M, σ)` is locally contractible
(`TauCeti.SmoothTwoForm.IsSymplectic.stronglyLocallyContractibleSpace_isotopyStabilizer`), the
endpoint map is a covering homomorphism
(`TauCeti.SmoothTwoForm.IsSymplectic.isCoveringMap_projHom_isotopyStabilizer`), in particular it is
continuous.

**The flux is continuous** (`TauCeti.universalCoverFlux`). It is a homomorphism of topological
groups, so continuity at the identity suffices. A point `u` of the universal cover near the identity
has its endpoint `g` near the identity of `Symp(M, σ)`, and it is the class of every path from the
identity to `g` which stays close to the identity
(`TauCeti.UniversalCover.exists_mem_nhds_eventually_forall_eq_mk`). In a Weinstein chart of the
diagonal `g` is a small closed one-form `θ`, and the graphs of `t θ` for `t ∈ [0, 1]` give such a
path, with flux `-[θ]`
(`TauCeti.SmoothTwoForm.IsSymplectic.eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg`).
So the flux of `u` is `-[θ]`, which is close to `0`
(`TauCeti.deRhamCohomology.exists_mem_nhds_forall_mk_mem`).

The kernel of the endpoint map is the fundamental group of `Symp₀(M, σ)`, so the flux group `Γ_σ`,
which is defined by the smooth loops of symplectomorphisms, is the image of `π₁(Symp₀(M, σ))` under
the flux (`TauCeti.mem_fluxGroup_iff_exists_fundamentalGroup`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsSymplectic.pathClassEquivUniversalCover`: the isomorphism from the group
  of path classes of symplectic isotopies to the universal covering group of `Symp₀(M, σ)`.
* `TauCeti.universalCoverFlux`: the flux as a continuous homomorphism from the universal covering
  group of `Symp₀(M, σ)` to `H¹_dR(M)`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.pathClassEquivUniversalCover_mk`,
  `TauCeti.SmoothTwoForm.IsSymplectic.coe_proj_pathClassEquivUniversalCover`: the isomorphism sends
  an isotopy to the class of its path, and lies over the final diffeomorphism.
* `TauCeti.SmoothTwoForm.IsSymplectic.final_pathClassEquivUniversalCover_symm`: the path class of a
  point of the universal cover ends at the endpoint of that point.
* `TauCeti.SmoothTwoForm.IsSymplectic.isCoveringMap_projHom_isotopyStabilizer`: the endpoint map is
  a covering homomorphism.
* `TauCeti.universalCoverFlux_pathClassEquivUniversalCover`, `TauCeti.universalCoverFlux_mk`: the
  flux on the universal cover is the flux of symplectic isotopies.
* `TauCeti.universalCoverFlux_surjective`: it is surjective.
* `TauCeti.endpointFlux_universalCover_proj`: it lifts the endpoint flux
  `Symp₀(M, σ) → H¹_dR(M) / Γ_σ`.
* `TauCeti.mem_fluxGroup_iff_exists_fundamentalGroup`: the flux group is the flux image of
  `π₁(Symp₀(M, σ))`.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the flux homomorphism on the universal cover of the
  identity component of the symplectomorphism group, and the flux group).
* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 3 (the flux homomorphism and its continuity).
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

namespace TauCeti

open SmoothForm Diffeotopy

namespace SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- The path classes of symplectic isotopies are in bijection with the points of the universal
covering group of the whole group `Symp(M, σ)`, by the smoothing theorems for paths and homotopies
of symplectomorphisms. -/
private theorem bijective_toUniversalCover (hσ : σ.IsSymplectic) :
    Function.Bijective (PathClass.toUniversalCover (diffeomorphStabilizer σ) le_rfl
      (ι := (diffeomorphStabilizer σ).subtype)
      (Diffeomorph.isEmbedding_toContMDiffMap.comp .subtypeVal) (by simp)) :=
  ⟨PathClass.toUniversalCover_injective _ _ fun hp hq ↦
      (hσ.path_homotopic_iff_homotopicWith hp hq).1,
    PathClass.toUniversalCover_surjective _ _ fun γ ↦ by
      obtain ⟨Φ, p, -, hp, h⟩ := hσ.exists_diffeotopy_path_homotopic γ
      exact ⟨Φ, mem_sliceSubgroup.2 fun t ↦ hp t ▸ (p t).property, p, hp, h⟩⟩

/-- The path classes of symplectic isotopies are the points of the universal covering group of the
whole group `Symp(M, σ)`. -/
private def pathClassEquivStabilizer (hσ : σ.IsSymplectic) :
    PathClass (diffeomorphStabilizer σ) le_rfl ≃* UniversalCover (1 : diffeomorphStabilizer σ) :=
  MulEquiv.ofBijective _ hσ.bijective_toUniversalCover

/-- The class of a symplectic isotopy goes to the class of the path it traces in `Symp(M, σ)`. -/
private theorem pathClassEquivStabilizer_mk (hσ : σ.IsSymplectic)
    (Φ : sliceSubgroup (diffeomorphStabilizer σ)) {g : diffeomorphStabilizer σ} {p : Path 1 g}
    (hp : ∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = (Φ : Diffeotopy I ∞ M).timeSlice t) :
    hσ.pathClassEquivStabilizer (PathClass.mk _ le_rfl Φ) = .mk g (.mk p) := by
  rw [pathClassEquivStabilizer, MulEquiv.ofBijective_apply]
  exact PathClass.toUniversalCover_mk _ _ Φ fun t ↦ (Subgroup.subtype_apply _).trans (hp t)

/-- The endpoint of the point of `UniversalCover (1 : Symp(M, σ))` attached to a path class is the
final diffeomorphism of the class. -/
private theorem coe_proj_pathClassEquivStabilizer (hσ : σ.IsSymplectic)
    (γ : PathClass (diffeomorphStabilizer σ) le_rfl) :
    ((hσ.pathClassEquivStabilizer γ).proj : M ≃ₘ⟮I, I⟯ M) = PathClass.final _ _ γ := by
  rw [pathClassEquivStabilizer, MulEquiv.ofBijective_apply, ← Subgroup.subtype_apply]
  exact PathClass.apply_proj_toUniversalCover _ _ γ

/-- The subgroup `Symp₀(M, σ)` of `Symp(M, σ)` contains the identity path component: it is open,
hence closed. -/
private theorem pathComponent_one_subset_range_inclusion (hσ : σ.IsSymplectic) :
    pathComponent (1 : diffeomorphStabilizer σ) ⊆
      range (Subgroup.inclusion (isotopyStabilizer_le_diffeomorphStabilizer (σ := σ))) :=
  (OpenSubgroup.isClopen ⟨(Subgroup.inclusion _).range,
    hσ.isOpenEmbedding_inclusion_isotopyStabilizer.isOpen_range⟩).pathComponent_subset 1
      (one_mem (Subgroup.inclusion _).range)

/-- The universal covering groups of `Symp₀(M, σ)` and `Symp(M, σ)` agree, since `Symp₀(M, σ)`
contains the identity path component of `Symp(M, σ)`. -/
private def universalCoverEquivStabilizer (hσ : σ.IsSymplectic) :
    UniversalCover (1 : isotopyStabilizer σ) ≃ₜ* UniversalCover (1 : diffeomorphStabilizer σ) :=
  UniversalCover.equivOfIsEmbedding hσ.isOpenEmbedding_inclusion_isotopyStabilizer.isEmbedding
    hσ.pathComponent_one_subset_range_inclusion

/-- **The path classes of symplectic isotopies form the universal cover of `Symp₀(M, σ)`.** Let `σ`
be a symplectic form on a compact manifold `M`. The group of smooth symplectic isotopies of the
identity, modulo smooth homotopy through symplectic isotopies with fixed ends, is isomorphic to the
universal covering group of the identity component `Symp₀(M, σ)` of the group of symplectomorphisms,
with the weak Whitney (`C^∞`) topology: the class of an isotopy goes to the class of the path it
traces. -/
def pathClassEquivUniversalCover (hσ : σ.IsSymplectic) :
    PathClass (diffeomorphStabilizer σ) le_rfl ≃* UniversalCover (1 : isotopyStabilizer σ) :=
  hσ.pathClassEquivStabilizer.trans hσ.universalCoverEquivStabilizer.symm

/-- In the universal covering group of the whole group `Symp(M, σ)`, the point of a path class is
the class of the path traced by any of its isotopies. -/
private theorem universalCoverEquivStabilizer_pathClassEquivUniversalCover (hσ : σ.IsSymplectic)
    (γ : PathClass (diffeomorphStabilizer σ) le_rfl) :
    hσ.universalCoverEquivStabilizer (hσ.pathClassEquivUniversalCover γ) =
      hσ.pathClassEquivStabilizer γ := by
  rw [pathClassEquivUniversalCover, MulEquiv.trans_apply]
  exact ContinuousMulEquiv.apply_symm_apply _ _

/-- The inverse of `pathClassEquivUniversalCover` is the inverse of the identification of path
classes with the universal cover of `Symp(M, σ)`, after the open embedding of `Symp₀(M, σ)`. -/
private theorem pathClassEquivUniversalCover_symm_apply (hσ : σ.IsSymplectic)
    (u : UniversalCover (1 : isotopyStabilizer σ)) :
    hσ.pathClassEquivUniversalCover.symm u =
      hσ.pathClassEquivStabilizer.symm (hσ.universalCoverEquivStabilizer u) := by
  rw [MulEquiv.symm_apply_eq]
  apply hσ.universalCoverEquivStabilizer.injective
  rw [universalCoverEquivStabilizer_pathClassEquivUniversalCover, MulEquiv.apply_symm_apply]

/-- **The class of a symplectic isotopy** goes to the class of the path it traces in
`Symp₀(M, σ)`. -/
theorem pathClassEquivUniversalCover_mk (hσ : σ.IsSymplectic)
    (Φ : sliceSubgroup (diffeomorphStabilizer σ)) {g : isotopyStabilizer σ} {p : Path 1 g}
    (hp : ∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = (Φ : Diffeotopy I ∞ M).timeSlice t) :
    hσ.pathClassEquivUniversalCover (PathClass.mk _ le_rfl Φ) = .mk g (.mk p) := by
  apply hσ.universalCoverEquivStabilizer.injective
  rw [universalCoverEquivStabilizer_pathClassEquivUniversalCover, universalCoverEquivStabilizer,
    UniversalCover.equivOfIsEmbedding_mk]
  refine hσ.pathClassEquivStabilizer_mk Φ fun t ↦ ?_
  rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Subgroup.coe_inclusion, hp]

/-- **The endpoint projection is the final diffeomorphism.** The point of `Symp₀(M, σ)` under the
image of a path class of symplectic isotopies is the final diffeomorphism of the class. -/
@[simp]
theorem coe_proj_pathClassEquivUniversalCover (hσ : σ.IsSymplectic)
    (γ : PathClass (diffeomorphStabilizer σ) le_rfl) :
    ((hσ.pathClassEquivUniversalCover γ).proj : M ≃ₘ⟮I, I⟯ M) = PathClass.final _ _ γ := by
  have h := congrArg UniversalCover.proj
    (hσ.universalCoverEquivStabilizer_pathClassEquivUniversalCover γ)
  rw [universalCoverEquivStabilizer, UniversalCover.proj_equivOfIsEmbedding] at h
  rw [← hσ.coe_proj_pathClassEquivStabilizer, ← h, Subgroup.coe_inclusion]

/-- **The path class of a point of the universal cover ends at its endpoint.** The final
diffeomorphism of the path class attached to a point of the universal cover of `Symp₀(M, σ)` is the
endpoint of that point. -/
@[simp]
theorem final_pathClassEquivUniversalCover_symm (hσ : σ.IsSymplectic)
    (u : UniversalCover (1 : isotopyStabilizer σ)) :
    PathClass.final _ _ (hσ.pathClassEquivUniversalCover.symm u) = (u.proj : M ≃ₘ⟮I, I⟯ M) := by
  rw [← hσ.coe_proj_pathClassEquivUniversalCover, MulEquiv.apply_symm_apply]

/-- **The endpoint map is a covering homomorphism.** On a compact symplectic manifold the endpoint
map from the universal cover of `Symp₀(M, σ)`, the group of path classes of symplectic isotopies, to
`Symp₀(M, σ)` is a covering map for the weak Whitney (`C^∞`) topology. -/
theorem isCoveringMap_projHom_isotopyStabilizer (hσ : σ.IsSymplectic) :
    IsCoveringMap (UniversalCover.projHom :
      UniversalCover (1 : isotopyStabilizer σ) →ₜ* isotopyStabilizer σ) :=
  have := hσ.stronglyLocallyContractibleSpace_isotopyStabilizer
  UniversalCover.isCoveringMap_projHom

end SmoothTwoForm.IsSymplectic

/-! ### The flux homomorphism -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold J ∞ M]
  [CompactSpace M] {σ : closedForms J M 2}
  [FiniteDimensional ℝ (deRhamCohomology J M 1)] [TopologicalSpace (deRhamCohomology J M 1)]
  [IsTopologicalAddGroup (deRhamCohomology J M 1)] [ContinuousSMul ℝ (deRhamCohomology J M 1)]
  [T2Space (deRhamCohomology J M 1)]

/-- The flux is continuous on the universal covering group of the whole group `Symp(M, σ)`. -/
private theorem continuous_pathClassFlux_comp_symm (hσ : SmoothTwoForm.IsSymplectic σ.val) :
    Continuous ((pathClassFlux σ).comp hσ.pathClassEquivStabilizer.symm.toMonoidHom) := by
  have := hσ.stronglyLocallyContractibleSpace_diffeomorphStabilizer
  refine continuous_of_continuousAt_one _ fun W hW ↦ ?_
  rw [map_one] at hW
  -- A neighbourhood `N` of the zero section on whose closed one-forms `[-θ]` lies in `W`.
  have hc : Continuous fun c : deRhamCohomology J M 1 ↦ Multiplicative.ofAdd (-c) :=
    continuous_ofAdd.comp continuous_neg
  obtain ⟨N, hN, hNW⟩ := deRhamCohomology.exists_mem_nhds_forall_mk_mem
    (hc.continuousAt.preimage_mem_nhds (x := 0) (by simpa using hW))
  -- Near the identity, a point `u` of the universal cover is the class of every path to its
  -- endpoint which stays in `V`, in particular of a short isotopy with flux `[-θ]`.
  obtain ⟨V, hV, hVu⟩ :=
    UniversalCover.exists_mem_nhds_eventually_forall_eq_mk (1 : diffeomorphStabilizer σ.val)
  rw [← UniversalCover.one_def] at hVu
  have hproj : Tendsto (UniversalCover.proj : UniversalCover (1 : diffeomorphStabilizer σ.val) → _)
      (𝓝 1) (𝓝 1) := (UniversalCover.continuous_proj _).tendsto' _ _ UniversalCover.proj_one
  rw [mem_map]
  filter_upwards [hVu, hproj.eventually
    (hσ.eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg hV hN)]
    with u hu ⟨Ψ, p, hp, hpV, θ, hθN, hflux⟩
  have hΨ : Ψ ∈ sliceSubgroup (diffeomorphStabilizer σ.val) :=
    mem_sliceSubgroup.2 fun t ↦ hp t ▸ (p t).property
  have hu' : hσ.pathClassEquivStabilizer.symm u = PathClass.mk _ le_rfl ⟨Ψ, hΨ⟩ := by
    rw [MulEquiv.symm_apply_eq, hσ.pathClassEquivStabilizer_mk ⟨Ψ, hΨ⟩ hp, ← hu p hpV]
  simp only [mem_preimage, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hu', pathClassFlux_mk]
  rw [hflux]
  exact hNW θ hθN

/-- **The flux homomorphism on the universal cover of `Symp₀(M, σ)`.** Let `σ` be a symplectic form
on a compact manifold `M`. The flux of a smooth symplectic isotopy depends only on the homotopy
class of its path in `Symp₀(M, σ)`, and it is a continuous homomorphism from the universal covering
group of `Symp₀(M, σ)`, with the weak Whitney (`C^∞`) topology, to the finite-dimensional space
`H¹_dR(M)`, with any Hausdorff topological vector space structure. It is written
multiplicatively. -/
def universalCoverFlux (hσ : SmoothTwoForm.IsSymplectic σ.val) :
    UniversalCover (1 : isotopyStabilizer σ.val) →ₜ* Multiplicative (deRhamCohomology J M 1) where
  toMonoidHom := (pathClassFlux σ).comp hσ.pathClassEquivUniversalCover.symm.toMonoidHom
  continuous_toFun :=
    -- The inverse factors through the universal cover of `Symp(M, σ)`.
    ((continuous_pathClassFlux_comp_symm hσ).comp
      (map_continuous hσ.universalCoverEquivStabilizer)).congr fun u ↦
      congrArg (pathClassFlux σ) (hσ.pathClassEquivUniversalCover_symm_apply u).symm

/-- **The flux on the universal cover is the flux of path classes**: the two flux homomorphisms
agree under the identification of the path classes of symplectic isotopies with the universal cover
of `Symp₀(M, σ)`. -/
@[simp]
theorem universalCoverFlux_pathClassEquivUniversalCover (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (γ : PathClass (diffeomorphStabilizer σ.val) le_rfl) :
    universalCoverFlux hσ (hσ.pathClassEquivUniversalCover γ) = pathClassFlux σ γ :=
  congrArg (pathClassFlux σ) (hσ.pathClassEquivUniversalCover.symm_apply_apply γ)

/-- **The flux of the class of the path of a symplectic isotopy** is the flux of the isotopy. -/
theorem universalCoverFlux_mk (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (Φ : sliceSubgroup (diffeomorphStabilizer σ.val)) {g : isotopyStabilizer σ.val} {p : Path 1 g}
    (hp : ∀ t, (p t : M ≃ₘ⟮J, J⟯ M) = (Φ : Diffeotopy J ∞ M).timeSlice t) :
    universalCoverFlux hσ (.mk g (.mk p)) = Multiplicative.ofAdd
      ((Φ : Diffeotopy J ∞ M).flux σ (final_mem_of_mem_sliceSubgroup Φ.property)) := by
  rw [← hσ.pathClassEquivUniversalCover_mk Φ hp, universalCoverFlux_pathClassEquivUniversalCover,
    pathClassFlux_mk]

/-- **The flux on the universal cover lifts the endpoint flux.** The endpoint flux of the endpoint
of a point `u` of the universal cover of `Symp₀(M, σ)` is the class of the flux of `u` modulo the
flux group. -/
theorem endpointFlux_universalCover_proj (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (u : UniversalCover (1 : isotopyStabilizer σ.val)) :
    endpointFlux σ u.proj = Multiplicative.ofAdd
      ((universalCoverFlux hσ u).toAdd : deRhamCohomology J M 1 ⧸ fluxGroup σ) := by
  obtain ⟨γ, rfl⟩ := hσ.pathClassEquivUniversalCover.surjective u
  rw [universalCoverFlux_pathClassEquivUniversalCover, ← endpointFlux_pathClass_final]
  exact congrArg _ (Subtype.ext (hσ.coe_proj_pathClassEquivUniversalCover γ))

/-- **The flux group is the flux image of `π₁(Symp₀(M, σ))`.** On a compact symplectic manifold, a
class lies in the flux group of `σ` exactly when it is the flux of a homotopy class of continuous
loops at the identity in `Symp₀(M, σ)`, for the weak Whitney (`C^∞`) topology. -/
theorem mem_fluxGroup_iff_exists_fundamentalGroup (hσ : SmoothTwoForm.IsSymplectic σ.val)
    {c : deRhamCohomology J M 1} :
    c ∈ fluxGroup σ ↔ ∃ a : FundamentalGroup (isotopyStabilizer σ.val) 1,
      universalCoverFlux hσ (.mk 1 a.toPath) = Multiplicative.ofAdd c := by
  rw [mem_fluxGroup_iff_exists_pathClass]
  constructor
  · rintro ⟨γ, h₁, hc⟩
    -- The point of `γ` lies over the identity, so it is the class of a loop.
    have hker := UniversalCover.mem_ker_projHom.2
      (Subtype.ext ((hσ.coe_proj_pathClassEquivUniversalCover γ).trans h₁))
    refine ⟨UniversalCover.kerProjHomEquivFundamentalGroup ⟨_, hker⟩, ?_⟩
    rw [← UniversalCover.coe_kerProjHomEquivFundamentalGroup_symm_apply, MulEquiv.symm_apply_apply,
      universalCoverFlux_pathClassEquivUniversalCover, hc]
  · rintro ⟨a, hc⟩
    obtain ⟨γ, hγ⟩ := hσ.pathClassEquivUniversalCover.surjective (.mk 1 a.toPath)
    rw [← hγ, universalCoverFlux_pathClassEquivUniversalCover] at hc
    exact ⟨γ, by rw [← hσ.coe_proj_pathClassEquivUniversalCover, hγ, OneMemClass.coe_one], hc⟩

/-- **Every class is the flux of a point of the universal cover of `Symp₀(M, σ)`.** -/
theorem universalCoverFlux_surjective (hσ : SmoothTwoForm.IsSymplectic σ.val) :
    Function.Surjective (universalCoverFlux hσ) := fun c ↦ by
  obtain ⟨Φ, hfin, hΦ, hΦc⟩ := Diffeotopy.exists_flux_eq σ hσ.isNondegenerate c.toAdd
  refine ⟨hσ.pathClassEquivUniversalCover (PathClass.mk _ le_rfl ⟨Φ, mem_sliceSubgroup.2 hΦ⟩), ?_⟩
  rw [universalCoverFlux_pathClassEquivUniversalCover, pathClassFlux_mk, hΦc, ofAdd_toAdd]

end TauCeti
