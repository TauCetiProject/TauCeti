/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Kernel
public import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney
import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional.Continuous

/-!
# The endpoint flux is continuous and open

Let `σ` be a symplectic form on a compact Hausdorff boundaryless finite-dimensional manifold `M`,
let `G_σ = TauCeti.SmoothForm.isotopyStabilizer σ` be the group of final maps of the smooth
diffeotopies preserving `σ`, and let `Γ_σ ⊆ H¹_dR(M)` be the flux group
(`TauCeti.fluxGroup`). The endpoint flux `G_σ → H¹_dR(M) / Γ_σ` (`TauCeti.endpointFlux`) is a
surjective group homomorphism with kernel the Hamiltonian group `Ham(M, σ)`
(`TauCeti.endpointFlux_surjective`, `TauCeti.ker_endpointFlux`). This file compares it with the
topologies of the two groups: `G_σ` carries the subspace topology of the `C^∞` topology on the
diffeomorphisms of `M` (`Diffeomorph.weakWhitneyTopology`, selected by
`open scoped TauCeti.DiffeomorphWeakWhitney`), the finite-dimensional space `H¹_dR(M)` its
canonical topology, that of any Hausdorff topological vector space structure, and
`H¹_dR(M) / Γ_σ` the quotient topology. No assumption is made on `Γ_σ`, which need not be
discrete, and the quotient need not be Hausdorff.

**The endpoint flux is open** (`TauCeti.isOpenMap_endpointFlux`). Choose complete symplectic
vector fields `Y₁, …, Y_b` whose classes `[ι_(Y i) σ]` form a basis of `H¹_dR(M)`, which exist
because every class is the class of a symplectic vector field
(`TauCeti.SmoothTwoForm.IsNondegenerate.interiorClass_surjective`). For `c ∈ ℝ^b` let
`ψ_c = TauCeti.orderedFlowOf Y c` be the composite of the time-`c i` maps of the flows of the
`Y i`. It is the final map of a symplectic isotopy of flux `∑ i, c i [ι_(Y i) σ]`
(`TauCeti.Diffeotopy.flux_orderedGlobalFlowDiffeotopy`), so for `φ ∈ G_σ` the endpoint flux of
`φ ∘ ψ_c` is the endpoint flux of `φ` plus the class of `∑ i, c i [ι_(Y i) σ]`. Ordered flows are
jointly smooth in the times and the point (`TauCeti.contMDiff_orderedFlowOf_uncurry`), so
`c ↦ ψ_c` is continuous for the `C^∞` topology (`ContMDiff.continuous_diffeomorphWeakWhitney`),
and composition is continuous (`Diffeomorph.continuousMul`). Hence for a neighbourhood `U` of `φ`
in `G_σ`, the maps `φ ∘ ψ_c` with `c` near `0` stay in `U`, and their endpoint fluxes fill the
image of a neighbourhood of `0 ∈ ℝ^b` under the open map `c ↦ [flux(φ) + ∑ i, c i [ι_(Y i) σ]]`.

**The endpoint flux is continuous** (`TauCeti.continuous_endpointFlux`). Since it is a
homomorphism of topological groups, continuity at the identity suffices. Fix a Weinstein chart of
the diagonal (`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`). A
symplectomorphism `g` close to the identity in the `C^∞` topology is read in it as a closed
one-form `θ` whose graph is close to the zero section, and its endpoint flux is the class of
`-[θ]` (`Diffeomorph.eventually_exists_endpointFlux_eq_neg_and_mem`). The de Rham class of a
closed one-form depends continuously on its graph in the `C^∞` topology
(`TauCeti.deRhamCohomology.continuous_mk_of_continuous_manifoldWeakWhitney`), so `[θ]` is close to
`0`.

Consequently the isomorphism `G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` induced by the endpoint flux
(`TauCeti.quotientHamiltonianGroupEquiv`) is a homeomorphism for the quotient topology of
`G_σ ⧸ Ham(M, σ)` (`TauCeti.quotientHamiltonianGroupContinuousMulEquiv`): it is continuous because
the endpoint flux is, and open because the endpoint flux is
(`TauCeti.isOpenMap_quotientHamiltonianGroupEquiv`). The group `G_σ` is the identity path
component `Symp₀(M, σ)` of the group of symplectomorphisms
(`TauCeti.SmoothTwoForm.IsSymplectic.stabilizerPathComponentOne_eq_isotopyStabilizer`), so this
is the homeomorphism `Symp₀(M, σ) / Ham(M, σ) ≃ H¹_dR(M) / Γ_σ`. It is a statement about quotient
topologies only: `Γ_σ` need not be discrete, and neither side need be Hausdorff.

## Main results

* `TauCeti.isOpenMap_endpointFlux`: the endpoint flux `G_σ → H¹_dR(M) / Γ_σ` is an open map.
* `TauCeti.isOpenMap_quotientHamiltonianGroupEquiv`: the flux isomorphism
  `G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` is an open map.
* `TauCeti.continuous_endpointFlux`: the endpoint flux is continuous.
* `TauCeti.quotientHamiltonianGroupContinuousMulEquiv`: the flux isomorphism
  `G_σ ⧸ Ham(M, σ) ≃ₜ* H¹_dR(M) / Γ_σ` is an isomorphism of topological groups.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 3 (the flux homomorphism and its kernel).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the flux group and the flux homomorphism).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold J ∞ M]
  [CompactSpace M] {σ : closedForms J M 2}
  [TopologicalSpace (deRhamCohomology J M 1)]
  [IsTopologicalAddGroup (deRhamCohomology J M 1)] [ContinuousSMul ℝ (deRhamCohomology J M 1)]
  [T2Space (deRhamCohomology J M 1)]

/-- **The endpoint flux is an open map.** On a compact Hausdorff boundaryless finite-dimensional
manifold with a symplectic form `σ`, the endpoint flux `G_σ → H¹_dR(M) / Γ_σ` is open, for the
`C^∞` topology on the group `G_σ` of final maps of diffeotopies preserving `σ`, any Hausdorff
topological vector space structure on the finite-dimensional space `H¹_dR(M)`, and the quotient
topology on `H¹_dR(M) / Γ_σ`. -/
theorem isOpenMap_endpointFlux (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    IsOpenMap (endpointFlux σ) := by
  have hσc : SmoothForm.IsClosed σ.val :=
    (SmoothForm.isClosed_def _).2 ((mem_closedForms J σ.val).1 σ.property)
  -- Symplectic vector fields `Y i` whose classes form a basis `b` of `H¹_dR(M)`.
  let b := Module.finBasis ℝ (deRhamCohomology J M 1)
  choose Y hY using fun i ↦ hσ.interiorClass_surjective (b i)
  have hc (i) : IsCompleteVectorField (Y i).val :=
    isCompleteVectorField_of_compactSpace ((Y i).val.contMDiff.of_le (by simp))
  -- The ordered flow `ψ c` of the `Y i` for the times `c i`, along time functions `r ↦ c i * r`.
  have hΦ (c : Fin (Module.finrank ℝ (deRhamCohomology J M 1)) → ℝ) :=
    Diffeotopy.timeSlice_orderedGlobalFlowDiffeotopy_mem_diffeomorphStabilizer hσc
      (fun i ↦ (Y i).property) hc (fun i r ↦ c i * r) (fun _ ↦ contDiff_const.mul contDiff_id)
      fun i ↦ mul_zero (c i)
  let ψ : (Fin (Module.finrank ℝ (deRhamCohomology J M 1)) → ℝ) →
      SmoothForm.isotopyStabilizer σ.val := fun c ↦
    ⟨_, SmoothForm.final_mem_isotopyStabilizer (hΦ c)⟩
  have hψapply (c) : ⇑(ψ c : M ≃ₘ⟮J, J⟯ M) = orderedFlowOf (fun i ↦ (Y i).val) c := by
    simp [ψ, Diffeotopy.final_def, Diffeotopy.timeSlice_orderedGlobalFlowDiffeotopy]
  have hψ : Continuous fun c ↦ (ψ c : M ≃ₘ⟮J, J⟯ M) :=
    ContMDiff.continuous_diffeomorphWeakWhitney ((contMDiff_orderedFlowOf_uncurry le_top
      (fun i ↦ (Y i).val.contMDiff) hc).congr fun p ↦ congrFun (hψapply p.1) p.2)
  have hψ₀ : ψ 0 = 1 :=
    Subtype.ext <| DFunLike.coe_injective <| (hψapply 0).trans (orderedFlowOf_zero _)
  -- The endpoint flux of `ψ c` is the class of `∑ i, c i b i`.
  have hψflux (c) : endpointFlux σ (ψ c) =
      Multiplicative.ofAdd ((b.equivFun.symm c : deRhamCohomology J M 1) :
        deRhamCohomology J M 1 ⧸ fluxGroup σ) := by
    rw [endpointFlux_apply _ (hΦ c) rfl,
      Diffeotopy.flux_orderedGlobalFlowDiffeotopy σ fun i ↦ (Y i).property]
    simp [Module.Basis.equivFun_symm_apply, hY]
  -- The map `c ↦ [flux(φ) + ∑ i, c i b i]` is open.
  have hopen (e : deRhamCohomology J M 1 ⧸ fluxGroup σ) :
      IsOpenMap fun c ↦ Multiplicative.ofAdd
        (e + ((b.equivFun.symm c : deRhamCohomology J M 1) :
          deRhamCohomology J M 1 ⧸ fluxGroup σ)) :=
    isOpenMap_ofAdd.comp ((isOpenMap_add_left e).comp (QuotientAddGroup.isOpenMap_coe.comp
      b.equivFun.symm.toContinuousLinearEquiv.toHomeomorph.isOpenMap))
  intro U hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨φ, hφU, rfl⟩
  -- The maps `φ * ψ c` lie in `U` for `c` in an open neighbourhood `W` of `0`.
  have hW : IsOpen ((fun c ↦ φ * ψ c) ⁻¹' U) := by
    refine hU.preimage (continuous_induced_rng.2 ?_)
    simp only [Function.comp_def, Subgroup.coe_mul]
    exact continuous_const.mul hψ
  refine mem_of_superset ((hopen (Multiplicative.toAdd (endpointFlux σ φ)) _ hW).mem_nhds
    ⟨0, by simpa [hψ₀] using hφU, by simp⟩) ?_
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨φ * ψ c, hc, by simp [hψflux, ofAdd_add]⟩

/-- **The flux isomorphism is an open map.** On a compact Hausdorff boundaryless
finite-dimensional manifold with a symplectic form `σ`, the isomorphism
`G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` induced by the endpoint flux is open, for the quotient
topology induced from the `C^∞` topology on `G_σ`, any Hausdorff topological vector space structure
on `H¹_dR(M)`, and the quotient topology on `H¹_dR(M) / Γ_σ`. So its inverse is continuous. -/
theorem isOpenMap_quotientHamiltonianGroupEquiv (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    IsOpenMap (quotientHamiltonianGroupEquiv σ hσ) := by
  have hcomp : (quotientHamiltonianGroupEquiv σ hσ) ∘ QuotientGroup.mk = endpointFlux σ :=
    funext (quotientHamiltonianGroupEquiv_mk σ hσ)
  exact IsOpenMap.of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective
    (hcomp ▸ isOpenMap_endpointFlux hσ)

/-- **The endpoint flux is continuous.** On a compact Hausdorff boundaryless finite-dimensional
manifold with a symplectic form `σ`, the endpoint flux `G_σ → H¹_dR(M) / Γ_σ` is continuous, for
the `C^∞` topology on the group `G_σ` of final maps of diffeotopies preserving `σ`, any Hausdorff
topological vector space structure on the finite-dimensional space `H¹_dR(M)`, and the quotient
topology on `H¹_dR(M) / Γ_σ`. -/
theorem continuous_endpointFlux (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    Continuous (endpointFlux σ) := by
  have hσc : SmoothForm.IsClosed σ.val :=
    (SmoothForm.isClosed_def _).2 ((mem_closedForms J σ.val).1 σ.property)
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ :=
    SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal ⟨hσc, hσ⟩
  -- The class `[-θ]` modulo `Γ_σ` depends continuously on the graph of the closed one-form `θ`.
  let sec : closedForms J M 1 → C^∞⟮J, M; J.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle J M⟯ :=
    fun θ ↦ (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap
  let c : closedForms J M 1 → Multiplicative (deRhamCohomology J M 1 ⧸ fluxGroup σ) := fun θ ↦
    Multiplicative.ofAdd ((-deRhamCohomology.mk J 1 θ : deRhamCohomology J M 1) :
      deRhamCohomology J M 1 ⧸ fluxGroup σ)
  let : TopologicalSpace (closedForms J M 1) := .induced sec inferInstance
  have hc : Continuous c := continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp
    (deRhamCohomology.continuous_mk_of_continuous_manifoldWeakWhitney continuous_induced_dom
      (θ := id) fun θ x ↦ ContMDiffSection.toContMDiffMap_apply _ x).neg)
  refine continuous_of_continuousAt_one (endpointFlux σ) ?_
  intro W hW
  rw [map_one] at hW
  -- A neighbourhood `N` of the zero section on whose closed one-forms `c` takes values in `W`.
  obtain ⟨N, hN, hNW⟩ := mem_comap.1 (nhds_induced sec (0 : closedForms J M 1) ▸
    hc.continuousAt (x := 0) (by simpa [c] using hW))
  rw [mem_map, Topology.IsInducing.subtypeVal.nhds_eq_comap, Subgroup.coe_one, Diffeomorph.one_def,
    mem_comap]
  refine ⟨_, φ.eventually_exists_endpointFlux_eq_neg_and_mem (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1)
    hφσ σ.property (by simpa [sec] using hN), fun g hg ↦ ?_⟩
  obtain ⟨θ, -, -, -, hθN, _, hflux⟩ :=
    hg (SmoothForm.isotopyStabilizer_le_diffeomorphStabilizer g.property)
  change endpointFlux σ g ∈ W
  rw [show endpointFlux σ g = c θ from hflux]
  exact hNW hθN

/-- **The flux isomorphism is an isomorphism of topological groups.** On a compact Hausdorff
boundaryless finite-dimensional manifold with a symplectic form `σ`, the endpoint flux induces an
isomorphism of topological groups `G_σ ⧸ Ham(M, σ) ≃ₜ* H¹_dR(M) / Γ_σ`, for the quotient
topology induced from the `C^∞` topology on `G_σ`, any Hausdorff topological vector space
structure on `H¹_dR(M)`, and the quotient topology on `H¹_dR(M) / Γ_σ`. Since `G_σ` is the
identity path component `Symp₀(M, σ)` of the symplectomorphism group
(`TauCeti.SmoothTwoForm.IsSymplectic.stabilizerPathComponentOne_eq_isotopyStabilizer`), this is
the homeomorphism `Symp₀(M, σ) / Ham(M, σ) ≃ H¹_dR(M) / Γ_σ`. -/
def quotientHamiltonianGroupContinuousMulEquiv (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    SmoothForm.isotopyStabilizer σ.val ⧸
        (SmoothForm.hamiltonianGroup σ.val).subgroupOf (SmoothForm.isotopyStabilizer σ.val) ≃ₜ*
      Multiplicative (deRhamCohomology J M 1 ⧸ fluxGroup σ) :=
  have hcont : Continuous (quotientHamiltonianGroupEquiv σ hσ) :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 <| by
      simpa only [Function.comp_def, quotientHamiltonianGroupEquiv_mk] using
        continuous_endpointFlux hσ
  { quotientHamiltonianGroupEquiv σ hσ with
    continuous_toFun := hcont
    continuous_invFun := ((quotientHamiltonianGroupEquiv σ hσ).toEquiv.toHomeomorphOfContinuousOpen
      hcont (isOpenMap_quotientHamiltonianGroupEquiv hσ)).symm.continuous }

/-- The isomorphism of topological groups `G_σ ⧸ Ham(M, σ) ≃ₜ* H¹_dR(M) / Γ_σ` sends the class of
`φ` to the endpoint flux of `φ`. -/
@[simp]
theorem quotientHamiltonianGroupContinuousMulEquiv_mk (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    (φ : SmoothForm.isotopyStabilizer σ.val) :
    quotientHamiltonianGroupContinuousMulEquiv hσ φ = endpointFlux σ φ :=
  quotientHamiltonianGroupEquiv_mk σ hσ φ

end TauCeti
