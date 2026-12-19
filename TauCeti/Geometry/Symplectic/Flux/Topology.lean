/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Geometry.Symplectic.Flux.DiagonalChart
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Kernel
import TauCeti.Geometry.Manifold.DeRham.FiniteDimensional.Continuous

/-!
# The endpoint flux is a continuous open map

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

**Symplectomorphisms near the identity are symplectically isotopic to it**
(`TauCeti.isotopyStabilizer_mem_nhdsWithin_one`). In the Weinstein chart `φ : U ≃ V` of the
diagonal of `(M × M, pr₂^* σ - pr₁^* σ)`, a diffeomorphism `k` close to the identity in the `C^∞`
topology is read as a one-form `θ` close to zero, with `φ⁻¹(θ_x) = (f x, k (f x))` for a
diffeomorphism `f`, and for `θ` close enough to zero the graphs of `t θ`, `t ∈ [0, 1]`, are carried
to the graphs of a diffeotopy `h_t` from the identity to `k`
(`Diffeomorph.eventually_exists_diffeotopy_final_eq_and_flux_eq_neg_and_mem`). When `k` preserves
`σ`, the form `θ` is closed, every `h_t` preserves `σ` and the flux of `h` is `-[θ]`. So `G_σ` is a
neighbourhood of the identity in the group of all diffeomorphisms preserving `σ`.

**The endpoint flux is continuous** (`TauCeti.continuous_endpointFlux`). Being a homomorphism of
topological groups, it is enough to check continuity at the identity. There the endpoint flux of `k`
is the class of `-[θ]`, and the class `[θ] ∈ H¹_dR(M)` of a closed one-form depends continuously on
its graph in the `C^∞` topology
(`TauCeti.deRhamCohomology.continuous_mk_of_continuous_manifoldWeakWhitney`), so it is close to
`0` when `k` is close to the identity.

Consequently the isomorphism `G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` induced by the endpoint flux
(`TauCeti.quotientHamiltonianGroupEquiv`) is an open map for the quotient topology of
`G_σ ⧸ Ham(M, σ)` (`TauCeti.isOpenMap_quotientHamiltonianGroupEquiv`), and it is continuous, so it
is a homeomorphism (`TauCeti.isHomeomorph_quotientHamiltonianGroupEquiv`).

## Main results

* `TauCeti.isOpenMap_endpointFlux`: the endpoint flux `G_σ → H¹_dR(M) / Γ_σ` is an open map.
* `TauCeti.isOpenMap_quotientHamiltonianGroupEquiv`: the flux isomorphism
  `G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` is an open map.
* `TauCeti.eventually_exists_endpointFlux_eq_neg_and_mem`: a diffeomorphism preserving `σ` close
  to the identity lies in `G_σ`, and its endpoint flux is the class of `-[θ]` for a closed one-form
  `θ` whose graph is close to the zero section.
* `TauCeti.isotopyStabilizer_mem_nhdsWithin_one`: `G_σ` is a neighbourhood of the identity in the
  group of diffeomorphisms preserving `σ`.
* `TauCeti.continuous_endpointFlux`: the endpoint flux is continuous.
* `TauCeti.isHomeomorph_quotientHamiltonianGroupEquiv`: the flux isomorphism
  `G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` is a homeomorphism.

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

omit [TopologicalSpace (deRhamCohomology J M 1)] [IsTopologicalAddGroup (deRhamCohomology J M 1)]
  [ContinuousSMul ℝ (deRhamCohomology J M 1)] [T2Space (deRhamCohomology J M 1)] in
/-- **The endpoint flux near the identity in the `C^∞` topology.** Let `σ` be a symplectic form on
a compact Hausdorff boundaryless finite-dimensional manifold `M`, and let `N` be a neighbourhood of
the zero section in the weak Whitney topology on the `C^∞` maps `M → T*M`. Every diffeomorphism
`k` preserving `σ` and close enough to the identity in the `C^∞` topology lies in `G_σ`, and its
endpoint flux is the class of `-[θ]` modulo the flux group, for a closed one-form `θ` whose graph
lies in `N`. -/
theorem eventually_exists_endpointFlux_eq_neg_and_mem (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {N : Set C^∞⟮J, M; J.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle J M⟯}
    (hN : N ∈ 𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm J M ℝ 1)).toContMDiffMap) :
    ∀ᶠ k : M ≃ₘ⟮J, J⟯ M in 𝓝 1, k ∈ SmoothForm.diffeomorphStabilizer σ.val →
      ∃ θ : closedForms J M 1, (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap ∈ N ∧
        ∃ h : k ∈ SmoothForm.isotopyStabilizer σ.val,
          endpointFlux σ ⟨k, h⟩ = Multiplicative.ofAdd
            ((-deRhamCohomology.mk J 1 θ : deRhamCohomology J M 1) :
              deRhamCohomology J M 1 ⧸ fluxGroup σ) := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hσc : SmoothForm.IsClosed σ.val :=
    (SmoothForm.isClosed_def _).2 ((mem_closedForms J σ.val).1 σ.property)
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ :=
    (⟨hσc, hσ⟩ : SmoothTwoForm.IsSymplectic σ.val).exists_diffeomorph_opens_cotangent_diagonal
  have ht : Tendsto (fun k : M ≃ₘ⟮J, J⟯ M ↦ k.toContMDiffMap) (𝓝 1) (𝓝 ContMDiffMap.id) :=
    Diffeomorph.toContMDiffMap_one (I := J) (M := M) (n := ∞) ▸
      Diffeomorph.continuous_toContMDiffMap.tendsto 1
  filter_upwards [ht.eventually (φ.eventually_exists_diffeotopy_final_eq_and_flux_eq_neg_and_mem
    (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ σ.property hN)] with k hk hkσ
  obtain ⟨θ, -, -, -, hθN, G, hslice, hfin, _, hflux⟩ := hk ((SmoothForm.mpullback_congr _
    k.contMDiff (Diffeomorph.coe_toContMDiffMap k) σ.val).trans
      (SmoothForm.mem_diffeomorphStabilizer.1 hkσ))
  have hGk : G.final = k :=
    Diffeomorph.ext fun x ↦ (congrFun hfin x).trans (by rw [Diffeomorph.coe_toContMDiffMap])
  refine ⟨θ, hθN, hGk ▸ SmoothForm.final_mem_isotopyStabilizer hslice, ?_⟩
  rw [endpointFlux_apply _ hslice hGk, hflux]

omit [TopologicalSpace (deRhamCohomology J M 1)] [IsTopologicalAddGroup (deRhamCohomology J M 1)]
  [ContinuousSMul ℝ (deRhamCohomology J M 1)] [T2Space (deRhamCohomology J M 1)] in
/-- **Symplectomorphisms near the identity are symplectically isotopic to it.** On a compact
Hausdorff boundaryless finite-dimensional manifold with a symplectic form `σ`, every diffeomorphism
preserving `σ` and close enough to the identity in the `C^∞` topology is the final map of a smooth
diffeotopy preserving `σ` at every time: the group `G_σ` is a neighbourhood of the identity in the
group of diffeomorphisms preserving `σ`. -/
theorem isotopyStabilizer_mem_nhdsWithin_one (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    (SmoothForm.isotopyStabilizer σ.val : Set (M ≃ₘ⟮J, J⟯ M)) ∈
      𝓝[(SmoothForm.diffeomorphStabilizer σ.val : Set (M ≃ₘ⟮J, J⟯ M))] 1 := by
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [eventually_exists_endpointFlux_eq_neg_and_mem hσ univ_mem] with k hk hkσ
  obtain ⟨-, -, h, -⟩ := hk hkσ
  exact h

/-- **The endpoint flux is continuous.** On a compact Hausdorff boundaryless finite-dimensional
manifold with a symplectic form `σ`, the endpoint flux `G_σ → H¹_dR(M) / Γ_σ` is continuous, for
the `C^∞` topology on the group `G_σ` of final maps of diffeotopies preserving `σ`, any Hausdorff
topological vector space structure on the finite-dimensional space `H¹_dR(M)`, and the quotient
topology on `H¹_dR(M) / Γ_σ`. -/
theorem continuous_endpointFlux (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    Continuous (endpointFlux σ) := by
  -- The class of a closed one-form depends continuously on its graph.
  let _ : TopologicalSpace (closedForms J M 1) := TopologicalSpace.induced
    (fun θ ↦ (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap) inferInstance
  have hmk : Continuous fun θ : closedForms J M 1 ↦ deRhamCohomology.mk J 1 θ :=
    deRhamCohomology.continuous_mk_of_continuous_manifoldWeakWhitney continuous_induced_dom
      fun θ x ↦ ContMDiffSection.toContMDiffMap_apply _ x
  let T : deRhamCohomology J M 1 → Multiplicative (deRhamCohomology J M 1 ⧸ fluxGroup σ) :=
    fun c ↦ Multiplicative.ofAdd ((-c : deRhamCohomology J M 1) :
      deRhamCohomology J M 1 ⧸ fluxGroup σ)
  have hT : Continuous T :=
    continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp continuous_neg)
  refine continuous_of_continuousAt_one _ fun O hO ↦ mem_map.2 ?_
  rw [map_one] at hO
  -- Graphs of closed one-forms near zero have classes in the preimage of `O` under `T`.
  have hT₀ : T (deRhamCohomology.mk J 1 (0 : closedForms J M 1)) = 1 := by
    simp [T]
  have hpre : (fun θ ↦ T (deRhamCohomology.mk J 1 θ)) ⁻¹' O ∈ 𝓝 (0 : closedForms J M 1) :=
    (hT.comp hmk).continuousAt.preimage_mem_nhds (by rwa [Function.comp_apply, hT₀])
  rw [nhds_induced] at hpre
  obtain ⟨N, hN, hNO⟩ := mem_comap.1 hpre
  replace hN : N ∈ 𝓝 (SmoothForm.degreeOneEquiv (0 : SmoothForm J M ℝ 1)).toContMDiffMap := by
    simpa using hN
  -- Restrict the statement for all diffeomorphisms near the identity to `G_σ`.
  filter_upwards [(continuous_subtypeVal.tendsto
    (1 : SmoothForm.isotopyStabilizer σ.val)).eventually
      (eventually_exists_endpointFlux_eq_neg_and_mem hσ hN)] with k hk
  obtain ⟨θ, hθN, h, hflux⟩ := hk (SmoothForm.isotopyStabilizer_le_diffeomorphStabilizer k.property)
  rw [Subtype.coe_eta k h] at hflux
  rw [mem_preimage, hflux]
  exact hNO hθN

/-- **The flux isomorphism is a homeomorphism.** On a compact Hausdorff boundaryless
finite-dimensional manifold with a symplectic form `σ`, the isomorphism
`G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` induced by the endpoint flux is a homeomorphism, for the
quotient topology induced from the `C^∞` topology on `G_σ`, any Hausdorff topological vector space
structure on `H¹_dR(M)`, and the quotient topology on `H¹_dR(M) / Γ_σ`. -/
theorem isHomeomorph_quotientHamiltonianGroupEquiv (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    IsHomeomorph (quotientHamiltonianGroupEquiv σ hσ) := by
  have hcomp : (quotientHamiltonianGroupEquiv σ hσ) ∘ QuotientGroup.mk = endpointFlux σ :=
    funext (quotientHamiltonianGroupEquiv_mk σ hσ)
  exact ⟨(QuotientGroup.isQuotientMap_mk _).continuous_iff.2
      (hcomp ▸ continuous_endpointFlux hσ),
    isOpenMap_quotientHamiltonianGroupEquiv hσ, (quotientHamiltonianGroupEquiv σ hσ).bijective⟩

end TauCeti
