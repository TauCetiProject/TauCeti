/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.InductiveLimit
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Kernel.Symplectic
import TauCeti.Analysis.LocallyConvex.OpenHomomorphism
import TauCeti.Geometry.Manifold.DeRham.CompactSupport.FinestTopology
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.FiniteDimensional
import TauCeti.Geometry.Symplectic.Flux.CompactSupport.DiagonalChart
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney
import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# The compactly supported flux is an isomorphism of topological groups modulo `Ham_c`

Let `σ` be a symplectic form on a manifold `M`, which need not be compact. The group
`Symp_(c,0)(M, σ)` of final diffeomorphisms of compactly supported symplectic isotopies
(`TauCeti.SmoothForm.compactIsotopyStabilizer σ`) carries the inductive limit topology of
`Diffeomorph.compactSupportTopology`: the finest group topology for which the subgroups of the
elements equal to the identity outside a compact set `K`, with their weak Whitney (`C^∞`)
topologies, are continuously included. Paths and compact families in this group are treated in
`TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer.Topology`, for any smooth form `σ`. This file
proves that the flux is continuous and open.

The compactly supported endpoint flux `Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c)` is continuous
(`TauCeti.continuous_compactEndpointFlux`) and open (`TauCeti.isOpenMap_compactEndpointFlux`), for
the quotient topology of `H¹_c(M)`
(`TauCeti.compactlySupportedDeRhamCohomology.quotientTopology`). Hence on a connected manifold the
isomorphism which it induces is an isomorphism of topological groups
`Symp_(c,0) ⧸ Ham_c ≃ₜ* H¹_c(M) / Γ_(σ,c)`
(`TauCeti.quotientCompactHamiltonianGroupContinuousMulEquiv`).

For the continuity of the flux, the universal property of the topology reduces the statement to
diffeomorphisms supported in one compact set `K` and near the identity. Such a diffeomorphism `g` is
read in a Weinstein chart of the diagonal as a small closed one-form `θ` vanishing outside `K`, and
its flux is the class of `-[θ]_c`
(`TauCeti.SmoothTwoForm.IsSymplectic.eventually_exists_compactEndpointFlux_eq_neg`). The class of
`θ` depends continuously on `θ`, since all these forms vanish outside `K`. This argument fails for
the weak Whitney topology on all of `Symp_(c,0)`: there, symplectomorphisms of nonzero flux may tend
to the identity while their supports escape to infinity.

For the openness, every class `a` in `H¹_c(M)` is the class of `ι_X σ` for a compactly supported
symplectic vector field `X`, whose flow is a continuous path in `Symp_(c,0)(M, σ)` with flux `c a`
at time `c` (`TauCeti.exists_continuous_compactEndpointFlux_eq_ofAdd_smul`). When `H¹_c(M)` is
finite-dimensional, composing the flows for the vectors of a basis shows that the flux is open. In
general `H¹_c(M)` has countable dimension, and its topology is the finest locally convex topology
(`TauCeti.compactlySupportedDeRhamCohomology.continuous_seminorm`, for the symplectic orientation of
`M`). So a neighbourhood of `0` is obtained by bounding each of the countably many coordinates
separately, and products of flows for sufficiently small times stay in a given neighbourhood of the
identity (`MonoidHom.isOpenMap_of_forall_exists_lift`).

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.eventually_exists_compactEndpointFlux_eq_neg`: the flux of a
  symplectomorphism supported in `K` and near the identity.
* `TauCeti.continuous_compactEndpointFlux`: the compactly supported endpoint flux is continuous.
* `TauCeti.isOpenMap_compactEndpointFlux`: the compactly supported endpoint flux is open.
* `TauCeti.quotientCompactHamiltonianGroupContinuousMulEquiv`: the flux isomorphism
  `Symp_(c,0) ⧸ Ham_c ≃ₜ* H¹_c(M) / Γ_(σ,c)` is an isomorphism of topological groups.

## References

* Augustin Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 4 (the flux homomorphism on compactly supported symplectomorphisms).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology TauCeti.FixingSubgroupWeakWhitney TauCeti.ManifoldWeakWhitney

namespace TauCeti

/-! ### Continuity and openness of the compactly supported endpoint flux -/

section Flux

open SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold J ∞ M]

/-- **The compactly supported endpoint flux of a symplectomorphism near the identity.** Let `σ` be
a symplectic form on a Hausdorff second-countable manifold `M`, which need not be compact, let
`K ⊆ M` be compact and let `N` be a neighbourhood of the zero section in the weak Whitney topology
on the `C^∞` maps `M → T*M`. Every symplectomorphism `g` which is the identity outside `K` and close
enough to the identity in the weak Whitney topology lies in `Symp_(c,0)(M, σ)`, and its compactly
supported endpoint flux is the class of `-[θ]_c` for a closed one-form `θ` which vanishes outside
`K` and whose graph lies in `N`. -/
theorem SmoothTwoForm.IsSymplectic.eventually_exists_compactEndpointFlux_eq_neg
    [SecondCountableTopology M] {σ : SmoothTwoForm J M} (hσ : σ.IsSymplectic) {K : Set M}
    (hK : IsCompact K) {N : Set C^∞⟮J, M; J.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle J M⟯}
    (hN : N ∈ 𝓝 (0 : ContMDiffSection J (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace J x →L[ℝ] ℝ).toContMDiffMap) :
    ∀ᶠ g : Diffeomorph.fixingSubgroup (I := J) (n := ∞) Kᶜ in 𝓝 1,
      (g : M ≃ₘ⟮J, J⟯ M) ∈ diffeomorphStabilizer σ →
      ∃ θ : compactlySupportedClosedForms J M 1, (∀ x ∉ K, θ.val.val x = 0) ∧
        (degreeOneEquiv θ.val).toContMDiffMap ∈ N ∧
        ∃ h : (g : M ≃ₘ⟮J, J⟯ M) ∈ compactIsotopyStabilizer σ,
          compactEndpointFlux ⟨σ, hσ.isClosed.mem_closedForms⟩ ⟨g, h⟩ = Multiplicative.ofAdd
            ((-compactlySupportedDeRhamCohomology.mk J 1 θ :
              compactlySupportedDeRhamCohomology J M 1) :
              compactlySupportedDeRhamCohomology J M 1 ⧸
                compactFluxGroup ⟨σ, hσ.isClosed.mem_closedForms⟩) := by
  obtain ⟨U, V, φ, hφ₀', hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  have hφ₀ := fun x ↦ (hφ₀' x).imp fun _ h ↦ h.1
  filter_upwards [φ.eventually_exists_diffeotopy_final_eq_of_mem_diffeomorphStabilizer_of_isCompact
    hφ₀ hφσ hK hN] with g hg hgσ
  obtain ⟨θ, -, -, -, hθK, hθN, hθ, hV, F, G, hgr, hGK, hfin, hslice⟩ := hg hgσ
  let θc : compactlySupportedClosedForms J M 1 :=
    ⟨θ, (mem_compactlySupportedClosedForms J).mpr ⟨(mem_compactlySupportedForms J).mpr
      (HasCompactSupport.intro hK hθK), hθ.mem_closedForms⟩⟩
  refine ⟨θc, hθK, hθN, hfin ▸ final_mem_compactIsotopyStabilizer hK hGK hslice, ?_⟩
  rw [compactEndpointFlux_apply _ hK hGK hslice hfin
      (G.fluxForm_mem_compactlySupportedForms σ hK hGK),
    φ.compactFlux_eq_neg_of_symm_section_smul_eq_graph hφ₀ hφσ hσ.isClosed.mem_closedForms (θ := θc)
      hV hgr (final_mem_diffeomorphStabilizer hslice)]

-- Opened only here, so that the neighbourhoods of the identity in the preceding theorem can only be
-- those of the weak Whitney topology on `Diffeomorph.fixingSubgroup Kᶜ`.
open scoped TauCeti.DiffeomorphCompactSupport

variable [SigmaCompactSpace M] {σ : closedForms J M 2}

/-- **The compactly supported endpoint flux is continuous.** Let `σ` be a symplectic form on a
Hausdorff σ-compact boundaryless finite-dimensional manifold `M`, which need not be compact. The
compactly supported endpoint flux `Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c)` is continuous, for the
inductive limit topology on `Symp_(c,0)(M, σ)` and the quotient topology of `H¹_c(M)`. -/
theorem continuous_compactEndpointFlux (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    letI := compactlySupportedDeRhamCohomology.quotientTopology J M
    Continuous (compactEndpointFlux σ) := by
  let := compactlySupportedDeRhamCohomology.quotientTopology J M
  let := compactlySupportedClosedForms.testTopology J M
  have := compactlySupportedDeRhamCohomology.isTopologicalAddGroup_quotientTopology
    (I := J) (M := M)
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hσs : SmoothTwoForm.IsSymplectic σ.val :=
    ⟨SmoothForm.mem_closedForms_iff_isClosed.1 σ.property, hσ⟩
  -- By the universal property it suffices to treat the diffeomorphisms supported in a compact `K`.
  refine (Diffeomorph.continuous_compactSupportTopology_iff _).2 fun K hK ↦ ?_
  have := Diffeomorph.isTopologicalGroup_fixingSubgroup_compl (I := J) (n := ∞) hK
  let flux := (compactEndpointFlux σ).comp
    (Diffeomorph.compactSupportStage (compactIsotopyStabilizer σ.val) K)
  -- The class `[-θ]_c` modulo `Γ_(σ,c)` depends continuously on the graph of the closed one-form
  -- `θ`, as long as `θ` vanishes outside `K`.
  let Z := {θ : compactlySupportedClosedForms J M 1 // ∀ x ∉ K, θ.val.val x = 0}
  let sec : Z → C^∞⟮J, M; J.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle J M⟯ :=
    fun θ ↦ (degreeOneEquiv θ.val.val).toContMDiffMap
  let : TopologicalSpace Z := .induced sec inferInstance
  have hc : Continuous fun θ : Z ↦ Multiplicative.ofAdd
      ((-compactlySupportedDeRhamCohomology.mk J 1 θ.val :
        compactlySupportedDeRhamCohomology J M 1) :
        compactlySupportedDeRhamCohomology J M 1 ⧸ compactFluxGroup σ) :=
    continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp
      (compactlySupportedDeRhamCohomology.continuous_mk.comp
        (compactlySupportedClosedForms.continuous_testTopology_of_continuous_toContMDiffMap hK
          (fun θ : Z ↦ θ.property) continuous_induced_dom)).neg)
  refine continuous_of_continuousAt_one flux fun W hW ↦ ?_
  rw [map_one] at hW
  -- A neighbourhood `N` of the zero section on whose closed one-forms `[-θ]_c` lies in `W`.
  let z : Z := ⟨0, fun _ _ ↦ rfl⟩
  obtain ⟨N, hN, hNW⟩ := mem_comap.1 (nhds_induced sec z ▸
    hc.continuousAt (x := z) (by simpa [z] using hW))
  rw [mem_map]
  filter_upwards [(continuous_subtypeVal.tendsto' 1 1 rfl).eventually
    (hσs.eventually_exists_compactEndpointFlux_eq_neg hK (N := N) (by simpa [sec, z] using hN))]
    with g hg
  obtain ⟨θ, hθK, hθN, h, hflux⟩ :=
    hg (isotopyStabilizer_le_diffeomorphStabilizer
      (compactIsotopyStabilizer_le_isotopyStabilizer g.property))
  have hθW := hNW (show (⟨θ, hθK⟩ : Z) ∈ sec ⁻¹' N from hθN)
  rw [mem_preimage, ← hflux] at hθW
  have hg' : Diffeomorph.compactSupportStage (compactIsotopyStabilizer σ.val) K g = ⟨_, h⟩ :=
    Subtype.ext (Diffeomorph.coe_compactSupportStage _ K g)
  rwa [mem_preimage, MonoidHom.comp_apply, hg']

omit [SigmaCompactSpace M] in
/-- **Paths of symplectomorphisms with prescribed compactly supported flux.** Let `σ` be a
symplectic form on a Hausdorff boundaryless finite-dimensional manifold `M`, which need not be
compact. For every class `a` in `H¹_c(M)` there is a path `ψ` in `Symp_(c,0)(M, σ)` through the
identity, continuous for the inductive limit topology, such that `ψ c` has flux `c a` modulo
`Γ_(σ,c)` for every real number `c`: the flow of a compactly supported symplectic vector field. -/
theorem exists_continuous_compactEndpointFlux_eq_ofAdd_smul
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) (a : compactlySupportedDeRhamCohomology J M 1) :
    ∃ ψ : ℝ → compactIsotopyStabilizer σ.val, Continuous ψ ∧ ψ 0 = 1 ∧
      ∀ c : ℝ, compactEndpointFlux σ (ψ c) = Multiplicative.ofAdd
        ((c • a : compactlySupportedDeRhamCohomology J M 1) :
          compactlySupportedDeRhamCohomology J M 1 ⧸ compactFluxGroup σ) := by
  have hσc : SmoothForm.IsClosed σ.val :=
    (SmoothForm.isClosed_def _).2 ((mem_closedForms J σ.val).1 σ.property)
  obtain ⟨α, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective J 1 a
  have hK : IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) α.val.val) :=
    (mem_compactlySupportedForms J).mp ((mem_compactlySupportedClosedForms J).mp α.property).1
  -- The complete symplectic vector field `X = (σ♭)⁻¹ α`, whose flow for time `c` is `ψ c`.
  obtain ⟨X, hX, hXα, hc, hXK⟩ := hσ.exists_mem_symplecticVectorFields_interiorₗ_eq α
  have hΦK (c : ℝ) (t : unitInterval) :
      EqOn (fun x ↦ globalFlowDiffeotopy le_top X.contMDiff hc c (t, x)) id
        (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) α.val.val)ᶜ := fun x hx ↦
    globalFlowDiffeotopy_apply_of_eq_zero le_top X.contMDiff hc c (hXK x hx) t
  have hΦ (c : ℝ) :=
    Diffeotopy.timeSlice_globalFlowDiffeotopy_mem_diffeomorphStabilizer hσc hX hc c
  let ψ (c : ℝ) : compactIsotopyStabilizer σ.val :=
    ⟨_, final_mem_compactIsotopyStabilizer hK (hΦK c) (hΦ c)⟩
  have hψ (c : ℝ) : ⇑(ψ c : M ≃ₘ⟮J, J⟯ M) = flowOf X c := by
    simp [ψ, Diffeotopy.final_def, Diffeotopy.timeSlice_globalFlowDiffeotopy]
  refine ⟨ψ, ?_, Subtype.ext (DFunLike.coe_injective ((hψ 0).trans (funext (flowOf_zero X)))),
    fun c ↦ ?_⟩
  · refine Diffeomorph.continuous_compactSupportTopology_of_forall_mem_fixingSubgroup hK
      (fun c ↦ Diffeomorph.mem_fixingSubgroup_iff.2 fun x hx ↦ ?_)
      (ContMDiff.continuous_manifoldWeakWhitney (I' := 𝓘(ℝ)) ?_)
    · simpa [ψ, Diffeotopy.final_def, Diffeotopy.timeSlice_apply] using hΦK c 1 hx
    · have hflow : ContMDiff (𝓘(ℝ).prod J) J ∞ fun p : ℝ × M ↦ flowOf X p.1 p.2 := fun p ↦
        contMDiffAt_flowOf_comp le_top X.contMDiff contMDiffAt_fst contMDiffAt_snd
          (hc.mem_flowDomain p.1 p.2)
      exact hflow.congr fun p ↦ congrFun (hψ p.1) p.2
  · rw [compactEndpointFlux_apply _ hK (hΦK c) (hΦ c) rfl
      (Diffeotopy.fluxForm_mem_compactlySupportedForms _ σ.val hK (hΦK c)),
      Diffeotopy.compactFlux_def, ← map_smul]
    refine congrArg (fun φ : compactlySupportedClosedForms J M 1 ↦ Multiplicative.ofAdd
      (QuotientAddGroup.mk (s := compactFluxGroup σ) (compactlySupportedDeRhamCohomology.mk J 1 φ)))
      (Subtype.ext ?_)
    exact (Diffeotopy.fluxForm_globalFlowDiffeotopy hX hc c).trans (congrArg _ hXα)

/-- **The compactly supported endpoint flux is open.** Let `σ` be a symplectic form on a Hausdorff
σ-compact boundaryless finite-dimensional manifold `M`, which need not be compact. The compactly
supported endpoint flux `Symp_(c,0)(M, σ) → H¹_c(M) / Γ_(σ,c)` is an open map, for the inductive
limit topology on `Symp_(c,0)(M, σ)` and the quotient topology of `H¹_c(M)`. -/
theorem isOpenMap_compactEndpointFlux (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    letI := compactlySupportedDeRhamCohomology.quotientTopology J M
    IsOpenMap (compactEndpointFlux σ) := by
  let := compactlySupportedDeRhamCohomology.quotientTopology J M
  have := compactlySupportedDeRhamCohomology.isTopologicalAddGroup_quotientTopology
    (I := J) (M := M)
  -- Every seminorm on `H¹_c(M)` is continuous, by Poincaré duality for the symplectic orientation.
  have hsem (p : Seminorm ℝ (compactlySupportedDeRhamCohomology J M 1)) : Continuous p := by
    obtain h | ⟨k, hk⟩ : Module.finrank ℝ E = 0 ∨ ∃ k, Module.finrank ℝ E = k + 1 :=
      (Nat.eq_zero_or_pos _).imp_right fun h ↦ ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    · have := subsingleton_compactlySupportedDeRhamCohomology_of_finrank_lt (I := J) (k := 1) M
        (by omega)
      exact continuous_of_const fun x y ↦ by rw [Subsingleton.elim x y]
    · exact compactlySupportedDeRhamCohomology.continuous_seminorm (hσ.orientation hk) p
  exact MonoidHom.isOpenMap_of_forall_exists_lift hsem
    (compactlySupportedDeRhamCohomology.rank_le_aleph0 J M 1) (compactEndpointFlux σ)
    (QuotientAddGroup.mk' (compactFluxGroup σ)) QuotientAddGroup.isOpenMap_coe fun a ↦
      (exists_continuous_compactEndpointFlux_eq_ofAdd_smul hσ a).imp fun _ h ↦
        ⟨h.1.continuousAt, h.2⟩

end Flux

section Quotient

open SmoothForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold J ∞ M] [SigmaCompactSpace M]
  [ConnectedSpace M] {σ : closedForms J M 2}

open scoped TauCeti.DiffeomorphCompactSupport in
/-- **The compactly supported flux isomorphism is continuous.** Let `σ` be a symplectic form on a
connected Hausdorff σ-compact boundaryless finite-dimensional manifold `M`, which need not be
compact. The isomorphism `Symp_(c,0)(M, σ) ⧸ Ham_c(M, σ) ≃* H¹_c(M) / Γ_(σ,c)` induced by the
compactly supported endpoint flux is continuous, for the quotient of the inductive limit topology on
`Symp_(c,0)(M, σ)` and the quotient topology of `H¹_c(M)`. -/
theorem continuous_quotientCompactHamiltonianGroupEquiv
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    letI := compactlySupportedDeRhamCohomology.quotientTopology J M
    Continuous (quotientCompactHamiltonianGroupEquiv σ hσ) := by
  let := compactlySupportedDeRhamCohomology.quotientTopology J M
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
  simpa only [Function.comp_def, quotientCompactHamiltonianGroupEquiv_mk] using
    continuous_compactEndpointFlux hσ

open scoped TauCeti.DiffeomorphCompactSupport in
/-- **The compactly supported flux isomorphism is open.** Let `σ` be a symplectic form on a
connected Hausdorff σ-compact boundaryless finite-dimensional manifold `M`, which need not be
compact. The isomorphism `Symp_(c,0)(M, σ) ⧸ Ham_c(M, σ) ≃* H¹_c(M) / Γ_(σ,c)` induced by the
compactly supported endpoint flux is open, for the quotient of the inductive limit topology on
`Symp_(c,0)(M, σ)` and the quotient topology of `H¹_c(M)`. So its inverse is continuous. -/
theorem isOpenMap_quotientCompactHamiltonianGroupEquiv
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    letI := compactlySupportedDeRhamCohomology.quotientTopology J M
    IsOpenMap (quotientCompactHamiltonianGroupEquiv σ hσ) := by
  let := compactlySupportedDeRhamCohomology.quotientTopology J M
  have hcomp : quotientCompactHamiltonianGroupEquiv σ hσ ∘ QuotientGroup.mk =
      compactEndpointFlux σ := funext (quotientCompactHamiltonianGroupEquiv_mk σ hσ)
  exact IsOpenMap.of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective
    (hcomp ▸ isOpenMap_compactEndpointFlux hσ)

open scoped TauCeti.DiffeomorphCompactSupport in
/-- **The compactly supported flux isomorphism is an isomorphism of topological groups.** Let `σ` be
a symplectic form on a connected Hausdorff σ-compact boundaryless finite-dimensional manifold `M`,
which need not be compact. The compactly supported endpoint flux induces an isomorphism of
topological groups `Symp_(c,0)(M, σ) ⧸ Ham_c(M, σ) ≃ₜ* H¹_c(M) / Γ_(σ,c)`, for the quotient of the
inductive limit topology on `Symp_(c,0)(M, σ)` and the quotient topology of `H¹_c(M)`. The flux
group `Γ_(σ,c)` need not be discrete, and neither side need be Hausdorff. -/
def quotientCompactHamiltonianGroupContinuousMulEquiv
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    letI := compactlySupportedDeRhamCohomology.quotientTopology J M
    compactIsotopyStabilizer σ.val ⧸
        (compactHamiltonianGroup σ.val).subgroupOf (compactIsotopyStabilizer σ.val) ≃ₜ*
      Multiplicative (compactlySupportedDeRhamCohomology J M 1 ⧸ compactFluxGroup σ) :=
  letI := compactlySupportedDeRhamCohomology.quotientTopology J M
  { quotientCompactHamiltonianGroupEquiv σ hσ with
    continuous_toFun := continuous_quotientCompactHamiltonianGroupEquiv hσ
    continuous_invFun :=
      ((quotientCompactHamiltonianGroupEquiv σ hσ).toEquiv.toHomeomorphOfContinuousOpen
        (continuous_quotientCompactHamiltonianGroupEquiv hσ)
        (isOpenMap_quotientCompactHamiltonianGroupEquiv hσ)).symm.continuous }

/-- The isomorphism of topological groups `Symp_(c,0) ⧸ Ham_c ≃ₜ* H¹_c / Γ_(σ,c)` sends the class of
`φ` to its compactly supported endpoint flux. -/
@[simp]
theorem quotientCompactHamiltonianGroupContinuousMulEquiv_mk
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) (φ : compactIsotopyStabilizer σ.val) :
    quotientCompactHamiltonianGroupContinuousMulEquiv hσ φ = compactEndpointFlux σ φ :=
  quotientCompactHamiltonianGroupEquiv_mk σ hσ φ

end Quotient

end TauCeti
