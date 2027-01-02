/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
public import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.InductiveLimit
import TauCeti.Geometry.Manifold.VectorBundle.FiberScaling
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.LocallyContractible
import TauCeti.Topology.Algebra.Group.PathInduction
import TauCeti.Topology.Homotopy.Path

/-!
# Continuous paths of symplectomorphisms are homotopic to smooth symplectic isotopies

Let `σ` be a symplectic form on a manifold `M`, which need not be compact, and let `K ⊆ M` be
compact. Let `Symp_K(M, σ)` be the group of the diffeomorphisms preserving `σ` and equal to the
identity outside `K`, with the weak Whitney (`C^∞`) topology. A path in `Symp_K(M, σ)` is only
continuous, whereas the flux and the path classes of symplectic isotopies
(`TauCeti.Diffeotopy.PathClass`) are built from *smooth* isotopies. This file proves that every
continuous path `γ` in `Symp_K(M, σ)` from the identity is homotopic in `Symp_K(M, σ)`, with both
ends fixed, to the path traced by a smooth symplectic isotopy which is stationary near both time
ends (`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic_of_isCompact`). For
compact `M` and `K = M` this is the statement for the whole symplectomorphism group `Symp(M, σ)`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic`).

**Near the identity.** Read a symplectomorphism `g` near the identity in the Weinstein chart of the
diagonal as a closed one-form `θ` vanishing outside `K`. The images of the graphs of `t θ`,
`t ∈ [0, 1]`, are the graphs of a smooth symplectic isotopy from the identity to `g`, and its maps
are the inverse charts of the rescaled graphs (`Diffeomorph.diagonalChartSymm`). These depend
continuously on the rescaled graph, so for `g` close enough to the identity the whole isotopy stays
in any prescribed neighbourhood of the identity
(`Diffeomorph.eventually_exists_diffeotopy_path_forall_mem`). The flux of this isotopy is `-[θ]`,
where the graph of `θ` is as close to the zero section as we like
(`Diffeomorph.eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg`).

**Globally.** `Symp_K(M, σ)` is strongly locally contractible
(`SmoothTwoForm.IsSymplectic.stronglyLocallyContractibleSpace_diffeomorphStabilizer_subgroupOf`),
so the identity has a contractible, hence simply connected, neighbourhood `W₀`, and some smaller
neighbourhood `W` consists of the endpoints of smooth symplectic isotopies staying in `W₀`. If
`γ` from `1` to `g` is homotopic to the path of a smooth isotopy `φ`, and `q` is a path from `g`
whose right translate `q g⁻¹` stays in `W`, then `q g⁻¹` and the path of a smooth isotopy `ψ` to
its endpoint are homotopic in `W₀`, so `γ` followed by `q` is homotopic to the path of the
concatenation of `φ` and `ψ` (`TauCeti.Diffeotopy.exists_path_concat_homotopic`), which is
stationary near both time ends. Induction along the path (`TauCeti.path_induction_of_trans`) then
gives the statement for every path.

This treats paths only. The same replacement for homotopies between paths, which identifies the path
classes of smooth symplectic isotopies with the homotopy classes of continuous paths of
symplectomorphisms, is in `TauCeti.Geometry.Symplectic.Flux.DiagonalChart.HomotopySmoothing`.

## Main results

* `Diffeomorph.eventually_exists_diffeotopy_path_forall_mem`: for a Weinstein chart of the
  diagonal, every symplectomorphism supported in `K` and close enough to the identity is the
  endpoint of a smooth symplectic isotopy supported in `K` and staying in a prescribed neighbourhood
  of the identity.
* `Diffeomorph.eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg`: moreover the flux of
  this isotopy is minus the class of a closed one-form in a prescribed neighbourhood of zero.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic_of_isCompact`: every
  continuous path from the identity among the symplectomorphisms supported in `K` is homotopic
  there, with fixed ends, to the path of a smooth collared symplectic isotopy.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic`: on a compact symplectic
  manifold, every continuous path of symplectomorphisms from the identity is homotopic, with fixed
  ends, to the path of a smooth collared symplectic isotopy.
* `TauCeti.SmoothTwoForm.IsSymplectic.eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg`:
  on a compact symplectic manifold, every symplectomorphism close enough to the identity is the
  endpoint of a smooth symplectic isotopy which stays in a prescribed neighbourhood of the identity,
  and whose flux is minus the class of a closed one-form with graph in a prescribed neighbourhood of
  the zero section.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the universal cover of the identity component of the symplectomorphism group).
* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in Mathematics
  6 (1971), 329–346 (the chart of the symplectomorphism group near the identity).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney
  TauCeti.FixingSubgroupWeakWhitney

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {σ : SmoothTwoForm I M} {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- If the images under `φ⁻¹` of the graphs of the multiples `t θ` are the graphs of the time
slices of a diffeotopy `G`, and the image of the rescaled graph `S_t` of `θ` is the graph of the
inverse chart of `S_t`, then the time-`t` slice of `G` is that inverse chart. -/
private theorem timeSlice_eq_diagonalChartSymm {θ : SmoothForm I M ℝ 1}
    (hV : ∀ (t : unitInterval) x, TotalSpace.mk' (E →L[ℝ] ℝ) x
      (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) ∈ V) {F G : TauCeti.Diffeotopy I ∞ M}
    (hgr : ∀ t x, (φ.symm ⟨_, hV t x⟩ : M × M) = (F (t, x), G (t, F (t, x)))) (t : unitInterval)
    (hVt : ∀ x, (vectorBundleFiberSMul (t : ℝ)).comp
      (SmoothForm.degreeOneEquiv θ).toContMDiffMap x ∈ V) {f : M ≃ₘ⟮I, I⟯ M}
    (hf : ∀ x, (φ.symm ⟨_, hVt x⟩ : M × M) = (f x, φ.diagonalChartSymm
      ((vectorBundleFiberSMul (t : ℝ)).comp (SmoothForm.degreeOneEquiv θ).toContMDiffMap) (f x))) :
    G.timeSlice t = φ.diagonalChartSymm
      ((vectorBundleFiberSMul (t : ℝ)).comp (SmoothForm.degreeOneEquiv θ).toContMDiffMap) := by
  -- The rescaled graph is the graph of `t θ`, so both descriptions are of the same point of `V`.
  have hS (x : M) :
      (vectorBundleFiberSMul (t : ℝ)).comp (SmoothForm.degreeOneEquiv θ).toContMDiffMap x =
        TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) := by
    rw [vectorBundleFiberSMul_comp_toContMDiffMap, ← map_smul,
      ContMDiffSection.toContMDiffMap_apply]
  exact Diffeomorph.ext (congrFun (φ.timeSlice_eq_of_symm_section_smul_eq_graph hV hgr t
    fun x ↦ (congrArg (fun v ↦ (φ.symm v : M × M)) (Subtype.ext (hS x).symm)).trans (hf x)))

/-- **Short symplectic isotopies near the identity, with their flux.** Let `φ : U ≃ V` be a
Weinstein chart of the diagonal for a two-form `σ` on a manifold `M`, which need not be compact,
sending `(x, x)` to the zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`, and let `K
⊆ M` be compact. Let `N` be a neighbourhood of the identity in the group of diffeomorphisms
preserving `σ` and equal to the identity outside `K`, and `N₁` a neighbourhood of the zero section
among the smooth maps `M → T*M`, for the weak Whitney topologies. Every `g` in that group close
enough to the identity is the endpoint of a smooth isotopy `Ψ` through this group, whose path `p`
from the identity to `g` stays in `N`, and whose flux, when `σ` is closed, is `-[θ]` for a closed
one-form `θ` which vanishes outside `K` and has its graph in `N₁`. -/
theorem eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {K : Set M} (hK : IsCompact K)
    {N : Set ((SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (fixingSubgroup (I := I) (n := ∞) Kᶜ))} (hN : N ∈ 𝓝 1)
    {N₁ : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hN₁ : N₁ ∈ 𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap) :
    ∀ᶠ g in 𝓝 (1 : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (fixingSubgroup (I := I) (n := ∞) Kᶜ)),
      ∃ (Ψ : TauCeti.Diffeotopy I ∞ M) (p : Path 1 g),
        (∀ t, (p t).val.val = Ψ.timeSlice t) ∧ (∀ t, p t ∈ N) ∧
        ∃ θ : closedForms I M 1, (∀ x ∉ K, θ.val.val x = 0) ∧
          (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap ∈ N₁ ∧
          ∀ (hσ : σ ∈ closedForms I M 2) (hΨ : Ψ.final ∈ SmoothForm.diffeomorphStabilizer σ),
            Ψ.flux ⟨σ, hσ⟩ hΨ = -deRhamCohomology.mk I 1 θ := by
  set Z := (0 : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯).toContMDiffMap
  rw [(isEmbedding_subgroupOf_fixingSubgroup_toContMDiffMap _ _).isInducing.nhds_eq_comap] at hN
  obtain ⟨N', hN', hN'N⟩ := mem_comap.1 hN
  -- The maps near the zero section and equal to it outside `K` are read as graphs by the inverse
  -- chart, with inverse chart in `N'`; an open set `B'` cuts them out.
  obtain ⟨B', hB'o, hZB', hB'B⟩ := mem_nhdsWithin.1
    ((φ.eventually_exists_symm_eq_graph_diagonalChartSymm_of_isCompact hφ₀ hK).and
      ((φ.tendsto_diagonalChartSymm_of_isCompact hφ₀ hK).eventually
        (mem_nhdsWithin_of_mem_nhds hN')))
  -- The rescalings of `Z` by `s ∈ [0, 1]` are `Z`, so the maps all of whose rescalings lie in `B'`
  -- form a neighbourhood of `Z`.
  have hO : ∀ᶠ S in 𝓝 Z, ∀ s ∈ Icc (0 : ℝ) 1, (vectorBundleFiberSMul s).comp S ∈ B' :=
    eventually_forall_vectorBundleFiberSMul_comp_mem isCompact_Icc
      (fun _ _ ↦ ContMDiffMap.ext fun x ↦ by simp [Z]) (hB'o.mem_nhds hZB')
  -- Near the identity, the graph of `g` is read as the graph of a one-form `θ` so close to zero
  -- that the path of graphs of `t θ` exists and its rescalings lie in `B'`.
  filter_upwards [(continuous_subtypeVal.tendsto 1).eventually
    (φ.eventually_exists_diffeotopy_final_eq_of_mem_diffeomorphStabilizer_of_isCompact hφ₀ hφσ hK
      (hO.and hN₁))] with g hg
  obtain ⟨θ, -, -, -, hθK, ⟨hθO, hθN₁⟩, hθc, hV', F, G, hgr, hGK, hfin, hslice⟩ :=
    hg (Subgroup.mem_subgroupOf.1 g.property)
  have hGK' :=
    Diffeotopy.mem_sliceSubgroup.1 (Diffeotopy.mem_sliceSubgroup_fixingSubgroup_iff.2 hGK)
  -- The time-`t` slice is the inverse chart of the graph of `t θ`, which vanishes outside `K`.
  have hGN (t : unitInterval) : (G.timeSlice t).toContMDiffMap ∈ N' := by
    obtain ⟨⟨hVt, f', hf', -⟩, hN't⟩ := hB'B ⟨hθO t t.property, fun x hx ↦ by
      simp [zeroSection, SmoothForm.degreeOneEquiv_apply_eq_zero_iff.2 (hθK x hx)]⟩
    rw [φ.timeSlice_eq_diagonalChartSymm hV' hgr t hVt hf']
    exact hN't
  exact ⟨G, { toFun := fun t ↦ ⟨⟨G.timeSlice t, hGK' t⟩, hslice t⟩
              continuous_toFun := (continuous_fixingSubgroup_iff.2
                G.continuous_toContMDiffMap_timeSlice).subtype_mk _
              source' := Subtype.ext (Subtype.ext
                (G.timeSlice_zero.trans Diffeomorph.one_def.symm))
              target' := Subtype.ext (Subtype.ext (G.final_def.symm.trans hfin)) },
    fun t ↦ rfl, fun t ↦ hN'N (hGN t), ⟨θ, hθc.mem_closedForms⟩, hθK, hθN₁, fun hσ hG ↦
      φ.flux_eq_neg_of_symm_section_smul_eq_graph hφσ hσ (θ := ⟨θ, hθc.mem_closedForms⟩) hV' hgr
        hG⟩

/-- **Short symplectic isotopies near the identity.** Let `φ : U ≃ V` be a Weinstein chart of the
diagonal for a two-form `σ` on a manifold `M`, which need not be compact, sending `(x, x)` to the
zero covector at `x` and pulling `ω` back to `pr₂^* σ - pr₁^* σ`, and let `K ⊆ M` be compact. For
every neighbourhood `N` of the identity in the group of diffeomorphisms preserving `σ` and equal to
the identity outside `K`, with the weak Whitney topology, every `g` in that group close enough to
the identity is the endpoint of a smooth isotopy `Ψ` through this group, whose path `p` from the
identity to `g` stays in `N`. -/
theorem eventually_exists_diffeotopy_path_forall_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {K : Set M} (hK : IsCompact K)
    {N : Set ((SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (fixingSubgroup (I := I) (n := ∞) Kᶜ))} (hN : N ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (fixingSubgroup (I := I) (n := ∞) Kᶜ)),
      ∃ (Ψ : TauCeti.Diffeotopy I ∞ M) (p : Path 1 g),
        (∀ t, (p t).val.val = Ψ.timeSlice t) ∧ ∀ t, p t ∈ N := by
  filter_upwards [φ.eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg hφ₀ hφσ hK hN
    univ_mem] with g ⟨Ψ, p, hp, hpN, _⟩
  exact ⟨Ψ, p, hp, hpN⟩

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- **Continuous paths of symplectomorphisms supported in a compact set are homotopic to smooth
symplectic isotopies.** Let `σ` be a symplectic form on a manifold `M`, which need not be compact,
and let `K ⊆ M` be compact. Every continuous path `γ` from the identity to `g` in the group of
symplectomorphisms equal to the identity outside `K`, with the weak Whitney (`C^∞`) topology, is
homotopic in this group, with fixed ends, to the path `p` traced by a smooth collared isotopy `Φ`:
the time slices of `Φ` are the points of `p`, so they all preserve `σ` and are the identity outside
`K`, and `Φ` ends at `g`. -/
theorem exists_diffeotopy_path_homotopic_of_isCompact [SecondCountableTopology M]
    (hσ : σ.IsSymplectic) {K : Set M} (hK : IsCompact K)
    {g : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)} (γ : Path 1 g) :
    ∃ (Φ : Diffeotopy I ∞ M) (p : Path 1 g),
      Φ.IsCollared ∧ (∀ t, (p t).val.val = Φ.timeSlice t) ∧ γ.Homotopic p := by
  have := Diffeomorph.isTopologicalGroup_fixingSubgroup_compl (I := I) (n := ∞) hK
  set S := (SmoothForm.diffeomorphStabilizer σ).subgroupOf
    (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)
  let ι : S →* M ≃ₘ⟮I, I⟯ M := (Subgroup.subtype _).comp S.subtype
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  -- A contractible neighbourhood `W₀` of the identity, and a neighbourhood `W ⊆ W₀` of endpoints
  -- of smooth symplectic isotopies whose paths stay in `W₀`.
  obtain ⟨W₀, ⟨hW₀, hW₀c⟩, -⟩ :=
    ((hσ.stronglyLocallyContractibleSpace_diffeomorphStabilizer_subgroupOf
      hK).contractible_basis 1).mem_iff.1 univ_mem
  have hW₀s : IsSimplyConnected W₀ := @SimplyConnectedSpace.ofContractible _ _ hW₀c
  have hW := inter_mem hW₀ (φ.eventually_exists_diffeotopy_path_forall_mem
    (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ hK hW₀)
  refine path_induction_of_trans
    (P := fun {g} γ ↦ ∃ (Φ : Diffeotopy I ∞ M) (p : Path (1 : S) g),
      Φ.IsCollared ∧ (∀ t, ι (p t) = Φ.timeSlice t) ∧ γ.Homotopic p)
    (fun hpq ⟨Φ, p, hΦ, hp, h⟩ ↦ ⟨Φ, p, hΦ, hp, hpq.symm.trans h⟩)
    (fun p hp ↦ ⟨Diffeotopy.refl I ∞ M, p, Diffeotopy.isCollared_refl, fun t ↦ by
      rw [hp, Diffeotopy.timeSlice_refl, map_one, Diffeomorph.one_def], .refl p⟩)
    hW (fun {g g'} p q ⟨Φ, p', _, hp', hpp'⟩ hq ↦ ?_) γ
  -- The right translate `q g⁻¹` of the extension ends at `k = q₁ g⁻¹`, the endpoint of a smooth
  -- isotopy `Ψ` whose path stays in `W₀`.
  obtain ⟨-, Ψ, pΨ, hpΨ, hpΨW⟩ := hq 1
  have hk : q 1 * g⁻¹ * g = g' := by rw [inv_mul_cancel_right, q.target]
  obtain ⟨r, hr, hrh⟩ := Diffeotopy.exists_path_concat_homotopic le_rfl ι hp' hpΨ hk
  refine ⟨Φ.concat Ψ le_rfl, r, Φ.isCollared_concat Ψ le_rfl, hr,
    (Path.Homotopic.hcomp hpp' ?_).trans hrh.symm⟩
  -- Both `q g⁻¹` and the path of `Ψ` run in the simply connected `W₀` from `1` to `k`.
  set q' : Path (1 : S) (q 1 * g⁻¹) :=
    (q.map (continuous_mul_const g⁻¹)).cast (mul_inv_cancel g).symm (by rw [q.target])
  obtain ⟨L, -⟩ := Path.exists_homotopy_forall_mem_of_isSimplyConnected hW₀s (p := q')
    (fun t ↦ (hq t).1) hpΨW
  have hq' : q = (q'.map (continuous_mul_const g)).cast (one_mul g).symm hk.symm := by
    ext t
    simp [q']
  have hqq : q.Homotopic ((q'.map (continuous_mul_const g)).cast (one_mul g).symm hk.symm) := by
    rw [← hq']
  exact hqq.trans ((Path.Homotopic.map ⟨L⟩ ⟨(· * g), continuous_mul_const g⟩).pathCast _ _)

/-- **Continuous paths of symplectomorphisms are homotopic to smooth symplectic isotopies.** Let
`σ` be a symplectic form on a compact manifold `M`. Every continuous path `γ` from the identity to
`g` in the group `Symp(M, σ)` of symplectomorphisms, with the weak Whitney (`C^∞`) topology, is
homotopic in `Symp(M, σ)`, with fixed ends, to the path `p` traced by a smooth collared isotopy `Φ`:
the time slices of `Φ` are the points of `p`, so they all preserve `σ`, and `Φ` ends at `g`. -/
theorem exists_diffeotopy_path_homotopic [CompactSpace M] (hσ : σ.IsSymplectic)
    {g : SmoothForm.diffeomorphStabilizer σ} (γ : Path (1 : SmoothForm.diffeomorphStabilizer σ) g) :
    ∃ (Φ : Diffeotopy I ∞ M) (p : Path (1 : SmoothForm.diffeomorphStabilizer σ) g),
      Φ.IsCollared ∧ (∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = Φ.timeSlice t) ∧ γ.Homotopic p := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- The whole group is its stage at the compact set `M`.
  let e := (Diffeomorph.isHomeomorph_compactSupportStage_univ
    (SmoothForm.diffeomorphStabilizer σ)).homeomorph
  have he (x) : e x = Diffeomorph.compactSupportStage (SmoothForm.diffeomorphStabilizer σ) univ x :=
    IsHomeomorph.homeomorph_apply _ _ x
  have h1 : 1 = e.symm 1 := e.injective (by rw [e.apply_symm_apply, he, map_one])
  obtain ⟨Φ, p, hΦ, hp, h⟩ := hσ.exists_diffeotopy_path_homotopic_of_isCompact isCompact_univ
    ((γ.map e.symm.continuous).cast h1 rfl)
  refine ⟨Φ, (p.map e.continuous).cast (h1 ▸ (e.apply_symm_apply 1).symm)
    (e.apply_symm_apply g).symm, hΦ, fun t ↦ ?_, ?_⟩
  · rw [Path.cast_coe, Path.map_coe, Function.comp_apply, he, Diffeomorph.coe_compactSupportStage,
      hp]
  · convert (h.map ⟨e, e.continuous⟩).pathCast _ _ using 1
    ext t
    simp

/-- **Short symplectic isotopies near the identity, with their flux.** Let `σ` be a symplectic form
on a compact manifold `M`, let `N` be a neighbourhood of the identity in the group `Symp(M, σ)` of
symplectomorphisms, and let `N₁` be a neighbourhood of the zero section among the smooth maps
`M → T*M`, for the weak Whitney (`C^∞`) topologies. Every symplectomorphism close enough to the
identity is the endpoint of a smooth symplectic isotopy whose path stays in `N`, and whose flux is
`-[θ]` for a closed one-form `θ` with graph in `N₁`. -/
theorem eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg [CompactSpace M]
    (hσ : σ.IsSymplectic) {N : Set (SmoothForm.diffeomorphStabilizer σ)} (hN : N ∈ 𝓝 1)
    {N₁ : Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯}
    (hN₁ : N₁ ∈ 𝓝 (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap) :
    ∀ᶠ g : SmoothForm.diffeomorphStabilizer σ in 𝓝 1,
      ∃ (Ψ : Diffeotopy I ∞ M) (p : Path 1 g),
        (∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = Ψ.timeSlice t) ∧ (∀ t, p t ∈ N) ∧
        ∃ θ : closedForms I M 1, (SmoothForm.degreeOneEquiv θ.val).toContMDiffMap ∈ N₁ ∧
          ∀ hΨ : Ψ.final ∈ SmoothForm.diffeomorphStabilizer σ,
            Ψ.flux ⟨σ, hσ.isClosed.mem_closedForms⟩ hΨ = -deRhamCohomology.mk I 1 θ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  -- The whole group is its stage at the compact set `M`.
  let c := Diffeomorph.compactSupportStage (SmoothForm.diffeomorphStabilizer σ) univ
  have hc : IsHomeomorph c :=
    Diffeomorph.isHomeomorph_compactSupportStage_univ (SmoothForm.diffeomorphStabilizer σ)
  have hnhds : 𝓝 1 = map c (𝓝 1) := by rw [hc.isOpenEmbedding.map_nhds_eq, map_one]
  rw [hnhds, eventually_map]
  filter_upwards [φ.eventually_exists_diffeotopy_path_forall_mem_and_flux_eq_neg
    (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ isCompact_univ
    (hc.continuous.continuousAt.preimage_mem_nhds (by rwa [map_one])) hN₁]
    with g ⟨Ψ, p, hp, hpN, θ, _, hθN₁, hflux⟩
  refine ⟨Ψ, (p.map hc.continuous).cast (map_one c).symm rfl, fun t ↦ ?_, hpN, θ, hθN₁,
    hflux _⟩
  rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Diffeomorph.coe_compactSupportStage, hp]

end TauCeti.SmoothTwoForm.IsSymplectic
