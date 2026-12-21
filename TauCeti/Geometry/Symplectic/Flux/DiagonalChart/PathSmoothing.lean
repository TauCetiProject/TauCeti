/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
public import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.WeakWhitney
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Geometry.Manifold.VectorBundle.FiberScaling
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart.LocallyContractible
import TauCeti.Topology.Algebra.Group.PathInduction
import TauCeti.Topology.Homotopy.Path

/-!
# Continuous paths of symplectomorphisms are homotopic to smooth symplectic isotopies

Let `σ` be a symplectic form on a compact manifold `M`, and let `Symp(M, σ)` be the group of
diffeomorphisms preserving `σ` (`TauCeti.SmoothForm.diffeomorphStabilizer σ`), with the weak
Whitney (`C^∞`) topology. A path in `Symp(M, σ)` is only continuous, whereas the flux and the path
classes of symplectic isotopies (`TauCeti.Diffeotopy.PathClass`) are built from *smooth*
isotopies. This file proves that every continuous path `γ` in `Symp(M, σ)` from the identity is
homotopic in `Symp(M, σ)`, with both ends fixed, to the path traced by a smooth symplectic isotopy
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic`).

**Near the identity.** Read a symplectomorphism `g` near the identity in the Weinstein chart of the
diagonal as a closed one-form `θ`. The images of the graphs of `t θ`, `t ∈ [0, 1]`, are the graphs
of a smooth symplectic isotopy from the identity to `g`, and its maps are the inverse charts of the
rescaled graphs (`Diffeomorph.diagonalChartSymm`). These depend continuously on the rescaled graph,
so for `g` close enough to the identity the whole isotopy stays in any prescribed neighbourhood of
the identity (`Diffeomorph.eventually_exists_diffeotopy_path_forall_mem`).

**Globally.** `Symp(M, σ)` is strongly locally contractible
(`TauCeti.SmoothTwoForm.IsSymplectic.stronglyLocallyContractibleSpace_diffeomorphStabilizer`), so
the identity has a contractible, hence simply connected, neighbourhood `W₀`, and some smaller
neighbourhood `W` consists of the endpoints of smooth symplectic isotopies staying in `W₀`. If
`γ` from `1` to `g` is homotopic to the path of a smooth isotopy `φ`, and `q` is a path from `g`
whose right translate `q g⁻¹` stays in `W`, then `q g⁻¹` and the path of a smooth isotopy `ψ` to
its endpoint are homotopic in `W₀`, so `γ` followed by `q` is homotopic to the path of the
concatenation of `φ` and `ψ` (`TauCeti.Diffeotopy.exists_path_concat_homotopic`). Induction along
the path (`TauCeti.path_induction_of_trans`) then gives the statement for every path.

This treats paths only. Comparing the path classes of smooth symplectic isotopies with the
homotopy classes of continuous paths in `Symp₀(M, σ)` also needs the same replacement for
homotopies between paths, which is not done here.

## Main results

* `Diffeomorph.eventually_exists_diffeotopy_path_forall_mem`: for a Weinstein chart of the
  diagonal, every symplectomorphism close enough to the identity is the endpoint of a smooth
  symplectic isotopy staying in a prescribed neighbourhood of the identity.
* `TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic`: on a compact symplectic
  manifold, every continuous path of symplectomorphisms from the identity is homotopic, with fixed
  ends, to the path of a smooth symplectic isotopy.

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

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M} {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- If the images under `φ⁻¹` of the graphs of the multiples `t θ` are the graphs of the time
slices of a diffeotopy `G`, and the image of the graph `S_t` of `t θ` is also the graph of the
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
  refine Diffeomorph.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x, f x = z := f.surjective z
  -- The rescaled graph is the graph of `t θ`, so both descriptions are of the same point of `V`.
  have hS : (vectorBundleFiberSMul (t : ℝ)).comp (SmoothForm.degreeOneEquiv θ).toContMDiffMap x =
      TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv ((t : ℝ) • θ) x) := by
    rw [vectorBundleFiberSMul_comp_toContMDiffMap, ← map_smul,
      ContMDiffSection.toContMDiffMap_apply]
  have hpt : (⟨_, hVt x⟩ : V) = ⟨_, hV t x⟩ := Subtype.ext hS
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj
    ((hf x).symm.trans ((congrArg (fun v ↦ (φ.symm v : M × M)) hpt).trans (hgr t x)))
  rw [TauCeti.Diffeotopy.timeSlice_apply, h₁]
  exact (h₁ ▸ h₂).symm

/-- **Short symplectic isotopies near the identity.** Let `M` be compact and let `φ : U ≃ V` be a
Weinstein chart of the diagonal for a two-form `σ`, sending `(x, x)` to the zero covector at `x` and
pulling `ω` back to `pr₂^* σ - pr₁^* σ`. For every neighbourhood `N` of the identity in the group
of diffeomorphisms preserving `σ`, with the weak Whitney topology, every `g` in that group close
enough to the identity is the endpoint of a smooth isotopy `Ψ` through diffeomorphisms preserving
`σ`, whose path `p` from the identity to `g` stays in `N`. -/
theorem eventually_exists_diffeotopy_path_forall_mem
    (hφ₀ : ∀ x, ∃ h : (x, x) ∈ U, (φ ⟨(x, x), h⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφσ : SmoothForm.mpullback φ φ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → CotangentBundle I M) contMDiff_subtypeVal
          (CotangentBundle.symplecticForm I M)) =
      SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtypeVal (-σ.twistedProd σ))
    {N : Set (SmoothForm.diffeomorphStabilizer σ)} (hN : N ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : SmoothForm.diffeomorphStabilizer σ), ∃ (Ψ : TauCeti.Diffeotopy I ∞ M)
      (p : Path (1 : SmoothForm.diffeomorphStabilizer σ) g),
      (∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = Ψ.timeSlice t) ∧ ∀ t, p t ∈ N := by
  set Z := (0 : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯).toContMDiffMap
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Subgroup.coe_one, Diffeomorph.one_def] at hN
  obtain ⟨N', hN', hN'N⟩ := mem_comap.1 hN
  -- The maps near the zero section read as graphs by the inverse chart, with inverse chart in
  -- `N'`, and an open part `B'` of them.
  obtain ⟨B', hB'B, hB'o, hZB'⟩ : ∃ B' ⊆ {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ),
      CotangentBundle I M⟯ | (∃ (hV : ∀ x, S x ∈ V) (f : M ≃ₘ⟮I, I⟯ M),
      ∀ x, (φ.symm ⟨S x, hV x⟩ : M × M) = (f x, φ.diagonalChartSymm S (f x))) ∧
      φ.diagonalChartSymm S ∈ N'}, IsOpen B' ∧ Z ∈ B' := by
    refine mem_nhds_iff.1 ?_
    have hΨ := (φ.eventually_continuousAt_diagonalChartSymm hφ₀).self_of_nhds.tendsto
    rw [φ.diagonalChartSymm_zero hφ₀] at hΨ
    filter_upwards [φ.eventually_exists_symm_eq_graph_diagonalChartSymm hφ₀, hΨ hN'] with S h₁ h₂
    exact ⟨h₁, h₂⟩
  -- The rescalings of `Z` by `s ∈ [0, 1]` are `Z`, so the maps all of whose rescalings lie in `B'`
  -- form a neighbourhood of `Z`.
  have hO : ∀ᶠ S in 𝓝 Z, ∀ s ∈ Icc (0 : ℝ) 1, (vectorBundleFiberSMul s).comp S ∈ B' :=
    eventually_forall_vectorBundleFiberSMul_comp_mem isCompact_Icc
      (fun _ _ ↦ ContMDiffMap.ext fun x ↦ by simp [Z]) (hB'o.mem_nhds hZB')
  -- Near the identity, the graph of `g` is read as the graph of a one-form `θ` so close to zero
  -- that the path of graphs of `t θ` exists and its rescalings lie in `B'`.
  have hk : ∀ᶠ k : M ≃ₘ⟮I, I⟯ M in 𝓝 (Diffeomorph.refl I M ∞),
      k ∈ SmoothForm.diffeomorphStabilizer σ → ∃ Ψ : TauCeti.Diffeotopy I ∞ M, Ψ.final = k ∧
        ∀ t, Ψ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ ∧ Ψ.timeSlice t ∈ N' := by
    rw [isEmbedding_toContMDiffMap.isInducing.nhds_eq_comap, toContMDiffMap_refl,
      eventually_comap]
    filter_upwards [φ.eventually_exists_smoothForm_symm_section_eq_graph_and_mem hφ₀
      (inter_mem hO (φ.eventually_forall_exists_diffeotopy_symm_section_smul_eq_graph hφ₀))]
      with k ⟨θ, hV, f, hgraph, hθO, hθpath⟩ g hgk hgσ
    subst hgk
    simp only [coe_toContMDiffMap] at hgraph
    obtain ⟨hV', F, G, hgr⟩ := hθpath θ rfl
    have hθc : θ.IsClosed := (φ.mpullback_eq_iff_isClosed_of_symm_section_eq_graph hφσ hV hgraph).1
      (SmoothForm.mem_diffeomorphStabilizer.1 hgσ)
    refine ⟨G, Diffeomorph.ext (congrFun (φ.final_eq_of_symm_section_smul_eq_graph hV hgraph hV'
      hgr)), fun t ↦ ⟨SmoothForm.mem_diffeomorphStabilizer.2
        (φ.mpullback_timeSlice_eq_of_symm_section_smul_eq_graph hφσ hθc hV' hgr t), ?_⟩⟩
    obtain ⟨⟨hVt, f', hf'⟩, hN't⟩ := hB'B (hθO t t.property)
    rwa [φ.timeSlice_eq_diagonalChartSymm hV' hgr t hVt hf']
  filter_upwards [(continuous_subtypeVal.tendsto
    (1 : SmoothForm.diffeomorphStabilizer σ)).eventually hk] with g hg
  obtain ⟨Ψ, hfin, hΨ⟩ := hg g.property
  refine ⟨Ψ, { toFun := fun t ↦ ⟨Ψ.timeSlice t, (hΨ t).1⟩
               continuous_toFun := Ψ.continuous_timeSlice.subtype_mk _
               source' := Subtype.ext (Ψ.timeSlice_zero.trans Diffeomorph.one_def.symm)
               target' := Subtype.ext (Ψ.final_def.symm.trans hfin) },
    fun t ↦ rfl, fun t ↦ hN'N (hΨ t).2⟩

end Diffeomorph

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm I M}

/-- **Continuous paths of symplectomorphisms are homotopic to smooth symplectic isotopies.** Let
`σ` be a symplectic form on a compact manifold `M`. Every continuous path `γ` from the identity to
`g` in the group `Symp(M, σ)` of symplectomorphisms, with the weak Whitney (`C^∞`) topology, is
homotopic in `Symp(M, σ)`, with fixed ends, to the path `p` traced by a smooth isotopy `Φ`: the
time slices of `Φ` are the points of `p`, so they all preserve `σ`, and `Φ` ends at `g`. -/
theorem exists_diffeotopy_path_homotopic (hσ : σ.IsSymplectic)
    {g : SmoothForm.diffeomorphStabilizer σ} (γ : Path (1 : SmoothForm.diffeomorphStabilizer σ) g) :
    ∃ (Φ : Diffeotopy I ∞ M) (p : Path (1 : SmoothForm.diffeomorphStabilizer σ) g),
      (∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = Φ.timeSlice t) ∧ γ.Homotopic p := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  -- A contractible neighbourhood `W₀` of the identity, and a neighbourhood `W ⊆ W₀` of endpoints
  -- of smooth symplectic isotopies whose paths stay in `W₀`.
  obtain ⟨W₀, ⟨hW₀, hW₀c⟩, -⟩ :=
    (hσ.stronglyLocallyContractibleSpace_diffeomorphStabilizer.contractible_basis 1).mem_iff.1
      univ_mem
  have hW₀s : IsSimplyConnected W₀ := @SimplyConnectedSpace.ofContractible _ _ hW₀c
  have hW := inter_mem hW₀ (φ.eventually_exists_diffeotopy_path_forall_mem
    (fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1) hφσ hW₀)
  refine path_induction_of_trans
    (P := fun {g} γ ↦ ∃ (Φ : Diffeotopy I ∞ M)
      (p : Path (1 : SmoothForm.diffeomorphStabilizer σ) g),
      (∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = Φ.timeSlice t) ∧ γ.Homotopic p)
    (fun hpq ⟨Φ, p, hp, h⟩ ↦ ⟨Φ, p, hp, hpq.symm.trans h⟩)
    (fun p hp ↦ ⟨Diffeotopy.refl I ∞ M, p, fun t ↦ by
      rw [hp, Diffeotopy.timeSlice_refl, Subgroup.coe_one, Diffeomorph.one_def], .refl p⟩)
    hW (fun {g g'} p q ⟨Φ, p', hp', hpp'⟩ hq ↦ ?_) γ
  -- The right translate `q g⁻¹` of the extension ends at `k = q₁ g⁻¹`, the endpoint of a smooth
  -- isotopy `Ψ` whose path stays in `W₀`.
  obtain ⟨-, Ψ, pΨ, hpΨ, hpΨW⟩ := hq 1
  have hk : q 1 * g⁻¹ * g = g' := by rw [inv_mul_cancel_right, q.target]
  obtain ⟨r, hr, hrh⟩ := Diffeotopy.exists_path_concat_homotopic le_rfl hp' hpΨ hk
  refine ⟨Φ.concat Ψ le_rfl, r, hr, (Path.Homotopic.hcomp hpp' ?_).trans hrh.symm⟩
  -- Both `q g⁻¹` and the path of `Ψ` run in the simply connected `W₀` from `1` to `k`.
  set q' : Path (1 : SmoothForm.diffeomorphStabilizer σ) (q 1 * g⁻¹) :=
    (q.map (continuous_mul_const g⁻¹)).cast (mul_inv_cancel g).symm (by rw [q.target])
  obtain ⟨K, -⟩ := Path.exists_homotopy_forall_mem_of_isSimplyConnected hW₀s (p := q')
    (fun t ↦ (hq t).1) hpΨW
  have hq' : q = (q'.map (continuous_mul_const g)).cast (one_mul g).symm hk.symm := by
    ext t
    simp [q']
  have hqq : q.Homotopic ((q'.map (continuous_mul_const g)).cast (one_mul g).symm hk.symm) := by
    rw [← hq']
  exact hqq.trans ((Path.Homotopic.map ⟨K⟩ ⟨(· * g), continuous_mul_const g⟩).pathCast _ _)

end TauCeti.SmoothTwoForm.IsSymplectic
