/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.CompactSupport
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass.Continuous
import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.InductiveLimit
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.PathSmoothing
import TauCeti.Geometry.Symplectic.Flux.DiagonalChart.ShortIsotopy

/-!
# Continuously homotopic symplectic isotopies are smoothly homotopic

Let `σ` be a symplectic form on a manifold `M`, which need not be compact, and let `K ⊆ M` be
compact. Let `Symp_K(M, σ)` be the group of the diffeomorphisms preserving `σ` and equal to the
identity outside `K`, with the weak Whitney (`C^∞`) topology. A smooth symplectic isotopy supported
in `K` traces a continuous path in `Symp_K(M, σ)`. This file proves that two such isotopies with the
same end are homotopic, with fixed ends, through smooth symplectic isotopies supported in `K`
(`TauCeti.Diffeotopy.HomotopicWith`) exactly when their paths are homotopic, with fixed ends, in
the topological group `Symp_K(M, σ)`
(`TauCeti.SmoothTwoForm.IsSymplectic.path_homotopic_iff_homotopicWith_of_isCompact`). For compact
`M` and `K = M` this is the statement for the whole symplectomorphism group `Symp(M, σ)`
(`TauCeti.SmoothTwoForm.IsSymplectic.path_homotopic_iff_homotopicWith`).

Every continuous path in `Symp_K(M, σ)` from the identity is homotopic to the path of a smooth
isotopy (`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeotopy_path_homotopic_of_isCompact`). So
the path classes of smooth symplectic isotopies supported in `K` are the same as the homotopy
classes of continuous paths from the identity in `Symp_K(M, σ)`.

A smooth homotopy is continuous for the weak Whitney topology. For the converse, near the identity
every symplectomorphism is the end of a short smooth symplectic isotopy
(`Diffeomorph.eventually_exists_diffeotopy_path_forall_mem`), and two short symplectic isotopies
with the same end are homotopic through symplectic isotopies
(`Diffeomorph.exists_mem_nhdsWithin_homotopicWith`), both by the Weinstein chart of the diagonal.
The principle of monodromy passes from these local statements to arbitrary homotopies
(`TauCeti.Diffeotopy.homotopicWith_of_path_homotopic`). The smooth homotopy obtained in this way
joins the same two isotopies as the given continuous one; that the two homotopies are themselves
homotopic is not claimed.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.path_homotopic_iff_homotopicWith_of_isCompact`: smooth
  symplectic isotopies supported in a compact set `K` are homotopic through such isotopies exactly
  when their paths are homotopic in the group of symplectomorphisms supported in `K`.
* `TauCeti.SmoothTwoForm.IsSymplectic.path_homotopic_iff_homotopicWith`: on a compact symplectic
  manifold, smooth symplectic isotopies are homotopic through symplectic isotopies exactly when
  their paths are homotopic in the symplectomorphism group.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the universal cover of the identity component of the symplectomorphism group).
* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in Mathematics
  6 (1971), 329–346 (the chart of the symplectomorphism group near the identity).
-/

public section

open Filter Set
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney
  TauCeti.FixingSubgroupWeakWhitney

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {σ : SmoothTwoForm I M} {Φ Ψ : Diffeotopy I ∞ M}

/-- **Symplectic isotopies supported in a compact set are smoothly homotopic exactly when they are
continuously homotopic.** Let `σ` be a symplectic form on a manifold `M`, which need not be compact,
and let `K ⊆ M` be compact. Let `Φ` and `Ψ` be smooth isotopies tracing paths `p` and `q` from the
identity to `g` in the group of symplectomorphisms equal to the identity outside `K`, with the weak
Whitney (`C^∞`) topology. Then `p` and `q` are homotopic in this group, with fixed ends, exactly
when `Φ` and `Ψ` are homotopic, with fixed ends, through smooth isotopies preserving `σ` and equal
to the identity outside `K`. -/
theorem path_homotopic_iff_homotopicWith_of_isCompact [SecondCountableTopology M]
    (hσ : σ.IsSymplectic) {K : Set M} (hK : IsCompact K)
    {g : (SmoothForm.diffeomorphStabilizer σ).subgroupOf
      (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)} {p q : Path 1 g}
    (hp : ∀ t, (p t).val.val = Φ.timeSlice t) (hq : ∀ t, (q t).val.val = Ψ.timeSlice t) :
    p.Homotopic q ↔ Diffeotopy.HomotopicWith
      (SmoothForm.diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup Kᶜ) Φ Ψ := by
  have := Diffeomorph.isTopologicalGroup_fixingSubgroup_compl (I := I) (n := ∞) hK
  set S := (SmoothForm.diffeomorphStabilizer σ).subgroupOf
    (Diffeomorph.fixingSubgroup (I := I) (n := ∞) Kᶜ)
  let ι : S →* M ≃ₘ⟮I, I⟯ M := (Subgroup.subtype _).comp S.subtype
  have hι : SmoothForm.diffeomorphStabilizer σ ⊓ Diffeomorph.fixingSubgroup Kᶜ ≤ ι.range :=
    fun f hf ↦ ⟨⟨⟨f, hf.2⟩, hf.1⟩, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.path_homotopic ι
    (Diffeomorph.isEmbedding_subgroupOf_fixingSubgroup_toContMDiffMap _ _) hι hp hq⟩
  obtain ⟨U, V, φ, hφ₀, hφσ⟩ := hσ.exists_diffeomorph_opens_cotangent_diagonal
  replace hφ₀ := fun x ↦ (hφ₀ x).imp fun _ h ↦ h.1
  obtain ⟨N, hN, hNS⟩ := φ.exists_mem_nhdsWithin_homotopicWith hφ₀ hφσ hK
  -- Isotopies tracing paths in the preimage of `N` are short in the Weinstein chart.
  have hslice {g : S} {p : Path 1 g} {Φ : Diffeotopy I ∞ M} (hp : ∀ t, ι (p t) = Φ.timeSlice t) :
      Φ ∈ Diffeotopy.sliceSubgroup (SmoothForm.diffeomorphStabilizer σ) :=
    Diffeotopy.mem_sliceSubgroup.2 fun t ↦ hp t ▸ (p t).property
  have hfinal {g : S} {p : Path 1 g} {Φ : Diffeotopy I ∞ M} (hp : ∀ t, ι (p t) = Φ.timeSlice t) :
      Φ.final = ι g := by rw [Diffeotopy.final_def, ← hp, p.target]
  exact Diffeotopy.homotopicWith_of_path_homotopic ι le_rfl
    (fun g ↦ ⟨g.property, g.val.property⟩)
    ((Diffeomorph.tendsto_fixingSubgroup_compl_toContMDiffMap_one.comp
      (continuous_subtypeVal.tendsto (1 : S))) hN)
    (fun p q Φ Ψ hp hq hpN hqN ↦ hNS Φ Ψ (hslice hp) (hslice hq)
      ((hfinal hp).trans (hfinal hq).symm) (fun t ↦ hp t ▸ hpN t) fun t ↦ hq t ▸ hqN t)
    (fun _ hN' ↦ φ.eventually_exists_diffeotopy_path_forall_mem hφ₀ hφσ hK hN') hp hq h

/-- **Symplectic isotopies are smoothly homotopic exactly when they are continuously homotopic.**
Let `σ` be a symplectic form on a compact manifold `M`, and let `Φ` and `Ψ` be smooth isotopies
tracing paths `p` and `q` from the identity to `g` in the group `Symp(M, σ)` of symplectomorphisms,
with the weak Whitney (`C^∞`) topology. Then `p` and `q` are homotopic in `Symp(M, σ)`, with fixed
ends, exactly when `Φ` and `Ψ` are homotopic, with fixed ends, through smooth symplectic
isotopies. -/
theorem path_homotopic_iff_homotopicWith [CompactSpace M] (hσ : σ.IsSymplectic)
    {g : SmoothForm.diffeomorphStabilizer σ} {p q : Path 1 g}
    (hp : ∀ t, (p t : M ≃ₘ⟮I, I⟯ M) = Φ.timeSlice t)
    (hq : ∀ t, (q t : M ≃ₘ⟮I, I⟯ M) = Ψ.timeSlice t) :
    p.Homotopic q ↔ Diffeotopy.HomotopicWith (SmoothForm.diffeomorphStabilizer σ) Φ Ψ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine ⟨fun h ↦ ?_, fun h ↦ h.path_homotopic (SmoothForm.diffeomorphStabilizer σ).subtype
    (Diffeomorph.isEmbedding_toContMDiffMap.comp .subtypeVal) (by simp) hp hq⟩
  -- The whole group is its stage at the compact set `M`.
  let e := (Diffeomorph.isHomeomorph_compactSupportStage_univ
    (SmoothForm.diffeomorphStabilizer σ)).homeomorph
  have he (x) : e x = Diffeomorph.compactSupportStage (SmoothForm.diffeomorphStabilizer σ) univ x :=
    IsHomeomorph.homeomorph_apply _ _ x
  have hev (x) : (e.symm x).val.val = (x : M ≃ₘ⟮I, I⟯ M) := by
    rw [← Diffeomorph.coe_compactSupportStage, ← he, e.apply_symm_apply]
  have h1 : 1 = e.symm 1 := e.injective (by rw [e.apply_symm_apply, he, map_one])
  exact ((hσ.path_homotopic_iff_homotopicWith_of_isCompact isCompact_univ
    (p := (p.map e.symm.continuous).cast h1 rfl) (q := (q.map e.symm.continuous).cast h1 rfl)
    (fun t ↦ (hev _).trans (hp t)) fun t ↦ (hev _).trans (hq t)).1
      ((h.map ⟨e.symm, e.symm.continuous⟩).pathCast _ _)).mono inf_le_left

end TauCeti.SmoothTwoForm.IsSymplectic
