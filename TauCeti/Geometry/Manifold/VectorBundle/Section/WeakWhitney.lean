/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens

/-!
# Sections in the weak Whitney topology of maps into the total space

The `C^n` sections of a vector bundle `V → M` carry the frame topology
(`ContMDiffSection.frameTopology`): compact convergence of the derivatives of their coefficients in
local frames. A section `s` is also the `C^n` map `x ↦ (x, s x)` from `M` to the total space
(`ContMDiffSection.toContMDiffMap`), and the `C^n` maps carry the weak Whitney topology. This file
shows that a family of sections whose maps into the total space are continuous for the weak Whitney
topology is continuous for the frame topology
(`ContMDiffSection.continuous_frameTopology_of_continuous_toContMDiffMap`). It turns continuity
statements about graphs, for instance in charts of the total space which are not linear on the
fibres, into statements in the linear theory of sections.
-/

public section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  [IsManifold (I.prod 𝓘(𝕜, F)) n (TotalSpace F V)]

/-- **Weak Whitney continuity of graphs gives continuity of sections.** If the maps
`x ↦ (x, s_p x)` into the total space, for sections `s_p` of a `C^n` vector bundle, depend
continuously on `p` in the weak Whitney topology, then so do the sections `s_p` in the frame
topology of every family of local frames. -/
theorem continuous_frameTopology_of_continuous_toContMDiffMap {ι : Type*}
    (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    {P : Type*} [TopologicalSpace P] {s : P → Cₛ^n⟮I; F, V⟯}
    (hs : Continuous fun p ↦ (s p).toContMDiffMap) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s := by
  refine (continuous_frameTopology_iff_frameCoordinates e U hU).2 fun i ↦ ?_
  -- The frame coordinates of `s` are the fibre part of the trivialization, a `C^n` map on the
  -- open source `O`, after the restriction of the graph of `s` to `U i`.
  let O : Opens (TotalSpace F V) := ⟨(e i).source, (e i).open_source⟩
  let g : C^n⟮I.prod 𝓘(𝕜, F), O; 𝓘(𝕜, F), F⟯ :=
    ⟨fun v ↦ (e i v).2, contMDiff_snd.comp ((e i).contMDiffOn.comp_contMDiff contMDiff_subtypeVal
      fun v ↦ v.property)⟩
  let incl : C^n⟮I, U i; I, M⟯ := ⟨Subtype.val, contMDiff_subtypeVal⟩
  have hres : Continuous fun p ↦ (s p).toContMDiffMap.comp incl :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (hs.prodMk continuous_const)
  have hO (p : P) (x : U i) : (s p).toContMDiffMap.comp incl x ∈ O :=
    (e i).mem_source.2 (by
      rw [ContMDiffMap.comp_apply, toContMDiffMap_apply]
      exact hU i x.property)
  refine ((ContMDiffMap.continuous_comp_codRestrictOpens_manifoldWeakWhitney I (U i) O g).comp
    (hres.subtype_mk hO)).congr fun p ↦ ContMDiffMap.ext fun x ↦ ?_
  refine (ContMDiffMap.comp_apply g _ x).trans ?_
  rw [Trivialization.frameCoordinates_apply]
  refine congrArg (fun v ↦ (e i v).2) ((ContMDiffMap.coe_codRestrictOpens_apply _ O _ x).trans ?_)
  rw [ContMDiffMap.comp_apply, toContMDiffMap_apply]
  rfl

end ContMDiffSection
