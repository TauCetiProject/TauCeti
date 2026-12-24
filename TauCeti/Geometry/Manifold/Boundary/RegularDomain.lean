/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.HalfSpaceChart
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Boundary.Seeley
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Extending functions and sections from a regular domain

Suppose every chart of a domain `D` is the restriction to a half-space of an ambient
chart of class `C^m`. For `k ≤ m`, a Banach-valued `C^k` function on `D` extends locally
across the boundary. When `D` is closed, functions and sections of ambient vector bundles
extend globally with the same regularity.

The ambient chart agrees locally with the preferred extended chart on `D` by
`TauCeti.exists_eventuallyEq_extChartAt_of_forall_mem_atlas_halfSpaceChart`.
Seeley's theorem extends the coordinate expressions of functions, and hence the fibre
coordinates of sections in local trivializations.
Mathlib's convex gluing theorem gives a global section with the prescribed values.
This applies in particular to the bundle of bilinear forms on the ambient tangent spaces.

## References

* R. T. Seeley, *Extension of C∞ functions defined in a half space* (1964).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 5.47.
-/

public section

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {m : ℕ∞ω}
  {D : Set M} [ChartedSpace (EuclideanHalfSpace (n + 1)) D]
  (h : ∀ e ∈ atlas (EuclideanHalfSpace (n + 1)) D,
    ∃ (e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
      (he' : ∀ w ∈ e'.source, w ∈ D ↔ 0 ≤ e' w 0) (x : D),
      e'.IsExtendTransChart I m ∧ e = e'.halfSpaceChart he' x)

include h

variable {k : ℕ∞} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A function of class `C^k` near a point of a regular domain extends to a `C^k` function
on an ambient neighbourhood, agreeing on the whole intersection with the domain. -/
theorem exists_contMDiffOn_extension_of_forall_mem_atlas_halfSpaceChart (hk : (k : ℕ∞ω) ≤ m)
    {x : D} {U : Set D} {g : D → F}
    (hg : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g U) (hU : U ∈ 𝓝 x) :
    ∃ W : Set M, IsOpen W ∧ (x : M) ∈ W ∧ ∃ G : M → F,
      ContMDiffOn I 𝓘(ℝ, F) k G W ∧ ∀ y : D, (y : M) ∈ W → G y = g y := by
  have := isManifold_of_forall_mem_atlas_halfSpaceChart h
  have := IsManifold.of_le (I := 𝓡∂ (n + 1)) (M := D) hk
  obtain ⟨G, hG, heq⟩ := ContMDiffOn.exists_contDiff_comp_extChartAt_eventuallyEq_halfSpace hg hU
  obtain ⟨φ, hφ, -, hxV, hcoord⟩ :=
    exists_eventuallyEq_extChartAt_of_forall_mem_atlas_halfSpaceChart h x
  have he : (G ∘ φ) ∘ Subtype.val =ᶠ[𝓝 x] g := (hcoord.fun_comp G).trans heq
  rw [nhds_subtype] at he
  obtain ⟨W, hW, hsub⟩ := mem_comap.mp he
  obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.mp hW
  exact ⟨φ.source ∩ O, φ.open_source.inter hO, ⟨hxV, hxO⟩, G ∘ φ,
    hG.contMDiff.comp_contMDiffOn ((hφ.of_le hk).mono inter_subset_left),
    fun y hy ↦ hsub (a := y) (hOW hy.2)⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  (hD : IsClosed D)

include hD

/-- Every Banach-valued `C^k` function on a closed regular domain extends to the ambient manifold
with the same regularity. -/
theorem exists_contMDiff_extension_of_forall_mem_atlas_halfSpaceChart (hk : (k : ℕ∞ω) ≤ m)
    {g : D → F}
    (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g) :
    ∃ G : M → F, ContMDiff I 𝓘(ℝ, F) k G ∧ G ∘ Subtype.val = g := by
  let g₀ : M → F := extend Subtype.val g 0
  have he : g₀ ∘ Subtype.val = g := extend_comp Subtype.val_injective _ _
  obtain ⟨G, hG, -⟩ := hD.exists_contMDiffMap_eqOn (I := I) (n := k) (g := g₀)
    isOpen_univ (subset_univ _) fun x hx ↦ by
      obtain ⟨W, hW, hxW, G, hG, heq⟩ :=
        exists_contMDiffOn_extension_of_forall_mem_atlas_halfSpaceChart h hk
          (x := ⟨x, hx⟩) (ContMDiff.contMDiffOn hg) univ_mem
      exact ⟨W, hW.mem_nhds hxW, G, hG, fun y hy ↦
        (heq ⟨y, hy.1⟩ hy.2).trans (congrFun he ⟨y, hy.1⟩).symm⟩
  exact ⟨G, G.contMDiff, funext fun y ↦ (hG y.property).trans (congrFun he y)⟩

/-- A `C^k` section of an ambient vector bundle along the inclusion of a closed regular domain
extends to an ambient `C^k` section. The model fibre can be any real Banach space. -/
theorem exists_contMDiffSection_extension_of_forall_mem_atlas_halfSpaceChart
    (hk : (k : ℕ∞ω) ≤ m)
    {V : M → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle k F V I]
    (s : (x : D) → V x)
    (hs : ContMDiff (𝓡∂ (n + 1)) (I.prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x.val (s x)) :
    ∃ σ : Cₛ^k⟮I; F, V⟯, ∀ x : D, σ x = s x := by
  let t (y : M) : Set (V y) := {v | ∀ h : y ∈ D, v = s ⟨y, h⟩}
  have ht (y : M) : Convex ℝ (t y) := by
    intro v hv w hw b c _ _ hbc h
    rw [hv h, hw h, ← add_smul, hbc, one_smul]
  suffices ∃ σ : Cₛ^k⟮I; F, V⟯, ∀ y, σ y ∈ t y by
    obtain ⟨σ, hσ⟩ := this
    exact ⟨σ, fun x ↦ hσ x x.property⟩
  apply exists_contMDiffSection_forall_mem_convex_of_local I V t ht
  intro x
  by_cases hx : x ∈ D
  · let e := trivializationAt F V x
    let u (y : D) := TotalSpace.mk' F (E := V) y.val (s y)
    have hu : MapsTo u (Subtype.val ⁻¹' e.baseSet) e.source :=
      fun _ hy ↦ e.mem_source.mpr hy
    have hc := ((e.contMDiffOn_iff hu).mp (ContMDiff.contMDiffOn hs)).2
    have hx' : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    obtain ⟨W, hW, hxW, G, hG, heq⟩ :=
      exists_contMDiffOn_extension_of_forall_mem_atlas_halfSpaceChart h hk (x := ⟨x, hx⟩) hc
        ((e.open_baseSet.preimage continuous_subtypeVal).mem_nhds hx')
    refine ⟨W ∩ e.baseSet, (hW.inter e.open_baseSet).mem_nhds ⟨hxW, hx'⟩,
      fun y ↦ e.symm y (G y), ?_, fun y hy h ↦ ?_⟩
    · rw [e.contMDiffOn_section_iff (hW.inter e.open_baseSet) inter_subset_right]
      exact (hG.mono inter_subset_left).congr fun y hy ↦ by simp only [e.apply_mk_symm hy.2]
    · exact (congrArg (e.symm y) (heq ⟨y, h⟩ hy.1)).trans
        (e.symm_apply_apply_mk hy.2 (s ⟨y, h⟩))
  · exact ⟨Dᶜ, hD.isOpen_compl.mem_nhds hx,
      fun _ ↦ 0, (Bundle.contMDiff_zeroSection ℝ V).contMDiffOn,
      fun _ hy h ↦ (hy h).elim⟩

end TauCeti
