/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Boundary.Seeley
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Extending functions and sections from a regular sublevel

Let `D = {f ≤ a}` be a regular sublevel in a boundaryless manifold `M`. A Banach-valued
function of class `C^k` on `D`, including at its boundary in the sublevel atlas, extends to
a `C^k` function on `M`. The same holds for sections of an ambient vector bundle given along
the inclusion of `D`. Neither result requires compactness of `D`.

The preferred coordinates of `TauCeti.scalarRegularSublevelChartedSpace` extend across the
boundary by the submersion chart formula. Seeley's theorem extends the coordinate expressions
of functions, and hence the fibre coordinates of sections in local trivializations.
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
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {a : ℝ}
  (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)

/-- The preferred extended chart of a regular sublevel agrees near its centre with a smooth
map defined on an ambient open neighbourhood. -/
theorem exists_contMDiffOn_extChartAt_scalarRegularSublevel (x : {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    ∃ W : Set M, IsOpen W ∧ (x : M) ∈ W ∧ ∃ φ : M → EuclideanSpace ℝ (Fin (n + 1)),
      ContMDiffOn I (𝓡 (n + 1)) ∞ φ W ∧
      φ ∘ Subtype.val =ᶠ[𝓝 x] extChartAt (𝓡∂ (n + 1)) x := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have hsrc := extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) x
  rw [extChartAt_source, scalarRegularSublevelChartedSpace_chartAt] at hsrc
  rw [extChartAt_coe, scalarRegularSublevelChartedSpace_chartAt,
    modelWithCornersEuclideanHalfSpace_toFun]
  have hx : f x ≤ a := x.property
  rcases hx.lt_or_eq with hx | hx
  · obtain ⟨r, -, -, hr⟩ := exists_scalarRegularSublevelChartAt_of_lt
      (hf.of_le ENat.LEInfty.out) hreg hn hx
    let L := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
      (F := EuclideanSpace ℝ (Fin (n + 1))) (by rw [hn, finrank_euclideanSpace_fin])
    refine ⟨_, (chartAt H (x : M)).open_source, mem_chart_source _ _,
      fun y ↦ L (extChartAt I (x : M) y - extChartAt I (x : M) x) +
        EuclideanSpace.single 0 (2 * r), ?_, ?_⟩
    · exact (L.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt.sub contMDiffOn_const)).add contMDiffOn_const
    · filter_upwards [hsrc] with y hy using (hr y hy).2.symm
  · have h₁ := (hf.of_le (ENat.LEInfty.out : 1 ≤ ∞)).contMDiffAt (x := (x : M))
    have hp := hreg.isRegularPoint hx
    let c := scalarSubmersionChartAt h₁ hp
    have hc := scalarSubmersionChartAt_mem_maximalAtlas h₁ hp (fun y _ ↦ hf y)
    refine ⟨_, c.open_source, mem_scalarSubmersionChartAt_source h₁ hp,
      scalarRegularSublevelFaceEquiv hn hp ∘ c.extend I,
      (scalarRegularSublevelFaceEquiv hn hp).contDiff.contMDiff.comp_contMDiffOn
        (c.contMDiffOn_extend hc), ?_⟩
    filter_upwards [hsrc] with y hy using
      (scalarRegularSublevelChartAt_apply_of_eq _ hreg hn hx hy).symm

variable {k : ℕ∞} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A function of class `C^k` near a point of a regular sublevel extends to a `C^k` function
on an ambient neighbourhood, agreeing on the whole intersection with the sublevel. -/
theorem exists_contMDiffOn_extension_scalarRegularSublevel
    {x : {x | f x ≤ a}} {U : Set {x | f x ≤ a}} {g : {x | f x ≤ a} → F}
    (hg : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g U) (hU : U ∈ 𝓝 x) :
    ∃ W : Set M, IsOpen W ∧ (x : M) ∈ W ∧ ∃ G : M → F,
      ContMDiffOn I 𝓘(ℝ, F) k G W ∧ ∀ y : {x | f x ≤ a}, (y : M) ∈ W → G y = g y := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  have := IsManifold.of_le (I := 𝓡∂ (n + 1)) (M := {x | f x ≤ a})
    (ENat.LEInfty.out : (k : ℕ∞ω) ≤ ∞)
  obtain ⟨G, hG, heq⟩ := ContMDiffOn.exists_contDiff_comp_extChartAt_eventuallyEq_halfSpace hg hU
  obtain ⟨V, hV, hxV, φ, hφ, hcoord⟩ :=
    exists_contMDiffOn_extChartAt_scalarRegularSublevel hf hreg hn x
  have he : (G ∘ φ) ∘ Subtype.val =ᶠ[𝓝 x] g := (hcoord.fun_comp G).trans heq
  rw [nhds_subtype] at he
  obtain ⟨W, hW, hsub⟩ := mem_comap.mp he
  obtain ⟨O, hOW, hO, hxO⟩ := mem_nhds_iff.mp hW
  exact ⟨V ∩ O, hV.inter hO, ⟨hxV, hxO⟩, G ∘ φ,
    hG.contMDiff.comp_contMDiffOn ((hφ.of_le ENat.LEInfty.out).mono inter_subset_left),
    fun y hy ↦ hsub (a := y) (hOW hy.2)⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- Every Banach-valued `C^k` function on a regular sublevel extends to the ambient manifold
with the same regularity. Taking `f = -ρ` and `a = 0` gives extension from `{ρ ≥ 0}`. -/
theorem exists_contMDiff_extension_scalarRegularSublevel {g : {x | f x ≤ a} → F}
    (hg : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g) :
    ∃ G : M → F, ContMDiff I 𝓘(ℝ, F) k G ∧ G ∘ Subtype.val = g := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  let g₀ : M → F := extend Subtype.val g 0
  have he : g₀ ∘ Subtype.val = g := extend_comp Subtype.val_injective _ _
  have hD : IsClosed {x | f x ≤ a} := isClosed_le hf.continuous continuous_const
  obtain ⟨G, hG, -⟩ := hD.exists_contMDiffMap_eqOn (I := I) (n := k) (g := g₀)
    isOpen_univ (subset_univ _) fun x hx ↦ by
      obtain ⟨W, hW, hxW, G, hG, heq⟩ := exists_contMDiffOn_extension_scalarRegularSublevel
        hf hreg hn (x := ⟨x, hx⟩) (ContMDiff.contMDiffOn hg) univ_mem
      exact ⟨W, hW.mem_nhds hxW, G, hG, fun y hy ↦
        (heq ⟨y, hy.1⟩ hy.2).trans (congrFun he ⟨y, hy.1⟩).symm⟩
  exact ⟨G, G.contMDiff, funext fun y ↦ (hG y.property).trans (congrFun he y)⟩

/-- A `C^k` section of an ambient vector bundle along the inclusion of a regular sublevel
extends to an ambient `C^k` section. The model fibre can be any real Banach space. -/
theorem exists_contMDiffSection_extension_scalarRegularSublevel
    {V : M → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle k F V I]
    (s : (x : {x | f x ≤ a}) → V x)
    (hs : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      ContMDiff (𝓡∂ (n + 1)) (I.prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x.val (s x)) :
    ∃ σ : Cₛ^k⟮I; F, V⟯, ∀ x : {x | f x ≤ a}, σ x = s x := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  let t (y : M) : Set (V y) := {v | ∀ h : f y ≤ a, v = s ⟨y, h⟩}
  have ht (y : M) : Convex ℝ (t y) := by
    intro v hv w hw b c _ _ hbc h
    rw [hv h, hw h, ← add_smul, hbc, one_smul]
  suffices ∃ σ : Cₛ^k⟮I; F, V⟯, ∀ y, σ y ∈ t y by
    obtain ⟨σ, hσ⟩ := this
    exact ⟨σ, fun x ↦ hσ x x.property⟩
  apply exists_contMDiffSection_forall_mem_convex_of_local I V t ht
  intro x
  by_cases hx : f x ≤ a
  · let e := trivializationAt F V x
    let u (y : {x | f x ≤ a}) := TotalSpace.mk' F (E := V) y.val (s y)
    have hu : MapsTo u (Subtype.val ⁻¹' e.baseSet) e.source :=
      fun _ hy ↦ e.mem_source.mpr hy
    have hc := ((e.contMDiffOn_iff hu).mp (ContMDiff.contMDiffOn hs)).2
    have hx' : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
    obtain ⟨W, hW, hxW, G, hG, heq⟩ := exists_contMDiffOn_extension_scalarRegularSublevel
      hf hreg hn (x := ⟨x, hx⟩) hc
      ((e.open_baseSet.preimage continuous_subtypeVal).mem_nhds hx')
    refine ⟨W ∩ e.baseSet, (hW.inter e.open_baseSet).mem_nhds ⟨hxW, hx'⟩,
      fun y ↦ e.symm y (G y), ?_, fun y hy h ↦ ?_⟩
    · rw [e.contMDiffOn_section_iff (hW.inter e.open_baseSet) inter_subset_right]
      exact (hG.mono inter_subset_left).congr fun y hy ↦ by simp only [e.apply_mk_symm hy.2]
    · exact (congrArg (e.symm y) (heq ⟨y, h⟩ hy.1)).trans
        (e.symm_apply_apply_mk hy.2 (s ⟨y, h⟩))
  · exact ⟨{y | f y ≤ a}ᶜ, (isClosed_le hf.continuous continuous_const).isOpen_compl.mem_nhds hx,
      fun _ ↦ 0, (Bundle.contMDiff_zeroSection ℝ V).contMDiffOn,
      fun _ hy h ↦ (hy h).elim⟩

end TauCeti
