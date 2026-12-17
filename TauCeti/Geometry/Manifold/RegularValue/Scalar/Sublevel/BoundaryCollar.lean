/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.LocallyFlat.Separation
public import TauCeti.Geometry.Manifold.LocallyFlat.Smooth
import TauCeti.Geometry.Manifold.RegularValue.Factorization
import TauCeti.Geometry.Manifold.Immersion.Basic

/-!
# Bicollars of regular level components

Let `M` be a smooth manifold without boundary and let `a` be a regular value of a scalar function
`f : M → ℝ`. The level `f⁻¹(a)` is then a smooth embedded hypersurface
(`TauCeti.isSmoothEmbedding_coe_regularFiber`). Smooth embeddings are locally flat
(`TauCeti.IsLocallyFlat.of_isSmoothEmbedding`), and hence locally bicollared. When the sublevel
`{f ≤ a}` is compact, the level is compact, and Brown's bicollaring theorem
(`TauCeti.IsLocallyBicollaredWithSides.exists_isBicollar`) turns the two sides `{f < a}` and
`{f > a}` and the local bicollars into a global bicollar of the whole level. Restricting along the
open inclusion of a connected component of the level gives a bicollar for each level component.

These are the bicollars needed by the separation theorem for compact connected hypersurfaces
(`TauCeti.IsBicollar.separates_of_subsingleton_deRhamCohomology_one`). They are proved here for a
regular level directly; no Riemannian metric or gradient normal field is needed.

## Main results

* `TauCeti.isLocallyBicollared_regularLevel`: a nonempty regular level of a scalar function in a
  smooth surface is locally bicollared in the ambient surface.
* `TauCeti.exists_isBicollar_regularLevel`: if the sublevel is compact, the whole regular level
  has a global bicollar, and the collar is clean: it meets the level only along its zero section.
* `TauCeti.exists_isBicollar_connectedComponent`: each connected component of the regular level
  has a clean global bicollar.
-/

public section

noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {a : ℝ}

/-- An interior point of a regular level is in the closure of both strict sublevels. This is the
content of the local submersion normal form; we only need the filter statement that a map at a
regular point is open (`TauCeti.IsRegularPoint.map_nhds_eq`). -/
private theorem mem_closure_lt_of_isRegularValue (hm : 1 ≤ m) [IsManifold I m M]
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) m f) {x : M} (hx : f x = a) :
    x ∈ closure {y | f y < a} := by
  have hmap := (hreg.isRegularPoint hx).map_nhds_eq (hf.contMDiffAt.of_le hm)
    one_ne_zero
  rw [mem_closure_iff_nhds]
  intro U hU
  have hU' : f '' U ∈ 𝓝 a := by
    rw [← hx, ← hmap]
    exact Filter.image_mem_map hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU'
  have hpt : a - ε / 2 ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |(a - ε / 2) - a| = ε / 2 := by
      rw [show (a - ε / 2) - a = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [habs]
    linarith
  obtain ⟨y, hyU, hyf⟩ := hball hpt
  exact ⟨y, hyU, by change f y < a; rw [hyf]; linarith⟩

private theorem clean_bicollar_of_isBicollar (b : {x : M // f x = a} × ℝ → M)
    (hb : IsBicollar (Subtype.val : {x : M // f x = a} → M) b) :
    ∀ (p : {x : M // f x = a}) (t : ℝ), f (b (p, t)) = a ↔ t = 0 := by
  intro p t
  constructor
  · intro h
    have hbq : b (p, t) = b (⟨b (p, t), h⟩, 0) := by
      rw [hb.apply_zero]
    exact congrArg Prod.snd (hb.isOpenEmbedding.injective hbq)
  · rintro rfl
    rw [hb.apply_zero]
    exact p.property

variable {m : ℕ∞ω} [IsManifold I m M]

/-- **A regular level is locally bicollared.** The level of a regular value of a scalar function
on a smooth surface is a smooth embedded hypersurface; smooth embeddings are locally flat, and
local flatness in codimension one is local bicollaring. -/
theorem isLocallyBicollared_regularLevel (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) m f)
    (hn : Module.finrank ℝ E = 2) [Nonempty {x : M // f x = a}] :
    IsLocallyBicollared (Subtype.val : {x : M // f x = a} → M) := by
  let := regularFiberChartedSpace (f := f) (c := a) hm hf
    (BoundarylessManifold.isInteriorPoint) hreg
  have h_emb : Manifold.IsSmoothEmbedding
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) I m
      (Subtype.val : {x : M // f x = a} → M) :=
    isSmoothEmbedding_coe_regularFiber (f := f) (c := a) hm hf
      (BoundarylessManifold.isInteriorPoint) hreg
  have hflat : IsLocallyFlat (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ)
      h_emb.isImmersion.complement (Subtype.val : {x : M // f x = a} → M) :=
    IsLocallyFlat.of_isSmoothEmbedding h_emb
  have hfin : Module.finrank ℝ ℝ =
      Module.finrank ℝ E -
        Module.finrank ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) := by
    rw [hn]
    simp
  obtain ⟨L⟩ := (h_emb.isImmersion.isImmersionOfComplement_complement
    (Classical.choice ‹Nonempty {x : M // f x = a}›)).nonempty_continuousLinearEquiv
      (Q := ℝ) hfin
  exact (hflat.transHomeomorph L.toHomeomorph (by simp)).isLocallyBicollared

/-- **A compact regular level is bicollared.** If the sublevel `{f ≤ a}` is compact and the level
is nonempty, then the whole level gets a global bicollar. The positivity and negativity sides
`{f < a}` and `{f > a}` are the two sides of the collar, and the collar meets the level only along
its zero section. -/
theorem exists_isBicollar_regularLevel [T2Space M] (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) m f)
    (hn : Module.finrank ℝ E = 2) (hcompact : IsCompact {x | f x ≤ a})
    [Nonempty {x : M // f x = a}] :
    ∃ b : {x : M // f x = a} × ℝ → M,
      IsBicollar (Subtype.val : {x : M // f x = a} → M) b ∧
        ∀ (p : {x : M // f x = a}) (t : ℝ), f (b (p, t)) = a ↔ t = 0 := by
  let := regularFiberChartedSpace (f := f) (c := a) hm hf
    (BoundarylessManifold.isInteriorPoint) hreg
  have hloc := isLocallyBicollared_regularLevel (f := f) (a := a) hm hreg hf hn
  have : LocallyConnectedSpace {x : M // f x = a} :=
    ChartedSpace.locallyConnectedSpace
      (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) _
  have hcompactLevel : IsCompact {x | f x = a} :=
    hcompact.of_isClosed_subset (isClosed_eq hf.continuous continuous_const)
      (fun _ hx => le_of_eq hx)
  have : CompactSpace {x : M // f x = a} := isCompact_iff_compactSpace.mp hcompactLevel
  let A : Set M := {x | f x < a}
  let B : Set M := {x | a < f x}
  have hA : IsOpen A := isOpen_lt hf.continuous continuous_const
  have hB : IsOpen B := isOpen_lt continuous_const hf.continuous
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    change f x < a at hxA
    change a < f x at hxB
    linarith
  have hcompl : (range (Subtype.val : {x : M // f x = a} → M))ᶜ = A ∪ B := by
    rw [Subtype.range_val_subtype]
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union]
    constructor
    · intro h
      exact lt_or_gt_of_ne h
    · rintro (h | h) hx
      · change f x < a at h
        linarith
      · change a < f x at h
        linarith
  have hclA : range (Subtype.val : {x : M // f x = a} → M) ⊆ closure A := by
    rintro _ ⟨x, rfl⟩
    exact mem_closure_lt_of_isRegularValue (f := f) (a := a) hm hreg hf x.property
  have hclB : range (Subtype.val : {x : M // f x = a} → M) ⊆ closure B := by
    rintro _ ⟨x, rfl⟩
    have hregneg : IsRegularValue I 𝓘(ℝ) (-f) (-a) := by
      rw [isRegularValue_neg_iff]
      simpa using hreg
    have hfneg : ContMDiff I 𝓘(ℝ) m (-f) := hf.neg
    have h := mem_closure_lt_of_isRegularValue (f := -f) (a := -a) hm hregneg hfneg
      (by simpa using x.property)
    simpa [B, neg_lt_neg_iff] using h
  have htwo : IsLocallyBicollaredWithSides (Subtype.val : {x : M // f x = a} → M) A B :=
    hloc.isLocallyBicollaredWithSides_of_range_subset_closure IsEmbedding.subtypeVal hA hB hAB
      hcompl hclA hclB
  obtain ⟨b, hb, -⟩ := htwo.exists_isBicollar Subtype.val_injective hA hB hAB
  exact ⟨b, hb, clean_bicollar_of_isBicollar b hb⟩

/-- **Each connected component of a compact regular level is bicollared.** The bicollar is the
restriction of the global one to the open component, and it is clean: it meets the level only
along its zero section. -/
theorem exists_isBicollar_connectedComponent [T2Space M] (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) m f)
    (hn : Module.finrank ℝ E = 2) (hcompact : IsCompact {x | f x ≤ a})
    (p : {x : M // f x = a}) :
    ∃ b : connectedComponent p × ℝ → M,
      IsBicollar ((Subtype.val : {x : M // f x = a} → M) ∘ Subtype.val) b ∧
        ∀ (q : connectedComponent p) (t : ℝ),
          f (b (q, t)) = a ↔ t = 0 := by
  let := regularFiberChartedSpace (f := f) (c := a) hm hf
    (BoundarylessManifold.isInteriorPoint) hreg
  have : Nonempty {x : M // f x = a} := ⟨p⟩
  have : LocallyConnectedSpace {x : M // f x = a} :=
    ChartedSpace.locallyConnectedSpace
      (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) _
  obtain ⟨b, hb, hclean⟩ :=
    exists_isBicollar_regularLevel (f := f) (a := a) hm hreg hf hn hcompact
  have hC : IsOpen (connectedComponent p : Set {x : M // f x = a}) :=
    isOpen_connectedComponent
  have hinc : IsOpenEmbedding
      (fun q : connectedComponent p × ℝ => ((q.fst : {x : M // f x = a}), q.snd)) :=
    hC.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  refine ⟨fun q => b ((q.fst : {x : M // f x = a}), q.snd), ⟨?_, fun q => ?_⟩, fun q t => ?_⟩
  · exact hb.isOpenEmbedding.comp hinc
  · exact hb.apply_zero (q : {x : M // f x = a})
  · exact hclean (q : {x : M // f x = a}) t

end TauCeti
