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
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology

/-!
# Bicollars of regular level components

Let `M` be a smooth manifold without boundary and let `a` be a regular value of a scalar function
`f : M → ℝ` of any dimension. The level `f⁻¹(a)` is then a smooth embedded hypersurface
(`TauCeti.isSmoothEmbedding_coe_regularFiber`). Smooth embeddings are locally flat
(`TauCeti.IsLocallyFlat.of_isSmoothEmbedding`), and hence locally bicollared. When the level
`f⁻¹(a)` is compact, Brown's bicollaring theorem
(`TauCeti.IsLocallyBicollaredWithSides.exists_isBicollar`) turns the two sides `{f < a}` and
`{f > a}` and the local bicollars into a global bicollar of the whole level. Restricting along the
open inclusion of a connected component of the level gives a bicollar for each level component.

These are the bicollars needed by the separation theorem for compact connected hypersurfaces
(`TauCeti.IsBicollar.separates_of_subsingleton_deRhamCohomology_one`). They are proved here for a
regular level directly; no Riemannian metric or gradient normal field is needed. The surface case
is the specialization `Module.finrank ℝ E = 2` at the use site.

## Main results

* `TauCeti.isLocallyBicollared_regularLevel`: a regular level of a scalar function is locally
  bicollared in the ambient manifold.
* `TauCeti.exists_isBicollar_regularLevel`: if the level is compact, the whole regular level has a
  global bicollar, with positive side in `{f < a}` and negative side in `{f > a}`.
* `TauCeti.exists_isBicollar_connectedComponent_regularLevel`: each connected component of the
  regular level has a global bicollar with the same side information.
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

variable {m : ℕ∞ω} [IsManifold I m M]

omit [IsManifold I m M] in
/-- The regular-fiber atlas supplies a locally connected space instance. -/
private theorem locallyConnectedSpace_regularLevel (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := regularFiberChartedSpace (f := f) (c := a) hm hf
      (BoundarylessManifold.isInteriorPoint) hreg
    LocallyConnectedSpace {x : M // f x = a} := by
  let := regularFiberChartedSpace (f := f) (c := a) hm hf
    (BoundarylessManifold.isInteriorPoint) hreg
  exact ChartedSpace.locallyConnectedSpace
    (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) _

/-- **A regular level is locally bicollared.** The level of a regular value of a scalar function is
a smooth embedded hypersurface; smooth embeddings are locally flat, and local flatness in
codimension one is local bicollaring. -/
theorem isLocallyBicollared_regularLevel (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) m f) :
    IsLocallyBicollared (Subtype.val : {x : M // f x = a} → M) := by
  by_cases hne : Nonempty {x : M // f x = a}
  · let x₀ : {x : M // f x = a} := Classical.choice hne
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
    have hle : (1 : ℕ) ≤ Module.finrank ℝ E := by
      simpa only [Module.finrank_self] using (hreg.isRegularPoint x₀.property).finrank_le
    have hfin : Module.finrank ℝ ℝ =
        Module.finrank ℝ E -
          Module.finrank ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ) → ℝ) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_self]
      omega
    obtain ⟨L⟩ := (h_emb.isImmersion.isImmersionOfComplement_complement x₀)
      |>.nonempty_continuousLinearEquiv (Q := ℝ) hfin
    exact (hflat.transHomeomorph L.toHomeomorph (by simp)).isLocallyBicollared
  · rw [isLocallyBicollared_iff]
    intro x
    exact (hne ⟨x⟩).elim

/-- **A compact regular level is bicollared.** If the level `{f = a}` is compact, the whole level
gets a global bicollar; its positive side lies in `{f < a}` and its negative side in `{f > a}`. -/
theorem exists_isBicollar_regularLevel [T2Space M] (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) m f)
    (hcompactLevel : IsCompact {x | f x = a}) :
    ∃ b : {x : M // f x = a} × ℝ → M,
      IsBicollar (Subtype.val : {x : M // f x = a} → M) b ∧
        MapsTo b (univ ×ˢ Ioi (0 : ℝ)) {x | f x < a} ∧
        MapsTo b (univ ×ˢ Iio (0 : ℝ)) {x | a < f x} := by
  let := regularFiberChartedSpace (f := f) (c := a) hm hf
    (BoundarylessManifold.isInteriorPoint) hreg
  have : CompactSpace {x : M // f x = a} := isCompact_iff_compactSpace.mp hcompactLevel
  have : LocallyConnectedSpace {x : M // f x = a} :=
    locallyConnectedSpace_regularLevel (f := f) (a := a) hm hreg hf
  have hloc := isLocallyBicollared_regularLevel (f := f) (a := a) hm hreg hf
  set A : Set M := {x | f x < a} with hAdef
  set B : Set M := {x | a < f x} with hBdef
  have hA : IsOpen A := by
    rw [hAdef]
    exact isOpen_lt hf.continuous continuous_const
  have hB : IsOpen B := by
    rw [hBdef]
    exact isOpen_lt continuous_const hf.continuous
  have hAB : Disjoint A B := by
    rw [hAdef, hBdef]
    refine Set.disjoint_left.mpr fun x h1 h2 => ?_
    simp only [mem_ofPred_eq] at h1 h2
    exact lt_asymm h1 h2
  have hcompl : (range (Subtype.val : {x : M // f x = a} → M))ᶜ = A ∪ B := by
    rw [Subtype.range_val_subtype, hAdef, hBdef]
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union]
    exact ne_iff_lt_or_gt
  have hclA : range (Subtype.val : {x : M // f x = a} → M) ⊆ closure A := by
    rintro _ ⟨x, rfl⟩
    rw [hAdef, hreg.closure_setOfPred_lt (isClosed_le hf.continuous continuous_const)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)]
    exact x.property.le
  have hclB : range (Subtype.val : {x : M // f x = a} → M) ⊆ closure B := by
    rintro _ ⟨x, rfl⟩
    have hregneg : IsRegularValue I 𝓘(ℝ) (-f) (-a) := by
      rw [isRegularValue_neg_iff]
      simpa using hreg
    have hfneg : ContMDiff I 𝓘(ℝ) m (-f) := hf.neg
    have hmem : (x : M) ∈ closure {y | (-f) y < -a} := by
      rw [hregneg.closure_setOfPred_lt (isClosed_le hfneg.continuous continuous_const)
        (fun _ _ => BoundarylessManifold.isInteriorPoint)]
      simp [x.property]
    simpa [hBdef, neg_lt_neg_iff] using hmem
  have htwo : IsLocallyBicollaredWithSides (Subtype.val : {x : M // f x = a} → M) A B :=
    hloc.isLocallyBicollaredWithSides_of_range_subset_closure IsEmbedding.subtypeVal hA hB hAB
      hcompl hclA hclB
  obtain ⟨b, hb, hpos, hneg⟩ := htwo.exists_isBicollar Subtype.val_injective hA hB hAB
  refine ⟨b, hb, ?_, ?_⟩
  · simpa [hAdef] using hpos
  · simpa [hBdef] using hneg

/-- **Each connected component of a compact regular level is bicollared.** The bicollar is the
restriction of the global one to the open component, with the same side information. -/
theorem exists_isBicollar_connectedComponent_regularLevel [T2Space M] (hm : 1 ≤ m)
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) m f)
    (hcompactLevel : IsCompact {x | f x = a})
    (p : {x : M // f x = a}) :
    ∃ b : connectedComponent p × ℝ → M,
      IsBicollar ((Subtype.val : {x : M // f x = a} → M) ∘ Subtype.val) b ∧
        MapsTo b (univ ×ˢ Ioi (0 : ℝ)) {x | f x < a} ∧
        MapsTo b (univ ×ˢ Iio (0 : ℝ)) {x | a < f x} := by
  let := regularFiberChartedSpace (f := f) (c := a) hm hf
    (BoundarylessManifold.isInteriorPoint) hreg
  have : LocallyConnectedSpace {x : M // f x = a} :=
    locallyConnectedSpace_regularLevel (f := f) (a := a) hm hreg hf
  obtain ⟨b, hb, hpos, hneg⟩ :=
    exists_isBicollar_regularLevel (f := f) (a := a) hm hreg hf hcompactLevel
  refine ⟨fun q => b ((q.1, q.2)), hb.restrict isOpen_connectedComponent, ?_, ?_⟩
  · intro q ht
    simpa using hpos (x := ((q.1 : {x : M // f x = a}), q.2)) ⟨mem_univ _, ht.2⟩
  · intro q ht
    simpa using hneg (x := ((q.1 : {x : M // f x = a}), q.2)) ⟨mem_univ _, ht.2⟩

end TauCeti
