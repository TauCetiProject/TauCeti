/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smoothness of maps into closed subspaces

A map from a manifold into a normed space whose values lie in a closed complemented subspace `p`
is `C^n` as a map into `p` as soon as it is `C^n` into the ambient space: composing with a
continuous linear projection onto `p` reads it as a map into `p`. Every finite-dimensional
subspace of a normed space over a complete field is closed complemented
(`Submodule.ClosedComplemented.of_finiteDimensional`).

For a closed submodule `S` that need not be complemented, and an ambient space that need not be
complete, inclusion into the ambient space still reflects smoothness when the order `m` is
finite or `∞` and the source is a `C^m` manifold: a map into `S` is `C^m` once its composite
with the inclusion is. The proof reads the map in charts and applies the within-set criterion
`ContDiffOn.of_subtypeVal_comp` on the unique-differentiability chart targets.

## Main results

* `ContMDiff.codRestrict_submodule`: a `C^n` map with values in a closed complemented subspace is
  `C^n` into that subspace.
* `ContMDiff.of_subtypeVal_comp`: inclusion into the ambient space reflects `C^m` smoothness
  into any closed submodule, at a finite order or at `m = ∞`, when the source is a `C^m`
  manifold.
-/

public section

open scoped ContDiff Manifold
open Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}

/-- A `C^n` map into a normed space whose values lie in a closed complemented subspace `p` is
`C^n` as a map into `p`. -/
theorem ContMDiff.codRestrict_submodule {p : Submodule 𝕜 F} (hp : p.ClosedComplemented)
    {f : M → F} (hf : ContMDiff I 𝓘(𝕜, F) n f) (h : ∀ x, f x ∈ p) :
    ContMDiff I 𝓘(𝕜, p) n (fun x ↦ (⟨f x, h x⟩ : p)) := by
  obtain ⟨P, hP⟩ := hp
  exact (P.contDiff.contMDiff.comp hf).congr fun x ↦ (hP ⟨f x, h x⟩).symm

/-- Let `m` be a finite order or `∞`, and let `M` be a `C^m` manifold. A map from `M` to a closed
submodule is `C^m` if its composite with the inclusion into the ambient normed space is `C^m`. -/
theorem ContMDiff.of_subtypeVal_comp {m : ℕ∞} [IsManifold I m M]
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) {f : M → S}
    (hf : ContMDiff I 𝓘(𝕜, F) m (Subtype.val ∘ f)) :
    ContMDiff I 𝓘(𝕜, S) m f := by
  refine contMDiff_iff.2 ⟨IsEmbedding.subtypeVal.isInducing.continuous_iff.2 hf.continuous, ?_⟩
  intro x y
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, Set.preimage_univ,
    Set.inter_univ, PartialEquiv.refl_coe, Function.id_comp]
  exact ContDiffOn.of_subtypeVal_comp hS (uniqueDiffOn_extChartAt_target x)
    ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn)
