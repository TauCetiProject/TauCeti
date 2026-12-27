/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry

/-!
# Smoothness of maps into closed subspaces

A map from a manifold into a normed space whose values lie in a closed complemented subspace `p`
is `C^n` as a map into `p` as soon as it is `C^n` into the ambient space: composing with a
continuous linear projection onto `p` reads it as a map into `p`. Every finite-dimensional
subspace of a normed space over a complete field is closed complemented
(`Submodule.ClosedComplemented.of_finiteDimensional`).

For a closed submodule `S` that need not be complemented, and an ambient space that need not be
complete, inclusion into the ambient space still reflects smoothness when the order `m` is
finite or `∞`: a map into `S` is `C^m` at a point once its composite with the inclusion is. No
regularity of the source atlas is needed. The proof reads the map in charts and applies the
pointwise criterion `ContDiffWithinAt.of_subtypeVal_comp` on the range of the model, which is a
set of unique differentiability.

In the other direction, the parametrization `v ↦ w₀ + v` of an affine subspace by its direction is
smooth.

## Main results

* `Submodule.contMDiff_const_add`: the translate `v ↦ w₀ + v` of the inclusion of a subspace is
  smooth.
* `ContMDiff.codRestrict_submodule`: a `C^n` map with values in a closed complemented subspace is
  `C^n` into that subspace.
* `ContMDiffAt.of_subtypeVal_comp`: inclusion into the ambient space reflects `C^m` smoothness at
  a point into any closed submodule, at a finite order or at `m = ∞`.
* `ContMDiff.of_subtypeVal_comp`: the global version of `ContMDiffAt.of_subtypeVal_comp`.
-/

public section

open scoped ContDiff Manifold
open Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}

/-- The translate `v ↦ w₀ + v` of the inclusion of a subspace `V` of a normed space, which
parametrizes the affine subspace through `w₀` with direction `V`, is smooth. -/
theorem Submodule.contMDiff_const_add (V : Submodule 𝕜 F) (w₀ : F) :
    ContMDiff 𝓘(𝕜, V) 𝓘(𝕜, F) n (fun v : V ↦ w₀ + (v : F)) :=
  (contDiff_const.add V.subtypeL.contDiff).contMDiff

/-- A `C^n` map into a normed space whose values lie in a closed complemented subspace `p` is
`C^n` as a map into `p`. -/
theorem ContMDiff.codRestrict_submodule {p : Submodule 𝕜 F} (hp : p.ClosedComplemented)
    {f : M → F} (hf : ContMDiff I 𝓘(𝕜, F) n f) (h : ∀ x, f x ∈ p) :
    ContMDiff I 𝓘(𝕜, p) n (fun x ↦ (⟨f x, h x⟩ : p)) := by
  obtain ⟨P, hP⟩ := hp
  exact (P.contDiff.contMDiff.comp hf).congr fun x ↦ (hP ⟨f x, h x⟩).symm

/-- Let `m` be a finite order or `∞`. A map from `M` to a closed submodule is `C^m` at `x` if its
composite with the inclusion into the ambient normed space is `C^m` at `x`. -/
theorem ContMDiffAt.of_subtypeVal_comp {m : ℕ∞} {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : M → S} {x : M} (hf : ContMDiffAt I 𝓘(𝕜, F) m (Subtype.val ∘ f) x) :
    ContMDiffAt I 𝓘(𝕜, S) m f x := by
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨IsEmbedding.subtypeVal.isInducing.continuousAt_iff.2 hf.1, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at hf ⊢
  exact hf.2.of_subtypeVal_comp hS I.uniqueDiffOn
    (extChartAt_target_subset_range x (mem_extChartAt_target x))

/-- Let `m` be a finite order or `∞`. A map from `M` to a closed submodule is `C^m` if its
composite with the inclusion into the ambient normed space is `C^m`. -/
theorem ContMDiff.of_subtypeVal_comp {m : ℕ∞} {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F))
    {f : M → S} (hf : ContMDiff I 𝓘(𝕜, F) m (Subtype.val ∘ f)) :
    ContMDiff I 𝓘(𝕜, S) m f :=
  fun x ↦ (hf x).of_subtypeVal_comp hS
