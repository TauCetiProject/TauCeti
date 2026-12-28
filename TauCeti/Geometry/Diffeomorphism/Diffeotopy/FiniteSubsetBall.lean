/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Configuration
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction

/-!
# An embedded ball around finitely many points

In a boundaryless Hausdorff `C^2` manifold `M` of finite real dimension at least two, every finite
subset `S` of a nonempty preconnected open set `U` lies in the image of the open unit ball under an
embedding of the whole model space into `U`
(`TauCeti.exists_isLocalDiffeomorph_subset_image_ball_of_isPreconnected`).

A coordinate ball inside `U` contains as many points as `S`. A diffeomorphism of `M` supported in
`U` carries these points to those of `S`, and carries the ball to the required one.

The dimension hypothesis is used only to move several points at once. The result also holds in
dimension one, for intervals in a line or a circle, but this case is not treated here.

## Main results

* `TauCeti.exists_isLocalDiffeomorph_subset_image_ball_of_isPreconnected`: an embedded ball in a
  nonempty preconnected open set, containing a given finite subset.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint* (1965), §4, Homogeneity Lemma.
-/

public section

open Function Metric Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

/-- **An embedded ball around finitely many points.** Let `U` be a nonempty preconnected open subset
of a boundaryless Hausdorff `C^n` manifold of finite real dimension greater than one, and `S ⊆ U`
finite. If `1 ≤ m` and `m + 1 ≤ n`, there is an injective `C^m` local diffeomorphism `φ` from the
model space to `M`, with image in `U`, such that `S` lies in the image of the open unit ball. -/
theorem exists_isLocalDiffeomorph_subset_image_ball_of_isPreconnected {n : ℕ∞ω}
    [IsManifold 𝓘(ℝ, E) n M] {m : ℕ∞} (hdim : 1 < Module.rank ℝ E) (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) + 1 ≤ n) {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hU₀ : U.Nonempty) {S : Set M} (hS : S.Finite) (hSU : S ⊆ U) :
    ∃ φ : E → M, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) m φ ∧ Injective φ ∧ range φ ⊆ U ∧
      S ⊆ φ '' ball 0 1 := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hdim)
  have : IsManifold 𝓘(ℝ, E) m M := .of_le (le_self_add.trans hmn)
  -- An embedding `ψ` of the model space in `U`, sending `0` to some point of `U`.
  obtain ⟨x₀, hx₀⟩ := hU₀
  obtain ⟨W, -, Θ, hWU, -⟩ := exists_diffeomorph_modelSpace_of_isInteriorPoint
    (I := 𝓘(ℝ, E)) (n := m) (mod_cast le_top) BoundarylessManifold.isInteriorPoint
    (hU.mem_nhds hx₀)
  let ψ : E → M := Subtype.val ∘ Θ.symm
  have hψ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) m ψ :=
    fun z ↦ (Θ.symm.isLocalDiffeomorph z).comp (hg := isLocalDiffeomorph_subtype_val _)
  have hψi : Injective ψ := Subtype.val_injective.comp Θ.symm.injective
  have hψU (z : E) : ψ z ∈ U := hWU (Θ.symm z).property
  -- Distinct points `τ x` of the open unit ball for the points `x` of `S`.
  have : Finite S := hS.to_subtype
  have : Infinite (ball (0 : E) 1) := (infinite_of_mem_nhds 0 (ball_mem_nhds 0 one_pos)).to_subtype
  obtain ⟨ν, hν⟩ := exists_injective_nat S
  let τ : S → ball (0 : E) 1 := Infinite.natEmbedding _ ∘ ν
  have hτ : Injective τ := (Infinite.natEmbedding _).injective.comp hν
  -- A diffeomorphism supported in `U` carrying `ψ (τ x)` to `x`.
  obtain ⟨Φ, K, -, hKU, hΦK, hΦ⟩ := exists_diffeotopy_final_comp_eq_of_isPreconnected
    (f := fun x ↦ ψ (τ x)) (g := Subtype.val) hdim hm hmn hU hUc
    (hψi.comp (Subtype.val_injective.comp hτ)) Subtype.val_injective (fun _ ↦ hψU _)
    fun x ↦ hSU x.property
  refine ⟨Φ.final ∘ ψ, fun z ↦ (hψ z).comp (hg := Φ.final.isLocalDiffeomorph _),
    Φ.final.injective.comp hψi, ?_, fun x hx ↦ ⟨τ ⟨x, hx⟩, (τ ⟨x, hx⟩).property,
      congrFun hΦ ⟨x, hx⟩⟩⟩
  rintro _ ⟨z, rfl⟩
  exact Φ.mapsTo_final_of_eqOn_compl hKU hΦK (hψU z)

end TauCeti
