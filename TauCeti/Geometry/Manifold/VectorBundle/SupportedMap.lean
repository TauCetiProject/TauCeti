/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap

/-!
# Maps into a vector bundle supported in a fixed set

Let `M` be a manifold modelled on `I` and `V` a vector bundle over `M` with model fiber `F`. A
`C^n` map `S : M → TotalSpace F V` has support in a set `K ⊆ M` when it agrees with the zero
section outside `K`. The support-stage charts of the diagonal on compactly supported symplectic
maps read such maps for the cotangent bundle `V x = TangentSpace I x →L[𝕜] 𝕜`, and
`Set.SupportedMap F V K` bundles them as a subtype. The zero section itself is
`Set.zeroSupportedMap F V K`.

## Main definitions

* `Set.supportedMaps`: the `C^n` maps `M → TotalSpace F V` equal to the zero section outside `K`.
* `Set.SupportedMap`: the subtype of maps supported in `K`.
* `Set.zeroSupportedMap`: the zero section as a supported map.

## Main results

* `Set.mem_supportedMaps`: membership is the pointwise vanishing condition off `K`.
* `Set.supportedMaps_def`: supported maps are the maps satisfying the pointwise vanishing
  condition off `K`.
* `Set.zeroSupportedMap_val`: the underlying map of the zero supported map is the zero section.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11 (the zero section of a vector bundle, and its use for the cotangent
  bundle).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V]

section Zero

variable [∀ x, Zero (V x)]

/-- **Supported maps into a vector bundle.** The `C^n` maps `M → TotalSpace F V` equal to the zero
section of the bundle `V` outside a set `K`. For a compact `K` these are the maps with support in
`K`. -/
def supportedMaps (K : Set M) :
    Set C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ :=
  {S | ∀ x ∉ K, S x = zeroSection F V x}

/-- Membership in `supportedMaps` is the pointwise vanishing condition off `K`. -/
@[simp]
theorem mem_supportedMaps {K : Set M}
    {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯} :
    S ∈ supportedMaps (I := I) (n := n) (F := F) (V := V) K ↔
      ∀ x ∉ K, S x = zeroSection F V x :=
  Iff.rfl

/-- Supported maps are the maps satisfying the pointwise vanishing condition off `K`. -/
theorem supportedMaps_def (K : Set M) :
    supportedMaps (I := I) (n := n) (F := F) (V := V) K =
      {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ |
        ∀ x ∉ K, S x = zeroSection F V x} :=
  by
  ext S
  exact mem_supportedMaps

/-- Maps into a vector bundle supported in a set `K`, bundled as a subtype; a map has support in
`K` when it agrees with the zero section outside `K` (`Set.supportedMaps`). -/
abbrev SupportedMap (K : Set M) :=
  {S : C^n⟮I, M; I.prod 𝓘(𝕜, F), TotalSpace F V⟯ //
    S ∈ supportedMaps (I := I) (n := n) (F := F) (V := V) K}

end Zero

section Bundle

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- The zero section of a vector bundle, as a supported map. -/
def zeroSupportedMap (K : Set M) :
    SupportedMap (I := I) (n := n) (F := F) (V := V) K :=
  ⟨(0 : ContMDiffSection I F n V).toContMDiffMap,
    mem_supportedMaps.mpr fun x _ ↦
      ContMDiffSection.toContMDiffMap_zero_apply (I := I) (F := F) (V := V) x⟩

/-- The underlying map of the zero supported map is the zero section. -/
@[simp]
theorem zeroSupportedMap_val (K : Set M) :
    (zeroSupportedMap (I := I) (n := n) (F := F) (V := V) K).val =
      (0 : ContMDiffSection I F n V).toContMDiffMap := by
  rw [zeroSupportedMap.eq_1]

end Bundle

end Set
