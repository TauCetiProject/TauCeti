/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap

/-!
# Cotangent maps supported in a fixed set

Let `M` be a manifold modelled on `I`. A `C^∞` map `S : M → T*M` has support in a set `K ⊆ M`
when it agrees with the zero section outside `K`. The support-stage charts of the diagonal on
compactly supported symplectic maps read such maps, and `Set.SupportedCotangentMap K` bundles
them as a subtype. The zero section itself is `Set.zeroSupportedCotangentMap K`.

## Main definitions

* `Set.supportedCotangentMaps`: the `C^∞` maps `M → T*M` equal to the zero section outside `K`.
* `Set.SupportedCotangentMap`: the subtype of maps supported in `K`.
* `Set.zeroSupportedCotangentMap`: the zero section as a supported map.

## Main results

* `Set.mem_supportedCotangentMaps`: membership is the pointwise vanishing condition off `K`.
* `Set.zeroSupportedCotangentMap_val`: the underlying map of the zero supported map is the zero
  section.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11 (the cotangent bundle and its zero section).
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped Manifold ContDiff Topology

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Supported maps into the cotangent bundle.** The `C^∞` maps `M → T*M` equal to the zero
section outside a set `K`. For a compact `K` these are the maps with support in `K`, and a
one-form whose graph has support in `K` determines such a map (`SmoothForm.degreeOneEquiv`). -/
@[expose] def supportedCotangentMaps (K : Set M) :
    Set C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ :=
  {S | ∀ x ∉ K, S x =
    zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x}

/-- Supported `C^∞` maps into the cotangent bundle, bundled as a subtype; a map has support in
`K` when it agrees with the zero section outside `K` (`Set.supportedCotangentMaps`). -/
abbrev SupportedCotangentMap (K : Set M) :=
  {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯ //
    S ∈ supportedCotangentMaps (I := I) K}

/-- Membership in `supportedCotangentMaps` is the pointwise vanishing condition off `K`. -/
@[simp]
theorem mem_supportedCotangentMaps {K : Set M}
    {S : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} :
    S ∈ supportedCotangentMaps (I := I) K ↔ ∀ x ∉ K, S x =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x :=
  Iff.rfl

/-- The zero section as a supported map into the cotangent bundle. -/
@[expose] def zeroSupportedCotangentMap (K : Set M) :
    SupportedCotangentMap (I := I) K :=
  ⟨(0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
      fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap,
    fun x _ ↦ ContMDiffSection.toContMDiffMap_zero_apply (I := I)
      (F := E →L[ℝ] ℝ) (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x⟩

/-- The underlying map of the zero supported cotangent map is the zero section. -/
@[simp]
theorem zeroSupportedCotangentMap_val (K : Set M) :
    (zeroSupportedCotangentMap (I := I) K).val =
      (0 : ContMDiffSection I (E →L[ℝ] ℝ) ∞
        fun x : M ↦ TangentSpace I x →L[ℝ] ℝ).toContMDiffMap :=
  rfl

end Set
