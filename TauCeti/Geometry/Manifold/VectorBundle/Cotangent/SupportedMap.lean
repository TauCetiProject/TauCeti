/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ContMDiffMap
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology

/-!
# Cotangent maps supported in a fixed set

Let `M` be a manifold modelled on `I`. A `C^n` map `S : M → T*M` has support in a set `K ⊆ M`
when it agrees with the zero section outside `K`. The support-stage charts of the diagonal on
compactly supported symplectic maps read such maps, and `Set.SupportedCotangentMap K` bundles
them as a subtype. The zero section itself is `Set.zeroSupportedCotangentMap K`.

## Main definitions

* `Set.supportedCotangentMaps`: the `C^n` maps `M → T*M` equal to the zero section outside `K`.
* `Set.SupportedCotangentMap`: the subtype of maps supported in `K`.
* `Set.zeroSupportedCotangentMap`: the zero section as a supported map.

## Main results

* `Set.mem_supportedCotangentMaps`: membership is the pointwise vanishing condition off `K`.
* `Set.zeroSupportedCotangentMap_val`: the underlying map of the zero supported map is the zero
  section.
* `Set.eventually_nhds_zeroSupportedCotangentMap_of_eventually`: eventual properties in the
  ambient topology restricted to supported maps transfer to the subtype topology near the zero
  supported map.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11 (the cotangent bundle and its zero section).
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}

/-- **Supported maps into the cotangent bundle.** The `C^n` maps `M → T*M` equal to the zero
section outside a set `K`. For a compact `K` these are the maps with support in `K`, and a
one-form whose graph has support in `K` determines such a map (`SmoothForm.degreeOneEquiv`). -/
def supportedCotangentMaps (K : Set M) :
    Set C^n⟮I, M; I.prod 𝓘(𝕜, E →L[𝕜] 𝕜), CotangentBundle I M⟯ :=
  {S | ∀ x ∉ K, S x =
    zeroSection (E →L[𝕜] 𝕜) (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜) x}

/-- Supported `C^n` maps into the cotangent bundle, bundled as a subtype; a map has support in
`K` when it agrees with the zero section outside `K` (`Set.supportedCotangentMaps`). -/
abbrev SupportedCotangentMap (K : Set M) :=
  {S : C^n⟮I, M; I.prod 𝓘(𝕜, E →L[𝕜] 𝕜), CotangentBundle I M⟯ //
    S ∈ supportedCotangentMaps (I := I) (n := n) K}

/-- Membership in `supportedCotangentMaps` is the pointwise vanishing condition off `K`. -/
@[simp]
theorem mem_supportedCotangentMaps {K : Set M}
    {S : C^n⟮I, M; I.prod 𝓘(𝕜, E →L[𝕜] 𝕜), CotangentBundle I M⟯} :
    S ∈ supportedCotangentMaps (I := I) (n := n) K ↔ ∀ x ∉ K, S x =
      zeroSection (E →L[𝕜] 𝕜) (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜) x :=
  Iff.rfl

/-- The zero section as a supported map into the cotangent bundle. -/
def zeroSupportedCotangentMap (K : Set M) :
    SupportedCotangentMap (I := I) (n := n) K :=
  ⟨(0 : ContMDiffSection I (E →L[𝕜] 𝕜) n
      fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜).toContMDiffMap,
    Set.mem_supportedCotangentMaps.mpr fun x _ ↦
      ContMDiffSection.toContMDiffMap_zero_apply (I := I)
        (F := E →L[𝕜] 𝕜) (V := fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜) x⟩

/-- The underlying map of the zero supported cotangent map is the zero section. -/
@[simp]
theorem zeroSupportedCotangentMap_val (K : Set M) :
    (zeroSupportedCotangentMap (I := I) (n := n) K).val =
      (0 : ContMDiffSection I (E →L[𝕜] 𝕜) n
        fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜).toContMDiffMap := by
  rw [zeroSupportedCotangentMap.eq_1]

variable [IsManifold I n M]
  [IsManifold (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) n (CotangentBundle I M)]

/-- On supported cotangent maps, an eventual property in the ambient topology near the zero
section, restricted to the maps vanishing outside `K`, transfers to the subtype near the zero
supported map. -/
theorem eventually_nhds_zeroSupportedCotangentMap_of_eventually (K : Set M)
    {P : C^n⟮I, M; I.prod 𝓘(𝕜, E →L[𝕜] 𝕜), CotangentBundle I M⟯ → Prop}
    (h : ∀ᶠ S in 𝓝[{S : C^n⟮I, M; I.prod 𝓘(𝕜, E →L[𝕜] 𝕜), CotangentBundle I M⟯ |
        ∀ x ∉ K, S x = zeroSection (E →L[𝕜] 𝕜)
          (fun y : M ↦ TangentSpace I y →L[𝕜] 𝕜) x}]
      (0 : ContMDiffSection I (E →L[𝕜] 𝕜) n
        fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜).toContMDiffMap, P S) :
    ∀ᶠ S : SupportedCotangentMap (I := I) (n := n) K in
      𝓝 (zeroSupportedCotangentMap (I := I) (n := n) K), P S.val := by
  rw [eventually_nhds_subtype_iff]
  exact h

end Set
