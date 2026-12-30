/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pushforward
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Pushforwards of closed sets of covectors are closed

Let `f : X → Y` be a `C¹` map of real manifolds, `Y` Hausdorff, proper on a set `C ⊆ X`: the part
`C ∩ f⁻¹(K)` of `C` over every compact `K ⊆ Y` is compact. Let `Γ` be a set of covectors of `X`,
closed in the complement of the zero section. Then the pushforward

`f_* (Γ, C) = {(f x, η) | x ∈ C, (x, η ∘ D f(x)) ∈ Γ, or η ≠ 0 and η ∘ D f(x) = 0}`

(`ContMDiffMap.covectorPushforward`) is closed in the complement of the zero section of `T*Y`
(`ContMDiffMap.isOpen_diff_covectorPushforward`). If moreover `Γ` is a cone, so is `f_* (Γ, C)`
(`ContMDiffMap.smul_mem_covectorPushforward`), and if `Γ` contains no zero covector, neither does
`f_* (Γ, C)` (`ContMDiffMap.ne_zero_of_mem_covectorPushforward`). So if `Γ` satisfies the conditions
imposed on a cone in the normal topologies, `f_* (Γ, C)` satisfies them too.

This is the manifold version of `TauCeti.isOpen_diff_covectorPushforward`, with a set `C` on which
`f` is proper in place of a compact set. Closedness is stated as openness of the set of nonzero
covectors outside the cone.

## The argument

Suppose that covectors `(f xᵢ, ηᵢ)` of `f_* (Γ, C)`, `xᵢ ∈ C`, converge to a nonzero covector
`(y, η)`. Since `f xᵢ → y` and the restriction of `f` to `C` is a proper map, the points `xᵢ`
accumulate at a point `x ∈ C` with `f x = y`. Along a subfamily, `ηᵢ ∘ D f(xᵢ) → η ∘ D f(x)`, which
is therefore zero or a covector of `Γ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13.
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §6.
-/

public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace ContMDiffMap

open TauCeti (CotangentBundle zeroSectionCompl mem_zeroSectionCompl isOpen_zeroSectionCompl)

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
  [T2Space Y]
  {n : ℕ∞ω} {f : C^n⟮I, X; J, Y⟯} {C : Set X} {Γ : Set (CotangentBundle I X)}

/-- **The pushforward of a closed set of covectors along a map proper on `C` is closed.** Let `Γ`
be a set of covectors of `X`, closed in the complement of the zero section, and let `C ∩ f⁻¹(K)` be
compact for every compact `K ⊆ Y`. Then `f_* (Γ, C)` is closed in the complement of the zero
section. -/
theorem isOpen_diff_covectorPushforward (hn : n ≠ 0)
    (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) :
    IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \
      f.covectorPushforward C Γ) := by
  have hf : ContMDiff I J 1 f := f.contMDiff.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
  -- The restriction of `f` to `C` is a proper map, since `Y` is first countable.
  have : FirstCountableTopology H' := J.isClosedEmbedding.isInducing.firstCountableTopology
  have : FirstCountableTopology Y := ChartedSpace.firstCountableTopology (H := H')
  have hfC : IsProperMap (C.domRestrict f) := isProperMap_iff_isCompact_preimage.2
    ⟨hf.continuous.continuousOn.domRestrict, fun K hK ↦ by
      rw [Subtype.isCompact_iff, domRestrict_eq, preimage_comp, Subtype.image_preimage_coe]
      exact hC K hK⟩
  refine isOpen_iff_ultrafilter.2 fun q₀ ⟨hq₀, hq₀Γ⟩ 𝒰 h𝒰 ↦ ?_
  -- Otherwise there are points `x q ∈ C` over the base points of the covectors `q ∈ f_* (Γ, C)`
  -- converging to `q₀`.
  by_contra hmem
  have hΓ𝒰 : ∀ᶠ q in 𝒰, q ∈ f.covectorPushforward C Γ := by
    rw [𝒰.sdiff_mem_iff, not_and_not_right] at hmem
    exact hmem (h𝒰 ((isOpen_zeroSectionCompl ℝ _ _).mem_nhds hq₀))
  have hC𝒰 : ∀ᶠ q : CotangentBundle J Y in 𝒰, ∃ x : C, f x = q.proj ∧
      (TotalSpace.mk (x : X) (q.snd ∘L mfderiv I J f x) ∈ Γ ∨
        (q.snd ≠ 0 ∧ q.snd ∘L mfderiv I J f x = 0)) :=
    hΓ𝒰.mono fun q hq ↦ let ⟨x, hxC, h⟩ := mem_covectorPushforward.1 hq; ⟨⟨x, hxC⟩, h⟩
  obtain ⟨x, hx⟩ := hC𝒰.choice
  have hproj : Tendsto (fun q : CotangentBundle J Y ↦ q.proj) 𝒰 (𝓝 q₀.proj) :=
    ((FiberBundle.continuous_proj _ _).tendsto _).mono_left h𝒰
  -- As `f` is proper on `C`, they converge to a point `x₀ ∈ C` over the base point of `q₀`.
  have hfx : Tendsto (C.domRestrict f) (𝒰.map x) (𝓝 q₀.proj) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact hproj.congr' (hx.mono fun q hq ↦ hq.1.symm)
  obtain ⟨⟨x₀, hx₀C⟩, hfx₀, hx₀'⟩ := hfC.ultrafilter_le_nhds_of_tendsto hfx
  rw [Ultrafilter.coe_map] at hx₀'
  have hx₀ : Tendsto (fun q ↦ (x q : X)) 𝒰 (𝓝 x₀) :=
    (continuous_subtypeVal.tendsto _).comp hx₀'
  obtain ⟨y₀, η₀⟩ := q₀
  obtain rfl : f x₀ = y₀ := hfx₀
  -- The covectors `q` pull back to covectors converging to the pullback of `q₀`.
  have hlim : Tendsto (fun q : CotangentBundle J Y ↦
      (TotalSpace.mk (x q : X) (q.snd ∘L mfderiv I J f (x q)) : CotangentBundle I X)) 𝒰
      (𝓝 (TotalSpace.mk x₀ (η₀ ∘L mfderiv I J f x₀))) :=
    TauCeti.CotangentBundle.tendsto_mk_comp_mfderiv (η := fun q ↦ q.snd)
      hf.contMDiffAt hx₀
      ((tendsto_id.mono_left h𝒰).congr' (hx.mono fun q hq ↦
        TauCeti.CotangentBundle.ext hq.1.symm fun _ ↦ rfl))
  -- Since `q₀` is not in `f_* (Γ, C)`, the limit is a nonzero covector outside the closed set `Γ`.
  simp only [mem_covectorPushforward, not_exists, not_and, not_or] at hq₀Γ
  obtain ⟨hΓ₀, h₀⟩ := hq₀Γ x₀ hx₀C rfl
  have hnhds := hlim (hΓ.mem_nhds
    ⟨mem_zeroSectionCompl.2 (h₀ (mem_zeroSectionCompl.1 hq₀)), hΓ₀⟩)
  obtain ⟨q, hq, hq0, hqΓ⟩ := (hx.and hnhds).exists
  exact hq.2.elim hqΓ fun h ↦ mem_zeroSectionCompl.1 hq0 h.2

end ContMDiffMap
