/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.InverseOnImage
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential

/-!
# Regularity of the inverse of a parametrization defined on a set

Let `Φ` be a map from a set `s` in a normed space into a manifold `M`, with invertible derivative
within `s` at every point of `s`, and let `g` be a left inverse of `Φ` on `s` which is continuous on
`Φ '' s`. Then the derivative of `g` within `Φ '' s` is the inverse of that of `Φ`. If `Φ` is `C^n`,
`n ≤ ∞`, and `s` has unique derivatives, for instance if it is a convex body, then `g` is `C^n` on
`Φ '' s`. The set `Φ '' s` need not be open, so this gives the regularity of the inverse up to the
boundary of a parametrized closed piece of `M`. These are the manifold forms of
`Set.LeftInvOn.hasFDerivWithinAt_image` and `Set.LeftInvOn.contDiffOn_image`, to which they reduce
in an extended chart of `M`; the manifold may have boundary or corners.

## Main results

* `Set.LeftInvOn.hasMFDerivWithinAt_image`: the derivative of the inverse within the image.
* `Set.LeftInvOn.contMDiffOn_image`: the inverse is `C^n` on the image.
-/

public section

open Set Filter
open scoped Manifold Topology ContDiff

variable {𝕜 V E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {Φ : V → M} {g : M → V} {s : Set V}

/-- An invertible derivative of a map into a manifold is still invertible after composition with an
extended chart. -/
private theorem isInvertible_fderivWithin_extChartAt_comp [IsManifold I 1 M] {v : V} {x : M}
    {A : V ≃L[𝕜] TangentSpace I (Φ v)}
    (hA : HasMFDerivWithinAt 𝓘(𝕜, V) I Φ s v (A : V →L[𝕜] TangentSpace I (Φ v)))
    (hs : UniqueDiffWithinAt 𝕜 s v) (hv : Φ v ∈ (extChartAt I x).source) :
    (fderivWithin 𝕜 (extChartAt I x ∘ Φ) s v).IsInvertible := by
  obtain ⟨B, hB⟩ := isInvertible_mfderiv_extChartAt hv
  have hc : HasMFDerivAt I 𝓘(𝕜, E) (extChartAt I x) (Φ v)
      (B : TangentSpace I (Φ v) →L[𝕜] TangentSpace 𝓘(𝕜, E) (extChartAt I x (Φ v))) :=
    hB ▸ (mdifferentiableAt_extChartAt ((extChartAt_source I x) ▸ hv)).hasMFDerivAt
  let e : V ≃L[𝕜] E := A.trans B
  have h : HasFDerivWithinAt (extChartAt I x ∘ Φ) (e : V →L[𝕜] E) s v :=
    (hc.comp_hasMFDerivWithinAt v hA).hasFDerivWithinAt
  exact ⟨e, (h.fderivWithin hs).symm⟩

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- The image of a set under a map into a manifold, read in an extended chart. -/
private theorem image_extChartAt_comp (x : M) :
    (extChartAt I x ∘ Φ) '' (s ∩ Φ ⁻¹' (extChartAt I x).source) =
      (extChartAt I x).symm ⁻¹' (Φ '' s) ∩ (extChartAt I x).target := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv.1, ((extChartAt I x).left_inv hv.2).symm⟩, (extChartAt I x).map_source hv.2⟩
  · rintro ⟨⟨v, hv, hvz⟩, hz⟩
    exact ⟨v, ⟨hv, by rw [mem_preimage, hvz]; exact (extChartAt I x).map_target hz⟩, by
      rw [Function.comp_apply, hvz, (extChartAt I x).right_inv hz]⟩

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- Near the image of the base point, the image of `image_extChartAt_comp` is the set within which
derivatives on the manifold are taken. -/
private theorem image_extChartAt_comp_eventuallyEqSet (x : M) :
    (extChartAt I x ∘ Φ) '' (s ∩ Φ ⁻¹' (extChartAt I x).source) =ᶠ[𝓝 (extChartAt I x x)]
      ((extChartAt I x).symm ⁻¹' (Φ '' s) ∩ range I : Set E) := by
  rw [image_extChartAt_comp, ← nhdsWithin_eq_iff_eventuallyEqSet, nhdsWithin_inter,
    nhdsWithin_inter, nhdsWithin_extChartAt_target_eq]

namespace Set.LeftInvOn

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- A left inverse of `Φ`, read in an extended chart. -/
private theorem comp_extChartAt_symm (hg : LeftInvOn g Φ s) (x : M) :
    LeftInvOn (g ∘ (extChartAt I x).symm) (extChartAt I x ∘ Φ)
      (s ∩ Φ ⁻¹' (extChartAt I x).source) := fun v hv ↦ by
  simp only [Function.comp_apply, (extChartAt I x).left_inv hv.2, hg hv.1]

/-- **The derivative of an inverse on an image in a manifold.** If `g` is a left inverse of `Φ` on
`s`, continuous within `Φ '' s` at `Φ v`, and `Φ` has the invertible derivative `A` within `s` at
`v ∈ s`, then `g` has the derivative `A⁻¹` within `Φ '' s` at `Φ v`. -/
theorem hasMFDerivWithinAt_image (hg : LeftInvOn g Φ s) {v : V} (hv : v ∈ s)
    (hgc : ContinuousWithinAt g (Φ '' s) (Φ v)) {A : V ≃L[𝕜] TangentSpace I (Φ v)}
    (hA : HasMFDerivWithinAt 𝓘(𝕜, V) I Φ s v (A : V →L[𝕜] TangentSpace I (Φ v))) :
    HasMFDerivWithinAt I 𝓘(𝕜, V) g (Φ '' s) (Φ v) (A.symm : TangentSpace I (Φ v) →L[𝕜] V) := by
  refine ⟨hgc, ?_⟩
  let e : V ≃L[𝕜] E := A
  have hd : HasFDerivWithinAt (extChartAt I (Φ v) ∘ Φ) (e : V →L[𝕜] E)
      (s ∩ Φ ⁻¹' (extChartAt I (Φ v)).source) v := by
    have h := hA.2
    simp only [mfld_simps] at h
    exact h.mono inter_subset_left
  have hz : (extChartAt I (Φ v)).symm (extChartAt I (Φ v) (Φ v)) = Φ v := extChartAt_to_inv (Φ v)
  have hc : ContinuousWithinAt (g ∘ (extChartAt I (Φ v)).symm)
      ((extChartAt I (Φ v) ∘ Φ) '' (s ∩ Φ ⁻¹' (extChartAt I (Φ v)).source))
      ((extChartAt I (Φ v) ∘ Φ) v) := by
    rw [image_extChartAt_comp]
    refine ContinuousWithinAt.comp (t := Φ '' s) (by rwa [Function.comp_apply, hz])
      (continuousAt_extChartAt_symm (Φ v)).continuousWithinAt fun z hz ↦ hz.1
  have h := (hg.comp_extChartAt_symm (Φ v)).hasFDerivWithinAt_image
    ⟨hv, mem_extChartAt_source (Φ v)⟩ hd hc
  exact (hasFDerivWithinAt_congr_set (image_extChartAt_comp_eventuallyEqSet (Φ v))).1 h

/-- **An inverse on an image in a manifold is as regular as the map.** Let `Φ` be `C^n`, `n ≤ ∞`,
on a set `s` with unique derivatives, with values in a manifold and with invertible derivative
within `s` at every point of `s`. A left inverse `g` of `Φ` on `s` which is continuous on `Φ '' s`
is `C^n` there. -/
theorem contMDiffOn_image {n : ℕ∞} [IsManifold I n M] (hg : LeftInvOn g Φ s)
    (hs : UniqueDiffOn 𝕜 s) (hΦ : ContMDiffOn 𝓘(𝕜, V) I n Φ s)
    (hΦ' : ∀ v ∈ s, (mfderivWithin 𝓘(𝕜, V) I Φ s v).IsInvertible)
    (hgc : ContinuousOn g (Φ '' s)) : ContMDiffOn I 𝓘(𝕜, V) n g (Φ '' s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contMDiffOn_zero_iff.2 hgc
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast Order.one_le_iff_ne_zero.2 hn
  have : IsManifold I 1 M := .of_le hn'
  rintro _ ⟨v₀, hv₀, rfl⟩
  -- Read `Φ` in the extended chart `c` at the point, on the part `t` of `s` over its source.
  set c := extChartAt I (Φ v₀)
  set t := s ∩ Φ ⁻¹' c.source with htdef
  obtain ⟨u, hu, hut⟩ := continuousOn_iff'.1 hΦ.continuousOn c.source
    (isOpen_extChartAt_source (Φ v₀))
  have htu : t = s ∩ u := by rw [htdef, inter_comm, hut, inter_comm]
  have ht : UniqueDiffOn 𝕜 t := htu ▸ hs.inter hu
  have hΨ : ContDiffOn 𝕜 n (c ∘ Φ) t := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_extChartAt.comp (hΦ.mono inter_subset_left)
      fun v hv ↦ (extChartAt_source I (Φ v₀)) ▸ hv.2
  have hΨ' : ∀ v ∈ t, (fderivWithin 𝕜 (c ∘ Φ) t v).IsInvertible := fun v hv ↦ by
    obtain ⟨A, hA⟩ := hΦ' v hv.1
    refine isInvertible_fderivWithin_extChartAt_comp (A := A) ?_ (ht v hv) hv.2
    exact (hA ▸ (hΦ.mdifferentiableOn (one_pos.trans_le hn').ne' v hv.1).hasMFDerivWithinAt).mono
      inter_subset_left
  have hgc' : ContinuousOn (g ∘ c.symm) ((c ∘ Φ) '' t) := by
    rw [image_extChartAt_comp]
    exact hgc.comp ((continuousOn_extChartAt_symm (Φ v₀)).mono inter_subset_right)
      fun z hz ↦ hz.1
  refine contMDiffWithinAt_iff.2 ⟨hgc _ (mem_image_of_mem Φ hv₀), ?_⟩
  have h := (hg.comp_extChartAt_symm (Φ v₀)).contDiffOn_image ht hΨ hΨ' hgc' _
    (mem_image_of_mem (c ∘ Φ) ⟨hv₀, mem_extChartAt_source (Φ v₀)⟩)
  exact h.congr_set (image_extChartAt_comp_eventuallyEqSet (Φ v₀))

end Set.LeftInvOn
