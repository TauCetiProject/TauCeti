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

Let `Φ` be a `C^n` map, `1 ≤ n ≤ ∞`, from a set `s` with unique derivatives in a complete normed
space, for instance a convex body, into a manifold `M`, whose derivative within `s` is invertible at
every point of `s`. Then a left inverse `g` of `Φ` on `s` which is continuous on `Φ '' s` is `C^n`
on `Φ '' s`, and its derivative there is the inverse of that of `Φ`. The set `Φ '' s` need not be
open, so this gives the regularity of the inverse up to the boundary of a parametrized closed piece
of `M`. It is the manifold form of `Set.LeftInvOn.contDiffOn_image`, to which it reduces in an
extended chart of `M`; the manifold may have boundary or corners.

## Main results

* `Set.LeftInvOn.contMDiffOn_image`: the inverse is `C^n` on the image.
* `Set.LeftInvOn.hasMFDerivWithinAt_image`: the derivative of the inverse within the image.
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

namespace Set.LeftInvOn

/-- **An inverse on an image in a manifold is as regular as the map.** Let `Φ` be `C^n`,
`1 ≤ n ≤ ∞`, on a set `s` with unique derivatives, with values in a manifold and with invertible
derivative within `s` at every point of `s`. A left inverse `g` of `Φ` on `s` which is continuous on
`Φ '' s` is `C^n` there. -/
theorem contMDiffOn_image [CompleteSpace V] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n)
    (hg : LeftInvOn g Φ s) (hs : UniqueDiffOn 𝕜 s) (hΦ : ContMDiffOn 𝓘(𝕜, V) I n Φ s)
    (hΦ' : ∀ v ∈ s, (mfderivWithin 𝓘(𝕜, V) I Φ s v).IsInvertible)
    (hgc : ContinuousOn g (Φ '' s)) : ContMDiffOn I 𝓘(𝕜, V) n g (Φ '' s) := by
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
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
  -- In the chart, `g` is a left inverse of `Φ`, and the image of `t` is the chart image of
  -- `Φ '' s`.
  have hgΨ : LeftInvOn (g ∘ c.symm) (c ∘ Φ) t := fun v hv ↦ by
    simp only [Function.comp_apply, c.left_inv hv.2, hg hv.1]
  have himg : (c ∘ Φ) '' t = c.symm ⁻¹' (Φ '' s) ∩ c.target := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv.1, (c.left_inv hv.2).symm⟩, c.map_source hv.2⟩
    · rintro ⟨⟨v, hv, hvz⟩, hz⟩
      exact ⟨v, ⟨hv, by rw [mem_preimage, hvz]; exact c.map_target hz⟩, by
        rw [Function.comp_apply, hvz, c.right_inv hz]⟩
  have hgc' : ContinuousOn (g ∘ c.symm) ((c ∘ Φ) '' t) := by
    rw [himg]
    exact hgc.comp ((continuousOn_extChartAt_symm (Φ v₀)).mono inter_subset_right)
      fun z hz ↦ hz.1
  have hmain := hgΨ.contDiffOn_image ht hΨ hΨ' hgc'
  refine contMDiffWithinAt_iff.2 ⟨hgc _ (mem_image_of_mem Φ hv₀), ?_⟩
  have hz₀ : c (Φ v₀) ∈ (c ∘ Φ) '' t :=
    mem_image_of_mem (c ∘ Φ) ⟨hv₀, mem_extChartAt_source (Φ v₀)⟩
  have h := hmain _ hz₀
  rw [himg] at h
  refine (h.congr_set ?_).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) rfl
  rw [← nhdsWithin_eq_iff_eventuallyEqSet, nhdsWithin_inter, nhdsWithin_inter,
    nhdsWithin_extChartAt_target_eq]

/-- **The derivative of an inverse on an image in a manifold.** In the situation of
`Set.LeftInvOn.contMDiffOn_image`, if `Φ` has the invertible derivative `Φ'` within `s` at `v ∈ s`,
then `g` has the derivative `Φ'⁻¹` within `Φ '' s` at `Φ v`. -/
theorem hasMFDerivWithinAt_image [CompleteSpace V] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n)
    (hg : LeftInvOn g Φ s) (hs : UniqueDiffOn 𝕜 s) (hΦ : ContMDiffOn 𝓘(𝕜, V) I n Φ s)
    (hΦ' : ∀ v ∈ s, (mfderivWithin 𝓘(𝕜, V) I Φ s v).IsInvertible)
    (hgc : ContinuousOn g (Φ '' s)) {v : V} (hv : v ∈ s) {A : V ≃L[𝕜] TangentSpace I (Φ v)}
    (hA : HasMFDerivWithinAt 𝓘(𝕜, V) I Φ s v (A : V →L[𝕜] TangentSpace I (Φ v))) :
    HasMFDerivWithinAt I 𝓘(𝕜, V) g (Φ '' s) (Φ v) (A.symm : TangentSpace I (Φ v) →L[𝕜] V) := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by
    rintro h
    simp_all
  have hB := ((hg.contMDiffOn_image hn hs hΦ hΦ' hgc).mdifferentiableOn hn' _
    (mem_image_of_mem Φ hv)).hasMFDerivWithinAt
  -- The composite `g ∘ Φ` is the identity on `s`, which determines the derivative of `g`.
  let e : V ≃L[𝕜] E := A
  let L : E →L[𝕜] V := mfderivWithin I 𝓘(𝕜, V) g (Φ '' s) (Φ v)
  have hcomp : HasFDerivWithinAt (g ∘ Φ) (L ∘L (e : V →L[𝕜] E)) s v :=
    (hB.comp v hA (subset_preimage_image Φ s)).hasFDerivWithinAt
  have hid : HasFDerivWithinAt (g ∘ Φ) (ContinuousLinearMap.id 𝕜 V) s v :=
    (hasFDerivWithinAt_id v s).congr (fun w hw ↦ hg hw) (hg hv)
  have hL : L = e.symm := ContinuousLinearMap.ext fun w ↦ by
    simpa using DFunLike.congr_fun ((hs v hv).eq hcomp hid) (e.symm w)
  exact hL ▸ hB

end Set.LeftInvOn
