/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Analysis.Calculus.ContDiff.InverseOperator

/-!
# Regularity of an inverse on the image of a set

Let `f` be a `C^n` map on a set `s` with unique derivatives, for instance a convex body or a closed
simplex, whose derivative within `s` is invertible at every point of `s`, and let `g` be a left
inverse of `f` on `s` which is continuous on `f '' s`. Then `g` is `C^n` on `f '' s`, its derivative
there being the inverse of that of `f`. Neither `s` nor `f '' s` needs to be open, so the inverse
function theorem does not apply at the points of `f '' s` which are not interior. For open sets this
is Mathlib's `OpenPartialHomeomorph.contDiffAt_symm`.

The continuity of `g` cannot be omitted: at a boundary point of `s` the image of `s` may accumulate
at a value of `f` from elsewhere. That the image `f '' s` again has unique derivatives is Mathlib's
`UniqueDiffOn.image`.

## Main results

* `Set.LeftInvOn.hasFDerivWithinAt_image`: the derivative of the inverse within the image.
* `Set.LeftInvOn.contDiffOn_image`: the inverse is `C^n` on the image.
-/

public section

open Set Filter
open scoped Topology ContDiff

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → F} {g : F → E} {s : Set E}

namespace Set.LeftInvOn

/-- **The derivative of an inverse on an image.** If `g` is a left inverse of `f` on `s`, continuous
within `f '' s` at `f x`, and `f` has the invertible derivative `f'` within `s` at `x ∈ s`, then `g`
has the derivative `f'⁻¹` within `f '' s` at `f x`. -/
theorem hasFDerivWithinAt_image (hgf : LeftInvOn g f s) {x : E} (hx : x ∈ s) {f' : E ≃L[𝕜] F}
    (hf : HasFDerivWithinAt f (f' : E →L[𝕜] F) s x) (hg : ContinuousWithinAt g (f '' s) (f x)) :
    HasFDerivWithinAt g (f'.symm : F →L[𝕜] E) (f '' s) (f x) := by
  have hmaps : MapsTo g (f '' s) s := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [hgf hy]
  refine HasFDerivWithinAt.of_local_left_inverse (t := s) (hg.tendsto_nhdsWithin hmaps)
    (by rwa [hgf hx]) (mem_image_of_mem f hx) (eventually_mem_nhdsWithin.mono ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [hgf hy]

/-- **An inverse on an image is as regular as the map.** Let `f` be `C^n` on a set `s` with unique
derivatives, with invertible derivative within `s` at every point of `s`. A left inverse `g` of `f`
on `s` which is continuous on `f '' s` is `C^n` there. -/
theorem contDiffOn_image {n : ℕ∞} (hgf : LeftInvOn g f s)
    (hs : UniqueDiffOn 𝕜 s) (hf : ContDiffOn 𝕜 n f s)
    (hf' : ∀ x ∈ s, (fderivWithin 𝕜 f s x).IsInvertible) (hg : ContinuousOn g (f '' s)) :
    ContDiffOn 𝕜 n g (f '' s) := by
  have hmaps : MapsTo g (f '' s) s := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [hgf hy]
  -- It is enough to treat finite orders, by induction.
  suffices h : ∀ m : ℕ, ContDiffOn 𝕜 m f s → ContDiffOn 𝕜 m g (f '' s) from
    contDiffOn_iff_forall_nat_le.2 fun m hm ↦ h m (hf.of_le (mod_cast hm))
  intro m
  induction m with
  | zero => exact fun _ ↦ contDiffOn_zero.2 hg
  | succ m ih =>
    intro hfm
    have hfd : DifferentiableOn 𝕜 f s := hfm.differentiableOn (by simp)
    have himg : UniqueDiffOn 𝕜 (f '' s) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨e, he⟩ := hf' x hx
      exact (hfd x hx).hasFDerivWithinAt.uniqueDiffWithinAt (hs x hx)
        (he ▸ e.surjective.denseRange)
    have hd : ∀ y ∈ f '' s, HasFDerivWithinAt g
        (fderivWithin 𝕜 f s (g y)).inverse (f '' s) y := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨e, he⟩ := hf' x hx
      rw [hgf hx, ← he, ContinuousLinearMap.inverse_equiv]
      exact hgf.hasFDerivWithinAt_image hx (he ▸ (hfd x hx).hasFDerivWithinAt)
        (hg _ (mem_image_of_mem f hx))
    push_cast at hfm ⊢
    refine (contDiffOn_succ_iff_fderivWithin himg).2
      ⟨fun y hy ↦ (hd y hy).differentiableWithinAt, by simp, ?_⟩
    have hfm' := ((contDiffOn_succ_iff_fderivWithin hs).1 hfm).2.2
    refine ContDiffOn.congr ?_ fun y hy ↦ (hd y hy).fderivWithin (himg y hy)
    exact (ContinuousLinearMap.contDiffOn_inverse (n := m)).comp
      (hfm'.comp (ih (hfm.of_le (mod_cast m.le_succ))) hmaps) fun y hy ↦ hf' _ (hmaps hy)

end Set.LeftInvOn
