/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Twist maps of an open strip

Fix a period `ℓ > 0` and a nonempty open interval `J` of heights, with endpoints
`-∞ ≤ a < b ≤ ∞`. A *twist lift on the open strip* `ℝ × J` is a homeomorphism `F = (F₁, F₂)` of
the strip that commutes with the deck translation `(x, y) ↦ (x + ℓ, y)`, twists positively
(`y ↦ F₁(x, y)` is strictly increasing for every `x`), and preserves the two ends of the strip
uniformly in `x`: `F₂(x, y) → a` as `y → a` and `F₂(x, y) → b` as `y → b`. These replace the
boundary lines of a twist lift of a closed strip. A *monotone twist map* is moreover a `C¹`
diffeomorphism of the strip with `∂F₁/∂y > 0` everywhere (Katok–Hasselblatt, *Introduction to the
Modern Theory of Dynamical Systems*, Section 9.3; Herman, *Sur les courbes invariantes par les
difféomorphismes de l'anneau*, Chapitre I, 1.2, for the derivative form: a diffeomorphism turning
the vertical).

## Main definitions

* `TauCeti.IsOpenStripTwistLift ℓ J F`: `F` is a positive twist lift with period `ℓ` on the open
  strip `ℝ × J`.
* `TauCeti.IsMonotoneTwistMap ℓ J F`: `F` is a monotone twist map of the open strip `ℝ × J`.

## Main results

* `TauCeti.IsOpenStripTwistLift.congr`, `TauCeti.IsMonotoneTwistMap.congr`: both predicates only
  see the values of `F` on the strip, so they pass to every open partial homeomorphism that agrees
  with `F` on its source (`OpenPartialHomeomorph.EqOnSource`, written `F ≈ G`).

## Implementation notes

As for `TauCeti.IsPoincareBirkhoffLift`, a homeomorphism of the strip is an
`OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)` whose source and target are the strip `univ ×ˢ J`, so that
its derivative is Mathlib's `fderiv` on the plane. Since the endpoints of `J` may be infinite, the
convergence at the ends is stated through the heights in `J` themselves: `F₂(x, y) → a` as
`y → a`, uniformly in `x`, says that for every height `c ∈ J` there is a height `d ∈ J` with
`F₂(x, y) < c` whenever `y < d`, for all `x`; for `J` an open interval this is convergence to the
lower end, finite or not. The upper end is symmetric.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, Section 9.3.
* M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau, Vol. 1*,
  Astérisque 103–104, 1983, Chapitre I, 1.2.
-/

public section

open Set Topology

namespace TauCeti

/-- A *positive twist lift* with period `ℓ > 0` on the open strip `ℝ × J`, for `J` a nonempty open
interval: a homeomorphism `F` of the strip (an open partial homeomorphism of the plane with source
and target `univ ×ˢ J`) commuting with the deck translation `(x, y) ↦ (x + ℓ, y)`, with
`y ↦ F₁(x, y)` strictly increasing for every `x`, which preserves both ends of the strip uniformly
in `x`: `F₂(x, y)` tends to the lower end of `J` as `y` does, and to the upper end as `y` does
(Katok–Hasselblatt, Section 9.3). -/
structure IsOpenStripTwistLift (ℓ : ℝ) (J : Set ℝ) (F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    Prop where
  /-- The period is positive. -/
  period_pos : 0 < ℓ
  /-- The interval of heights is nonempty. -/
  nonempty : J.Nonempty
  /-- The interval of heights is open. -/
  isOpen : IsOpen J
  /-- The set of heights is an interval. -/
  ordConnected : J.OrdConnected
  /-- `F` is defined on the whole strip `ℝ × J`. -/
  source_eq : F.source = univ ×ˢ J
  /-- `F` maps the strip `ℝ × J` onto itself. -/
  target_eq : F.target = univ ×ˢ J
  /-- `F` commutes with the deck translation `(x, y) ↦ (x + ℓ, y)`. -/
  apply_add_period : ∀ x, ∀ y ∈ J, F (x + ℓ, y) = F (x, y) + (ℓ, 0)
  /-- Positive twist: the first coordinate of `F` is strictly increasing on every vertical. -/
  strictMonoOn_fst : ∀ x, StrictMonoOn (fun y => (F (x, y)).1) J
  /-- `F` preserves the lower end of the strip, uniformly in `x`. -/
  lower_end : ∀ c ∈ J, ∃ d ∈ J, ∀ x, ∀ y ∈ J, y < d → (F (x, y)).2 < c
  /-- `F` preserves the upper end of the strip, uniformly in `x`. -/
  upper_end : ∀ c ∈ J, ∃ d ∈ J, ∀ x, ∀ y ∈ J, d < y → c < (F (x, y)).2

/-- A *monotone twist map* with period `ℓ` of the open strip `ℝ × J`: a positive twist lift on the
open strip which is a `C¹` diffeomorphism of the strip with `∂F₁/∂y > 0` everywhere, so that it
turns every vertical to the right (Katok–Hasselblatt, Section 9.3; Herman, Chapitre I, 1.2). -/
structure IsMonotoneTwistMap (ℓ : ℝ) (J : Set ℝ) (F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) :
    Prop extends IsOpenStripTwistLift ℓ J F where
  /-- `F` is `C¹` on the strip. -/
  contDiffOn : ContDiffOn ℝ 1 F (univ ×ˢ J)
  /-- The inverse of `F` is `C¹` on the strip. -/
  contDiffOn_symm : ContDiffOn ℝ 1 F.symm (univ ×ˢ J)
  /-- The derivative `∂F₁/∂y` is positive on the strip. -/
  fderiv_fst_pos : ∀ p ∈ univ ×ˢ J, 0 < (fderiv ℝ F p (0, 1)).1

/-- The strip `ℝ × J` of a twist lift on the open strip is open. -/
theorem IsOpenStripTwistLift.isOpen_strip {ℓ : ℝ} {J : Set ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsOpenStripTwistLift ℓ J F) :
    IsOpen (univ ×ˢ J : Set (ℝ × ℝ)) :=
  isOpen_univ.prod hF.isOpen

/-- A twist lift on the open strip maps the strip `ℝ × J` into itself. -/
theorem IsOpenStripTwistLift.mapsTo {ℓ : ℝ} {J : Set ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsOpenStripTwistLift ℓ J F) :
    MapsTo F (univ ×ˢ J) (univ ×ˢ J) :=
  by simpa only [hF.source_eq, hF.target_eq] using F.mapsTo

/-- The inverse of a twist lift on the open strip maps the strip `ℝ × J` into itself. -/
theorem IsOpenStripTwistLift.mapsTo_symm {ℓ : ℝ} {J : Set ℝ}
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hF : IsOpenStripTwistLift ℓ J F) :
    MapsTo F.symm (univ ×ˢ J) (univ ×ˢ J) :=
  by simpa only [hF.source_eq, hF.target_eq] using F.mapsTo_symm

section Basic

variable {ℓ : ℝ} {J : Set ℝ} {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

namespace IsOpenStripTwistLift

variable (hF : IsOpenStripTwistLift ℓ J F)
include hF

/-- The inverse of a twist lift on the open strip commutes with the deck translation. -/
theorem symm_apply_add_period (x : ℝ) {y : ℝ} (hy : y ∈ J) :
    F.symm (x + ℓ, y) = F.symm (x, y) + (ℓ, 0) := by
  have hq := hF.mapsTo_symm (mk_mem_prod (mem_univ x) hy)
  have hs (z : ℝ) : (z, y) ∈ F.target := hF.target_eq ▸ mk_mem_prod (mem_univ z) hy
  have hq' : F.symm (x, y) + (ℓ, 0) ∈ F.source := by
    rw [hF.source_eq]
    exact ⟨mem_univ _, by simpa using hq.2⟩
  refine F.injOn (F.map_target (hs _)) hq' ?_
  have h := hF.apply_add_period (F.symm (x, y)).1 _ hq.2
  rw [Prod.mk.eta, F.right_inv (hs x)] at h
  rw [F.right_inv (hs _), show F.symm (x, y) + (ℓ, 0) = ((F.symm (x, y)).1 + ℓ, (F.symm (x, y)).2)
    from Prod.ext rfl (add_zero _), h]
  simp

/-- `F` is continuous on the strip. -/
theorem continuousOn : ContinuousOn F (univ ×ˢ J) := hF.source_eq ▸ F.continuousOn

/-- A twist lift on the open strip is injective on the strip. -/
theorem injOn : InjOn F (univ ×ˢ J) := hF.source_eq ▸ F.injOn

end IsOpenStripTwistLift

namespace IsMonotoneTwistMap

variable (hF : IsMonotoneTwistMap ℓ J F)
include hF

/-- A monotone twist map is differentiable at the points of the strip. -/
theorem differentiableAt {p : ℝ × ℝ} (hp : p ∈ (univ ×ˢ J : Set (ℝ × ℝ))) :
    DifferentiableAt ℝ F p :=
  (hF.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hF.isOpen_strip.mem_nhds hp)

/-- The inverse of a monotone twist map is differentiable at the points of the strip. -/
theorem differentiableAt_symm {p : ℝ × ℝ} (hp : p ∈ (univ ×ˢ J : Set (ℝ × ℝ))) :
    DifferentiableAt ℝ F.symm p :=
  (hF.contDiffOn_symm.differentiableOn one_ne_zero).differentiableAt (hF.isOpen_strip.mem_nhds hp)

/-- The images of the verticals under the inverse of a monotone twist map are nowhere vertical. -/
theorem fderiv_symm_fst_ne_zero {p : ℝ × ℝ} (hp : p ∈ (univ ×ˢ J : Set (ℝ × ℝ))) :
    (fderiv ℝ F.symm p (0, 1)).1 ≠ 0 := by
  intro h0
  have hq := hF.mapsTo_symm hp
  have hinv : F ∘ F.symm =ᶠ[𝓝 p] id := F.eventually_right_inverse (hF.target_eq ▸ hp)
  have hid : (fderiv ℝ F (F.symm p)).comp (fderiv ℝ F.symm p) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp p (hF.differentiableAt hq) (hF.differentiableAt_symm hp), hinv.fderiv_eq,
      fderiv_id]
  have h1 := congrArg (fun L ↦ L (0, 1)) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  set v := fderiv ℝ F.symm p (0, 1)
  have hv : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [h0]) (by simp)
  rw [hv, map_smul] at h1
  have h2 : v.2 * (fderiv ℝ F (F.symm p) (0, 1)).1 = 0 := congrArg Prod.fst h1
  have h3 : v.2 * (fderiv ℝ F (F.symm p) (0, 1)).2 = 1 := congrArg Prod.snd h1
  rcases mul_eq_zero.1 h2 with h2 | h2
  · simp [h2] at h3
  · exact (hF.fderiv_fst_pos _ hq).ne' h2

end IsMonotoneTwistMap

end Basic

section Congr

variable {ℓ : ℝ} {J : Set ℝ} {F G : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

namespace IsOpenStripTwistLift

/-- **Twist lifts of the open strip only see the strip.** An open partial homeomorphism that agrees
with a twist lift `F` of the open strip `ℝ × J` on its source, the strip, is again a twist lift of
the open strip. -/
theorem congr (hF : IsOpenStripTwistLift ℓ J F) (h : F ≈ G) : IsOpenStripTwistLift ℓ J G := by
  have he : ∀ x, ∀ y ∈ J, G (x, y) = F (x, y) := fun x y hy =>
    (h.eqOn (by simpa [hF.source_eq] using hy)).symm
  refine
    { period_pos := hF.period_pos
      nonempty := hF.nonempty
      isOpen := hF.isOpen
      ordConnected := hF.ordConnected
      source_eq := h.source_eq ▸ hF.source_eq
      target_eq := h.target_eq ▸ hF.target_eq
      apply_add_period := fun x y hy => by
        rw [he _ _ hy, he _ _ hy, hF.apply_add_period x y hy]
      strictMonoOn_fst := fun x => (hF.strictMonoOn_fst x).congr fun y hy => by rw [he x y hy]
      lower_end := fun c hc => ?_
      upper_end := fun c hc => ?_ }
  · obtain ⟨d, hd, hlt⟩ := hF.lower_end c hc
    exact ⟨d, hd, fun x y hy hyd => he x y hy ▸ hlt x y hy hyd⟩
  · obtain ⟨d, hd, hlt⟩ := hF.upper_end c hc
    exact ⟨d, hd, fun x y hy hyd => he x y hy ▸ hlt x y hy hyd⟩

end IsOpenStripTwistLift

namespace IsMonotoneTwistMap

/-- **Monotone twist maps only see the strip.** An open partial homeomorphism that agrees with a
monotone twist map `F` of the open strip `ℝ × J` on its source, the strip, is again a monotone twist
map of the open strip. -/
theorem congr (hF : IsMonotoneTwistMap ℓ J F) (h : F ≈ G) : IsMonotoneTwistMap ℓ J G where
  toIsOpenStripTwistLift := hF.toIsOpenStripTwistLift.congr h
  contDiffOn := hF.contDiffOn.congr fun p hp => (h.eqOn (hF.source_eq ▸ hp)).symm
  contDiffOn_symm := hF.contDiffOn_symm.congr fun p hp =>
    (h.symm'.eqOn (by simpa [hF.target_eq] using hp)).symm
  fderiv_fst_pos p hp := by
    have hev : G =ᶠ[nhds p] F := by
      filter_upwards [hF.isOpen_strip.mem_nhds hp] with q hq
      exact (h.eqOn (hF.source_eq ▸ hq)).symm
    rw [hev.fderiv_eq]
    exact hF.fderiv_fst_pos p hp

end IsMonotoneTwistMap

end Congr

end TauCeti
