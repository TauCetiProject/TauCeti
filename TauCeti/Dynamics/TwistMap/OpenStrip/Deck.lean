/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
public import TauCeti.Topology.Instances.AddCircle.Annulus
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Deck translations of twist maps of the open strip

Let `F` be a twist lift with period `ℓ` of the open strip `ℝ × J`
(`TauCeti.IsOpenStripTwistLift`). This file records two ways of producing new twist lifts of the
open strip from `F`.

* `TauCeti.IsOpenStripTwistLift.congr`, `TauCeti.IsMonotoneTwistMap.congr`: both predicates only
  see the values of `F` on the strip, so they pass to every open partial homeomorphism that agrees
  with `F` on its source (`OpenPartialHomeomorph.EqOnSource`, written `F ≈ G`).
* `TauCeti.IsOpenStripTwistLift.transHomeomorph_stripDeck`,
  `TauCeti.IsMonotoneTwistMap.transHomeomorph_stripDeck`: composing `F` with a deck translation
  `τ_ℓ^m(x, y) = (x + m ℓ, y)` (`TauCeti.stripDeck`) keeps the twist property, and keeps a monotone
  twist map monotone, since the translation only moves the first coordinate by a constant
  (Katok–Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Section 9.2, for
  twist maps of the annulus; for the closed strip this is `TauCeti.IsTwistLift.trans_stripDeck`).
-/

public section

open Set

namespace TauCeti

variable {ℓ : ℝ} {J : Set ℝ} {F G : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-! ### Agreement on the strip -/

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

/-! ### Deck translations -/

/-- After a deck translation `τ_ℓ^m`, an open partial homeomorphism `F` of the plane is
`p ↦ F(p) + (m ℓ, 0)`. -/
theorem coe_transHomeomorph_stripDeck (m : ℤ) :
    ⇑(F.transHomeomorph (stripDeck ℓ m ℝ)) = fun p => F p + ((m : ℝ) * ℓ, 0) := by
  ext p <;> simp

namespace IsOpenStripTwistLift

/-- **Deck translations keep a twist lift of the open strip.** If `F` is a positive twist lift with
period `ℓ` of the open strip `ℝ × J`, so is its composite `τ_ℓ^m ∘ F` with the deck translation
`τ_ℓ^m(x, y) = (x + m ℓ, y)`, for every `m ∈ ℤ`. -/
theorem transHomeomorph_stripDeck (hF : IsOpenStripTwistLift ℓ J F) (m : ℤ) :
    IsOpenStripTwistLift ℓ J (F.transHomeomorph (stripDeck ℓ m ℝ)) where
  period_pos := hF.period_pos
  nonempty := hF.nonempty
  isOpen := hF.isOpen
  ordConnected := hF.ordConnected
  source_eq := by simpa using hF.source_eq
  target_eq := by
    ext p
    simp [hF.target_eq]
  apply_add_period x y hy := by
    simp only [coe_transHomeomorph_stripDeck, hF.apply_add_period x y hy]
    abel
  strictMonoOn_fst x := by
    simpa using (hF.strictMonoOn_fst x).add_const ((m : ℝ) * ℓ)
  lower_end c hc := by simpa using hF.lower_end c hc
  upper_end c hc := by simpa using hF.upper_end c hc

end IsOpenStripTwistLift

namespace IsMonotoneTwistMap

/-- **Deck translations keep a monotone twist map.** If `F` is a monotone twist map with period `ℓ`
of the open strip `ℝ × J`, so is its composite `τ_ℓ^m ∘ F` with the deck translation
`τ_ℓ^m(x, y) = (x + m ℓ, y)`, for every `m ∈ ℤ`: the translation has derivative the identity. -/
theorem transHomeomorph_stripDeck (hF : IsMonotoneTwistMap ℓ J F) (m : ℤ) :
    IsMonotoneTwistMap ℓ J (F.transHomeomorph (stripDeck ℓ m ℝ)) where
  toIsOpenStripTwistLift := hF.toIsOpenStripTwistLift.transHomeomorph_stripDeck m
  contDiffOn := by
    rw [coe_transHomeomorph_stripDeck]
    exact hF.contDiffOn.add contDiffOn_const
  contDiffOn_symm := by
    have hd : ContDiff ℝ 1 fun p : ℝ × ℝ => (p.1 - (m : ℝ) * ℓ, p.2) := by fun_prop
    refine (hF.contDiffOn_symm.comp hd.contDiffOn fun p hp => ?_).congr fun p _ => ?_
    · simpa using hp
    · simp
  fderiv_fst_pos p hp := by
    rw [coe_transHomeomorph_stripDeck, fderiv_add_const]
    exact hF.fderiv_fst_pos p hp

end IsMonotoneTwistMap

end TauCeti
