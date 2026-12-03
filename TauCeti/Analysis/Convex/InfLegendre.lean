/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# The Legendre transform in the Newton polygon convention

The Legendre transform used for Newton polygons is `infLegendre P r = inf_x (P x + r x)` for
`P : ℝ → EReal`, that is `-P⋆(-r)` for the Legendre–Fenchel conjugate `P⋆` of the multiplication
pairing on `ℝ`. A source slope `r` is minus the geometric derivative, so the transform of a
decreasing function is read at `r ≥ 0`. For a lower-semicontinuous `P` with convex epigraph that
never takes the value `⊥`, the Fenchel–Moreau theorem recovers `P` as
`P x = ⨆ r, (infLegendre P r - r x)`.

## Main definitions

* `TauCeti.infLegendre P r`: the transform `inf_x (P x + r x)` of `P : ℝ → EReal`.

## Main results

* `TauCeti.infLegendre_eq_neg_fenchelConjugate`: `infLegendre P r = -P⋆(-r)`.
* `TauCeti.iSup_infLegendre_sub`: Legendre biduality for lower-semicontinuous `P` with convex
  epigraph that never takes the value `⊥`.
* `TauCeti.infLegendre_eq_bot_of_neg`: the transform of a decreasing function that is not
  identically `⊤` is `⊥` at negative source slopes.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), Chapter 1, for the Legendre transform of Newton polygons
  (§§1.5.1–1.5.2 of the authors' copy of 16 April 2017).
-/

public section

namespace TauCeti

variable {P : ℝ → EReal}

/-- The Legendre transform `inf_x (P x + r x)` of `P : ℝ → EReal`, in the sign convention of
Newton polygons: a source slope `r` is minus the geometric derivative. -/
noncomputable def infLegendre (P : ℝ → EReal) (r : ℝ) : EReal :=
  ⨅ x : ℝ, P x + ((r * x : ℝ) : EReal)

theorem infLegendre_def (P : ℝ → EReal) (r : ℝ) :
    infLegendre P r = ⨅ x : ℝ, P x + ((r * x : ℝ) : EReal) := (rfl)

/-- The transform at `r` lies below `P x + r x` at every `x`. -/
theorem infLegendre_le (P : ℝ → EReal) (r x : ℝ) :
    infLegendre P r ≤ P x + ((r * x : ℝ) : EReal) :=
  iInf_le _ x

/-- A lower bound of the transform at `r` is a lower bound of `P x + r x` at every `x`. -/
theorem le_infLegendre_iff {r : ℝ} {t : EReal} :
    t ≤ infLegendre P r ↔ ∀ x, t ≤ P x + ((r * x : ℝ) : EReal) :=
  le_iInf_iff

/-- The transform is the negated Legendre–Fenchel conjugate for the multiplication pairing,
read at `-r`. -/
theorem infLegendre_eq_neg_fenchelConjugate (P : ℝ → EReal) (r : ℝ) :
    infLegendre P r = -fenchelConjugate (LinearMap.mul ℝ ℝ) P (-r) := by
  have key (x : ℝ) : -(((LinearMap.mul ℝ ℝ x (-r) : ℝ) : EReal) - P x) =
      P x + ((r * x : ℝ) : EReal) := by
    rw [EReal.neg_coe_sub]
    simp [sub_eq_add_neg, mul_comm]
  rw [fenchelConjugate_apply]
  refine le_antisymm (EReal.le_neg.1 (iSup_le fun x => ?_)) (le_iInf fun x => ?_)
  · rw [EReal.le_neg, key]
    exact infLegendre_le P r x
  · rw [← key, EReal.neg_le_neg_iff]
    exact le_iSup (fun x => ((LinearMap.mul ℝ ℝ x (-r) : ℝ) : EReal) - P x) x

/-- **Legendre biduality.** A lower-semicontinuous function `P : ℝ → EReal` with convex epigraph
that never takes the value `⊥` is recovered from its transform. This is the Fenchel–Moreau
theorem `fenchelConjugate_flip_fenchelConjugate_eq` for the multiplication pairing on `ℝ`. -/
theorem iSup_infLegendre_sub (hP : Convex ℝ {p : ℝ × ℝ | P p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous P) (hbot : ∀ x, P x ≠ ⊥) (x : ℝ) :
    ⨆ r : ℝ, (infLegendre P r - ((r * x : ℝ) : EReal)) = P x := by
  have hB (ℓ : ℝ →L[ℝ] ℝ) : ∃ y, ∀ x, LinearMap.mul ℝ ℝ x y = ℓ x :=
    ⟨ℓ 1, fun x => by rw [LinearMap.mul_apply', ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]⟩
  conv_rhs => rw [← fenchelConjugate_flip_fenchelConjugate_eq hB hP hlsc hbot]
  rw [fenchelConjugate_apply, ← (Equiv.neg ℝ).iSup_comp]
  refine iSup_congr fun r => ?_
  simp [infLegendre_eq_neg_fenchelConjugate, sub_eq_add_neg, add_comm, mul_comm]

/-- The transform of a decreasing function that is not identically `⊤` is `⊥` at every negative
source slope. -/
theorem infLegendre_eq_bot_of_neg (hP : Antitone P) {x₀ : ℝ} (hx₀ : P x₀ ≠ ⊤) {r : ℝ}
    (hr : r < 0) : infLegendre P r = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun t => ?_
  -- Bound `P x₀` by a real `v` and go far enough to the right.
  obtain ⟨v, hv⟩ : ∃ v : ℝ, P x₀ ≤ v := ⟨(P x₀).toReal, EReal.le_coe_toReal hx₀⟩
  set y := max x₀ ((t - 1 - v) / r)
  have hy : r * y ≤ t - 1 - v := by
    calc r * y ≤ r * ((t - 1 - v) / r) :=
          mul_le_mul_of_nonpos_left (le_max_right _ _) hr.le
      _ = t - 1 - v := mul_div_cancel₀ _ hr.ne
  calc infLegendre P r ≤ P y + ((r * y : ℝ) : EReal) := infLegendre_le P r y
    _ ≤ (v : EReal) + ((r * y : ℝ) : EReal) :=
        add_le_add ((hP (le_max_left _ _)).trans hv) le_rfl
    _ < t := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith

end TauCeti
