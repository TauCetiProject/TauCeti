/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.InfimalConvolution

/-!
# The Legendre transform in the Newton polygon convention

The Legendre transform used for Newton polygons is `infLegendre P r = inf_x (P x + r x)` for
`P : ℝ → EReal`, that is `-P⋆(-r)` for the Legendre–Fenchel conjugate `P⋆` of the multiplication
pairing on `ℝ`. A source slope `r` is minus the geometric derivative, so the transform of a
decreasing function is read at `r ≥ 0`. For a lower-semicontinuous `P` with convex epigraph that
never takes the value `⊥`, the Fenchel–Moreau theorem recovers `P` as
`P x = ⨆ r, (infLegendre P r - r x)`.

When neither `P` nor `Q` is identically `⊤`, the transform turns the infimal convolution
`TauCeti.infConv P Q` into the sum of the transforms. This is how Newton polygons behave under
multiplication: the Legendre transforms of the factors add, and the slopes of the product are
those of the factors put together. The infimal convolution of two polygons need not be lower
semicontinuous, and the function recovered from the summed transform is its closure, the greatest
lower-semicontinuous convex minorant.

## Main definitions

* `TauCeti.infLegendre P r`: the transform `inf_x (P x + r x)` of `P : ℝ → EReal`.

## Main results

* `TauCeti.infLegendre_eq_neg_fenchelConjugate`: `infLegendre P r = -P⋆(-r)`.
* `TauCeti.iSup_infLegendre_sub`: Legendre biduality for lower-semicontinuous `P` with convex
  epigraph that never takes the value `⊥`.
* `TauCeti.infLegendre_eq_bot_of_neg`: the transform of a decreasing function that is not
  identically `⊤` is `⊥` at negative source slopes.
* `TauCeti.isGreatest_of_infLegendre_eq`: a lower-semicontinuous convex function that never takes
  the value `⊥` and has the same transform as `P` is the greatest such function below `P`.
* `TauCeti.infLegendre_infConv`: the transform of an infimal convolution is the sum of the
  transforms, when neither function is identically `⊤`.
* `TauCeti.isGreatest_of_infLegendre_eq_add`: a lower-semicontinuous convex function that never
  takes the value `⊥` and whose transform is the sum of the transforms of `P` and `Q` is the
  closure of `infConv P Q`.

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
    ⟨ℓ 1, fun x => by simpa using (ℓ.map_smul x 1).symm⟩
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

/-- The transform is monotone. -/
theorem monotone_infLegendre : Monotone infLegendre :=
  fun _ _ h _ => iInf_mono fun x => add_le_add (h x) le_rfl

/-- The transform of a function that takes the value `⊥` somewhere is identically `⊥`. -/
theorem infLegendre_eq_bot_of_eq_bot {x : ℝ} (hx : P x = ⊥) (r : ℝ) : infLegendre P r = ⊥ :=
  le_bot_iff.1 <| (infLegendre_le P r x).trans_eq (by rw [hx, EReal.bot_add])

/-- **The closure from the transform.** A lower-semicontinuous function `R` with convex epigraph,
never `⊥`, with the same transform as `P`, is the greatest such function lying below `P`. -/
theorem isGreatest_of_infLegendre_eq {R : ℝ → EReal} (hR : Convex ℝ {p : ℝ × ℝ | R p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous R) (hbot : ∀ x, R x ≠ ⊥) (h : infLegendre R = infLegendre P) :
    IsGreatest {S : ℝ → EReal | Convex ℝ {p : ℝ × ℝ | S p.1 ≤ p.2} ∧ LowerSemicontinuous S ∧
      (∀ x, S x ≠ ⊥) ∧ S ≤ P} R := by
  refine ⟨⟨hR, hlsc, hbot, fun x => ?_⟩, fun S ⟨hS, hSlsc, hSbot, hSP⟩ x => ?_⟩
  · rw [← iSup_infLegendre_sub hR hlsc hbot x, h]
    exact iSup_le fun r => EReal.sub_le_of_le_add (infLegendre_le P r x)
  · rw [← iSup_infLegendre_sub hS hSlsc hSbot x, ← iSup_infLegendre_sub hR hlsc hbot x, h]
    exact iSup_mono fun r => EReal.sub_le_sub (monotone_infLegendre hSP r) le_rfl

/-- **The transform of an infimal convolution** is the sum of the transforms, provided neither
function is identically `⊤`. Without this proviso it fails: for `P = ⊤` and `Q x = -x` the left
side is `⊤` and the right side is `⊥` at `r = 0`. -/
theorem infLegendre_infConv {Q : ℝ → EReal} (hP : ∃ x, P x ≠ ⊤) (hQ : ∃ x, Q x ≠ ⊤) (r : ℝ) :
    infLegendre (infConv P Q) r = infLegendre P r + infLegendre Q r := by
  obtain ⟨x, hx⟩ := hP
  obtain ⟨y, hy⟩ := hQ
  -- A value `⊥` of either function makes both sides `⊥`.
  by_cases hPb : ∃ z, P z = ⊥
  · obtain ⟨z, hz⟩ := hPb
    rw [infLegendre_eq_bot_of_eq_bot hz, EReal.bot_add,
      infLegendre_eq_bot_of_eq_bot (infConv_eq_bot_of_eq_bot hz Q 0)]
  by_cases hQb : ∃ z, Q z = ⊥
  · obtain ⟨z, hz⟩ := hQb
    rw [infLegendre_eq_bot_of_eq_bot hz, EReal.add_bot, infConv_comm,
      infLegendre_eq_bot_of_eq_bot (infConv_eq_bot_of_eq_bot hz P 0)]
  push Not at hPb hQb
  rw [infLegendre_eq_neg_fenchelConjugate, fenchelConjugate_infConv _ hPb hQb, Pi.add_apply,
    EReal.neg_add (.inl (fenchelConjugate_ne_bot _ hx _)) (.inr (fenchelConjugate_ne_bot _ hy _)),
    sub_eq_add_neg, ← infLegendre_eq_neg_fenchelConjugate, ← infLegendre_eq_neg_fenchelConjugate]

/-- **The closed infimal convolution.** If `P` and `Q` are not identically `⊤`, a
lower-semicontinuous function `R` with convex epigraph, never `⊥`, whose transform is the sum of
the transforms of `P` and `Q`, is the greatest such function below `infConv P Q`. -/
theorem isGreatest_of_infLegendre_eq_add {Q R : ℝ → EReal}
    (hR : Convex ℝ {p : ℝ × ℝ | R p.1 ≤ p.2}) (hlsc : LowerSemicontinuous R) (hbot : ∀ x, R x ≠ ⊥)
    (hP : ∃ x, P x ≠ ⊤) (hQ : ∃ x, Q x ≠ ⊤)
    (h : ∀ r, infLegendre R r = infLegendre P r + infLegendre Q r) :
    IsGreatest {S : ℝ → EReal | Convex ℝ {p : ℝ × ℝ | S p.1 ≤ p.2} ∧ LowerSemicontinuous S ∧
      (∀ x, S x ≠ ⊥) ∧ S ≤ infConv P Q} R :=
  isGreatest_of_infLegendre_eq hR hlsc hbot
    (funext fun r => (h r).trans (infLegendre_infConv hP hQ r).symm)

end TauCeti
