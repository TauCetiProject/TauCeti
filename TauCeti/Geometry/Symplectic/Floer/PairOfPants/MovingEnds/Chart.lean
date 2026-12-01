/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart

/-!
# The end charts of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`. In real coordinates its ends are charted by
`realChart (z ↦ c i + a i φ₀(z))` for the input end `i` and by the positive end chart `φ'_∞` of the
output end. This file records how these charts sit relative to the centers and to the truncation
`Σ_T` (`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`).

Both kinds of chart are the positive end chart `φ'_q` of a puncture `q` of the pair of pants,
followed by an affine map `A(w) = c + a w` of the domain: `q = 0` with `A(w) = c i + a i w` for the
input end `i` (`TauCeti.Floer.realChart_add_mul_positiveEndChart_zero`), and `q = ∞` with
`A = id` for the output end. The part `s > T` of the end of `q` is the open set
`TauCeti.Floer.endRegion q T` of points off the center of `q` whose positive longitudinal
coordinate exceeds `T`; it contains the image of `(T, ∞) × ℝ` under `φ'_q`. Far enough out, the
end read through `A` avoids any given finite set of points
(`TauCeti.Floer.exists_forall_realChart_add_mul_positiveEndChart_notMem`), such as the centers of
the other ends and the bubbling points of a limit of Floer solutions.

## Main definitions

* `TauCeti.Floer.endRegion`: the part `s > T` of the end of a puncture, in real coordinates.

## Main results

In the namespace `TauCeti.Floer`:

* `positiveEndChart_eq_realChart`: the positive end chart `φ'_q` of any end is the real chart of
  `w ↦ φ_q(ε_q w)`, where `ε_q` is the sign of the end.
* `subset_preimage_puncturedSphereTruncation_union`: the sphere is covered by `Σ_T` and the images
  of the bands `(T, ∞) × [0, 1)` of its ends.
* `isOpen_endRegion` and `positiveEndChart_mem_endRegion`: the part `s > T` of an end is open and
  contains the image of `(T, ∞) × ℝ` under the positive end chart.
* `exists_forall_realChart_add_mul_positiveEndChart_notMem`: an end read through an affine map
  avoids a finite set of points beyond some height.
-/

public section

open Set Function Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply realChart_sub_div_realChart_add_mul)

namespace TauCeti.Floer

variable {ι : Type*} {c a : ι → ℂ}

/-- The positive end chart of `q` is the real chart of `w ↦ φ_q(ε_q w)`, where `ε_q` is the sign
of the end. -/
theorem positiveEndChart_eq_realChart (q : Puncture) :
    positiveEndChart q = realChart fun w ↦ q.cylindricalEndLift ((q.endSign : ℂ) * w) := by
  funext z
  rw [positiveEndChart_apply, endChart_eq_realChart, realChart_apply, realChart_apply, map_smul,
    Complex.real_smul]

/-- Every point of the sphere with moving input ends, in real coordinates, lies in the truncation
`Σ_T`, or in the image of the band `(T, ∞) × [0, 1)` under the chart
`realChart (z ↦ c i + a i φ₀(z))` of an input end `i`, or under the positive end chart `φ'_∞` of
the output end. -/
theorem subset_preimage_puncturedSphereTruncation_union (ha : ∀ i, a i ≠ 0) (T : ℝ) :
    {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ⊆
      Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T ∪
        ((⋃ i, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) '' (Ioi T ×ˢ Ico 0 1)) ∪
          positiveEndChart inf '' (Ioi T ×ˢ Ico 0 1)) := by
  intro z hz
  set w := Complex.equivRealProdCLM.symm z
  by_cases hzT : w ∈ puncturedSphereTruncation c a T
  · exact Or.inl hzT
  refine Or.inr ?_
  simp only [mem_puncturedSphereTruncation, not_and_or, not_forall, not_le] at hzT
  rcases hzT with ⟨i, hi⟩ | hout
  · refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
    set ζ := Complex.equivRealProdCLM (zero.endCoord ((w - c i) / a i))
    -- The longitudinal coordinate of `ζ` exceeds `T`, since `w` lies in the disc about `c i`.
    have hgt : T < ζ.1 := by
      refine lt_of_not_ge fun hle ↦ hi.not_ge ?_
      have hv : (w - c i) / a i ≠ zero.endCenter := by
        rw [endCenter_zero]
        exact div_ne_zero (sub_ne_zero.2 (hz i)) (ha i)
      have h := (re_endCoord_le_iff (by decide) hv).1 hle
      rw [endCenter_zero, sub_zero, norm_div, le_div_iff₀ (norm_pos_iff.2 (ha i))] at h
      linarith
    -- Move the angular coordinate into `[0, 1)` by an integer shift.
    have hper : Periodic (fun t ↦ realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z)
        (ζ.1, t)) 1 := realChart_add_mul_cylindricalEndLift_add_one (c i) (a i) ζ.1
    have h := hper.sub_int_mul_eq (x := ζ.2) ⌊ζ.2⌋
    rw [mul_one, ← Int.fract] at h
    exact ⟨(ζ.1, Int.fract ζ.2), ⟨hgt, Int.fract_nonneg _, Int.fract_lt_one _⟩,
      h.trans (realChart_add_mul_cylindricalEndLift_endCoord (ha i) (hz i))⟩
  · refine Or.inr ⟨endBandCoord inf z, ⟨?_, (endBandCoord_mem inf z).2⟩,
      positiveEndChart_endBandCoord inf ?_⟩
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hout)
      rw [endBandCoord_apply, mem_Ioi]
      exact (lt_fst_positiveEndCoord_inf_iff hw0).2 hout
    · rw [endCenter_inf]
      exact norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hout)

/-! ### The part of an end beyond a height -/

/-- The part `s > T` of the end of `q` in real coordinates: the points off the center of `q`
whose positive longitudinal coordinate (`TauCeti.Floer.positiveEndCoord`) exceeds `T`. -/
def endRegion (q : Puncture) (T : ℝ) : Set (ℝ × ℝ) :=
  {z | Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧ T < (positiveEndCoord q z).1}

@[simp]
theorem mem_endRegion {q : Puncture} {T : ℝ} {z : ℝ × ℝ} :
    z ∈ endRegion q T ↔
      Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧ T < (positiveEndCoord q z).1 :=
  Iff.rfl

/-- The part `s > T` of an end is open. -/
theorem isOpen_endRegion (q : Puncture) (T : ℝ) : IsOpen (endRegion q T) :=
  isOpen_iff_mem_nhds.2 fun _ hz ↦
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually_ne hz.1).and
      (continuousAt_const.eventually_lt (continuousAt_fst_positiveEndCoord q hz.1) hz.2)

/-- The positive end chart sends the half-plane `s > T` into the part `s > T` of the end. -/
theorem positiveEndChart_mem_endRegion (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ} (hζ : T < ζ.1) :
    positiveEndChart q ζ ∈ endRegion q T := by
  refine ⟨?_, ?_⟩
  · rw [positiveEndChart_apply]
    exact equivRealProdCLM_symm_endChart_ne_endCenter q _
  · rwa [fst_positiveEndCoord_positiveEndChart]

/-- If an affine map sends the part `s > T` of the positive end chart of `q` into `U`, it sends the
part `s > T` of the end of `q` into `U`. -/
theorem mapsTo_realChart_endRegion {q : Puncture} {c a : ℂ} {T : ℝ} {U : Set (ℝ × ℝ)}
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U) :
    MapsTo (realChart fun w ↦ c + a * w) (endRegion q T) U := fun z hz ↦ by
  simpa only [positiveEndChart_positiveEndCoord q hz.1] using hUq _ hz.2

/-- The end chart of `0` moved by `w ↦ c + a w` is the end lift `z ↦ c + a φ₀(z)` of the input end
with center `c` and scale `a`. -/
theorem realChart_add_mul_endChart_zero (c a : ℂ) (z : ℝ × ℝ) :
    realChart (fun w ↦ c + a * w) (endChart .zero z) =
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) z := by
  rw [realChart_apply, realChart_apply, equivRealProdCLM_symm_endChart]

/-- The positive end chart of `0` moved by `w ↦ c + a w` is the end lift `z ↦ c + a φ₀(z)` of the
input end with center `c` and scale `a`. -/
theorem realChart_add_mul_positiveEndChart_zero (c a : ℂ) (ζ : ℝ × ℝ) :
    realChart (fun w ↦ c + a * w) (positiveEndChart .zero ζ) =
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ := by
  rw [positiveEndChart_apply, Puncture.endSign_zero, one_smul, realChart_add_mul_endChart_zero]

/-- **Far out, an end read through an affine map avoids a finite set.** For `a ≠ 0` and a finite
set `P` of points, there is a height `b` such that the part `s > b` of the end of `q`, read through
`A(w) = c + a w`, avoids `P`. -/
theorem exists_forall_realChart_add_mul_positiveEndChart_notMem (q : Puncture) {c a : ℂ}
    (ha : a ≠ 0) {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    ∃ b : ℝ, ∀ ζ : ℝ × ℝ, b < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∉ P := by
  -- A point `A(φ'_q(ζ))` of `P` has longitudinal coordinate `ζ.1` equal to the positive
  -- longitudinal coordinate of `A⁻¹` of that point, so a bound on these coordinates works.
  obtain ⟨b, hb⟩ :=
    (hP.image fun p ↦ (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) p)).1).bddAbove
  refine ⟨b, fun ζ hζ hζP ↦ ?_⟩
  have h := hb (mem_image_of_mem _ hζP)
  rw [realChart_sub_div_realChart_add_mul ha, fst_positiveEndCoord_positiveEndChart] at h
  linarith

end TauCeti.Floer
