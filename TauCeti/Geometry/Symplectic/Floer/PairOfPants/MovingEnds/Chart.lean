/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart

/-!
# The end charts of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`. In real coordinates its ends are charted by
`realChart (z ↦ c i + a i φ₀(z))` for the input end `i` and by the positive end chart `φ'_∞` of the
output end. This file records how these charts sit relative to the centers and to the truncation
`Σ_T` (`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`).

## Main results

In the namespace `TauCeti.Floer`:

* `positiveEndChart_eq_realChart`: the positive end chart `φ'_q` of any end is the real chart of
  `w ↦ φ_q(ε_q w)`, where `ε_q` is the sign of the end.
* `abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart`: `|det dφ'_q| ‖g ∘ φ'_q‖²` is at
  most `(1 + B)²` times the energy density of the pulled-back form, for a bound `B` of `J` along
  `u` at the image point.
* `subset_preimage_puncturedSphereTruncation_union`: the sphere is covered by `Σ_T` and the images
  of the bands `(T, ∞) × [0, 1)` of its ends.
-/

public section

open Set Function Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti.Floer

variable {ι : Type*} {c a : ι → ℂ}

/-- The positive end chart of `q` is the real chart of `w ↦ φ_q(ε_q w)`, where `ε_q` is the sign
of the end. -/
theorem positiveEndChart_eq_realChart (q : Puncture) :
    positiveEndChart q = realChart fun w ↦ q.cylindricalEndLift ((q.endSign : ℂ) * w) := by
  funext z
  rw [positiveEndChart_apply, endChart_eq_realChart, realChart_apply, realChart_apply, map_smul,
    Complex.real_smul]

/-- **The `L²` density on the band of an end.** If `‖J(z, u z)‖ ≤ B` at the point `z = φ'_q ζ`,
then `|det dφ'_q(ζ)| ‖g(φ'_q ζ)‖²` is at most `(1 + B)²` times the energy density at `ζ` of the
pulled-back form: the positive end chart `φ'_q` is the real chart of a holomorphic map. -/
theorem abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (u : ℝ × ℝ → V) (g : ℝ × ℝ → V →L[ℝ] ℝ)
    (q : Puncture) {ζ : ℝ × ℝ} {B : ℝ}
    (hB : ‖(J (positiveEndChart q ζ)
      (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B) :
    |(fderiv ℝ (positiveEndChart q) ζ).det| * ‖g (positiveEndChart q ζ)‖ ^ 2 ≤
      (1 + B) ^ 2 * sobolevDensity (covectorPullback (positiveEndChart q)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ := by
  have hφ := positiveEndChart_eq_realChart q
  have hf : HasDerivAt (fun w ↦ q.cylindricalEndLift ((q.endSign : ℂ) * w)) _
      (Complex.equivRealProdCLM.symm ζ) :=
    (q.hasDerivAt_cylindricalEndLift _).comp _
      ((hasDerivAt_id (Complex.equivRealProdCLM.symm ζ)).const_mul (q.endSign : ℂ))
  have h := abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart hf
    (by rw [← hφ]; exact det_fderiv_positiveEndChart_pos q ζ) J u g (B := B) (by rwa [← hφ])
  rwa [← hφ] at h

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

end TauCeti.Floer
