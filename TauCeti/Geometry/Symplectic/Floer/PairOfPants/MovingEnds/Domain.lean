/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Topology.Separation.Basic

/-!
# The ends and truncations of a sphere with moving input ends

A sphere with finitely many moving input ends, with centers `c i` and nonzero scales `a i`, and an
output end at `∞`, is represented in real coordinates `ℝ × ℝ ≃ ℂ` by the plane minus the centers
(`TauCeti.Floer.movingEndsDomain`). This file sets up the `Option ι`-indexed end geometry used to
patch the semi-Fredholm estimates on this domain in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Patching`:

* `TauCeti.Floer.movingEndCoord`: the longitudinal coordinate `s_e` of an end `e : Option ι`, with
  `some i` the input end `i` and `none` the output end at `∞`.
* `TauCeti.Floer.movingEndChart`: the chart of the end `e`, `realChart (z ↦ c i + a i φ₀(z))` on
  an input end and `TauCeti.Floer.positiveEndChart` at `∞` on the output end.
* `TauCeti.Floer.movingEndsTruncation`: the truncation `Σ_T`
  (`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`) in real coordinates.
* `TauCeti.Floer.movingEndCoord_le_one_of_ne`: when the discs `‖w - c i‖ < ‖a i‖ / 2` are pairwise
  disjoint and lie in `‖w‖ ≤ 2 exp (2π)`, the ends are disjoint beyond the height `1`.
* `TauCeti.Floer.mem_movingEndsTruncation_iff`: for `T ≥ 0`, `Σ_T` consists of the points of the
  sphere with longitudinal coordinate at most `T` on every end.
* `TauCeti.Floer.integrableOn_sobolevDensity_comp_realChart_of_movingEnds`,
  `TauCeti.Floer.integrableOn_sobolevDensity_comp_positiveEndChart_of_movingEnds`,
  `TauCeti.Floer.integrableOn_sobolevDensity_covectorPullback_realChart_of_movingEnds`,
  `TauCeti.Floer.integrableOn_sobolevDensity_covectorPullback_positiveEndChart_of_movingEnds`:
  a `C¹` section or covector field with compact support in the sphere has integrable `W^{1,2}`
  energy density in the chart of every end over every half-cylinder `(b, ∞) × [0, 1]`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology Real
open TauCeti.Complex (realChart contDiff_realChart equivRealProdCLM_symm_realChart)

namespace TauCeti.Floer

variable {ι : Type*} {c a : ι → ℂ}

/-! ### The ends of a sphere with moving input ends -/

/-- The longitudinal coordinate `s` of the end `e` of a sphere with moving input ends: on the
input end `i` the first coordinate of the chart `z ↦ c i + a i φ₀(z)`, on the output end (`none`)
the first positive end coordinate of the end at `∞` of the pair of pants. -/
noncomputable def movingEndCoord (c a : ι → ℂ) : Option ι → ℝ × ℝ → ℝ
  | none, z => (positiveEndCoord inf z).1
  | some i, z => (zero.endCoord ((Complex.equivRealProdCLM.symm z - c i) / a i)).re

/-- The longitudinal coordinate of the output end is the first positive end coordinate at `∞`. -/
@[simp]
theorem movingEndCoord_none (c a : ι → ℂ) (z : ℝ × ℝ) :
    movingEndCoord c a none z = (positiveEndCoord inf z).1 :=
  (rfl)

/-- The longitudinal coordinate of the input end `i` is the real part of the end coordinate at `0`
of `(w - c i) / a i`. -/
@[simp]
theorem movingEndCoord_some (c a : ι → ℂ) (i : ι) (z : ℝ × ℝ) :
    movingEndCoord c a (some i) z =
      (zero.endCoord ((Complex.equivRealProdCLM.symm z - c i) / a i)).re :=
  (rfl)

/-- The chart of the end `e` of a sphere with moving input ends. -/
noncomputable def movingEndChart (c a : ι → ℂ) : Option ι → ℝ × ℝ → ℝ × ℝ
  | none => positiveEndChart inf
  | some i => realChart fun z ↦ c i + a i * zero.cylindricalEndLift z

/-- The chart of the output end is the positive end chart at `∞`. -/
@[simp]
theorem movingEndChart_none (c a : ι → ℂ) : movingEndChart c a none = positiveEndChart inf :=
  (rfl)

/-- The chart of the input end `i` is `realChart (z ↦ c i + a i φ₀(z))`. -/
@[simp]
theorem movingEndChart_some (c a : ι → ℂ) (i : ι) :
    movingEndChart c a (some i) = realChart fun z ↦ c i + a i * zero.cylindricalEndLift z :=
  (rfl)

/-- The sphere with moving input ends, in real coordinates: the plane minus the centers. -/
noncomputable def movingEndsDomain (c : ι → ℂ) : Set (ℝ × ℝ) :=
  {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}

/-- Membership in `movingEndsDomain c`. -/
@[simp]
theorem mem_movingEndsDomain {z : ℝ × ℝ} :
    z ∈ movingEndsDomain c ↔ ∀ i, Complex.equivRealProdCLM.symm z ≠ c i :=
  Iff.rfl

/-- Unfolding `movingEndsDomain c` as a set of points avoiding all centers. -/
theorem movingEndsDomain_def (c : ι → ℂ) :
    movingEndsDomain c = {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
  (rfl)

/-- The sphere with moving input ends is open in `ℝ × ℝ`. -/
theorem isOpen_movingEndsDomain [Finite ι] (c : ι → ℂ) :
    IsOpen (movingEndsDomain c) :=
  isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous

/-- The truncation `Σ_T` of a sphere with moving input ends, in real coordinates. -/
noncomputable def movingEndsTruncation (c a : ι → ℂ) (T : ℝ) : Set (ℝ × ℝ) :=
  Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T

/-- Membership in `movingEndsTruncation c a T`. -/
@[simp]
theorem mem_movingEndsTruncation {T : ℝ} {z : ℝ × ℝ} :
    z ∈ movingEndsTruncation c a T ↔
      Complex.equivRealProdCLM.symm z ∈ puncturedSphereTruncation c a T :=
  Iff.rfl

/-- Unfolding `movingEndsTruncation c a T` as the preimage of `puncturedSphereTruncation c a T`. -/
theorem movingEndsTruncation_def (c a : ι → ℂ) (T : ℝ) :
    movingEndsTruncation c a T =
      Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T :=
  (rfl)

/-- The truncation `Σ_T` of a sphere with moving input ends is compact. -/
theorem isCompact_movingEndsTruncation (c a : ι → ℂ) (T : ℝ) :
    IsCompact (movingEndsTruncation c a T) :=
  isCompact_preimage_puncturedSphereTruncation c a T

/-- The truncation `Σ_T` of a sphere with moving input ends lies in the sphere. -/
theorem movingEndsTruncation_subset (ha : ∀ i, a i ≠ 0) (T : ℝ) :
    movingEndsTruncation c a T ⊆ movingEndsDomain c :=
  preimage_puncturedSphereTruncation_subset ha T

/-- The truncation `Σ_T` of a sphere with moving input ends grows with `T`. -/
theorem movingEndsTruncation_mono (c a : ι → ℂ) {T T' : ℝ} (h : T ≤ T') :
    movingEndsTruncation c a T ⊆ movingEndsTruncation c a T' :=
  preimage_mono (puncturedSphereTruncation_mono h)

/-- The longitudinal coordinate recovers the first coordinate of a point of the end chart. -/
theorem movingEndCoord_movingEndChart {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0) (ζ : ℝ × ℝ) :
    movingEndCoord c a e (movingEndChart c a e ζ) = ζ.1 := by
  cases e with
  | none => exact fst_positiveEndCoord_positiveEndChart inf ζ
  | some i =>
    simp only [movingEndCoord_some, movingEndChart_some, equivRealProdCLM_symm_realChart,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (ha i rfl), re_endCoord_cylindricalEndLift]
    simp [Complex.equivRealProdCLM_symm_apply]

/-- The chart of an end is smooth. -/
private theorem contDiff_movingEndChart (e : Option ι) {n : WithTop ℕ∞} :
    ContDiff ℝ n (movingEndChart c a e) := by
  cases e with
  | none => exact contDiff_positiveEndChart inf n
  | some i => exact contDiff_realChart (by fun_prop)

/-- On the output end, the longitudinal coordinate of a point of the disc `‖w‖ ≤ 2 exp (2πr)`,
`r ≥ 0`, is at most `r`. -/
theorem movingEndCoord_none_le {r : ℝ} (hr : 0 ≤ r) {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * Real.exp (2 * π * r)) :
    movingEndCoord c a none z ≤ r := by
  simp only [movingEndCoord_none, fst_positiveEndCoord, endSign_inf, neg_one_mul]
  exact neg_re_endCoord_inf_le hr hz

/-- A point beyond the height `0` of the output end is not `0`. -/
private theorem equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none {z : ℝ × ℝ}
    (h : 0 < movingEndCoord c a none z) : Complex.equivRealProdCLM.symm z ≠ 0 := fun h0 ↦ by
  have := movingEndCoord_none_le (c := c) (a := a) (r := 0) le_rfl (z := z)
    (by rw [h0, norm_zero]; positivity)
  linarith

/-- A point beyond the height `0` of an end is not `0` if the end is the output end. -/
theorem equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord {e : Option ι} {z : ℝ × ℝ}
    (h : 0 < movingEndCoord c a e z) : e = none → Complex.equivRealProdCLM.symm z ≠ 0 := by
  rintro rfl
  exact equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none h

/-- Away from the center `c i`, the point read in the input end `i` is not the center of the end
at `0` of the pair of pants. -/
private theorem sub_div_ne_endCenter_zero {i : ι} (hai : a i ≠ 0) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c i) :
    (Complex.equivRealProdCLM.symm z - c i) / a i ≠ zero.endCenter := by
  rw [endCenter_zero]
  exact div_ne_zero (sub_ne_zero.2 hz) hai

/-- Away from its center, the longitudinal coordinate of the input end `i` is at most `r` exactly
off the open disc `‖w - c i‖ < ‖a i‖ exp (-2πr) / 2`. -/
private theorem movingEndCoord_some_le_iff {i : ι} (hai : a i ≠ 0) {r : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c i) :
    movingEndCoord c a (some i) z ≤ r ↔
      ‖a i‖ * Real.exp (-(2 * π * r)) / 2 ≤ ‖Complex.equivRealProdCLM.symm z - c i‖ := by
  have hapos := norm_pos_iff.2 hai
  simp only [movingEndCoord_some]
  rw [re_endCoord_le_iff (by decide) (sub_div_ne_endCenter_zero hai hz), endCenter_zero, sub_zero,
    norm_div, le_div_iff₀ hapos]
  constructor <;> intro h <;> linarith

/-- The longitudinal coordinate of an input end vanishes at its center or when its scale is `0`. -/
private theorem movingEndCoord_some_eq_zero {i : ι} {z : ℝ × ℝ}
    (h : a i = 0 ∨ Complex.equivRealProdCLM.symm z = c i) :
    movingEndCoord c a (some i) z = 0 := by
  have h0 : (zero.endCoord 0).re = 0 := by rw [← endCenter_zero, re_endCoord_endCenter]
  rcases h with hai | hzi
  · simp [movingEndCoord_some, hai, h0]
  · simp [movingEndCoord_some, hzi, h0]

/-- Beyond height `0` on the input end `i`, its scale is nonzero and the point avoids `c i`. -/
private theorem ne_zero_and_ne_of_pos_movingEndCoord_some {i : ι} {z : ℝ × ℝ}
    (h : 0 < movingEndCoord c a (some i) z) :
    a i ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ c i :=
  ⟨fun h0 ↦ by rw [movingEndCoord_some_eq_zero (.inl h0)] at h; linarith,
    fun h0 ↦ by rw [movingEndCoord_some_eq_zero (.inr h0)] at h; linarith⟩

/-- The longitudinal coordinate of an end is smooth away from the center of the end. -/
theorem contDiffAt_movingEndCoord {e : Option ι} {z : ℝ × ℝ}
    (hz : ∀ i, e = some i → a i ≠ 0 → Complex.equivRealProdCLM.symm z ≠ c i)
    (h₀ : e = none → Complex.equivRealProdCLM.symm z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (movingEndCoord c a e) z := by
  cases e with
  | none => exact contDiffAt_fst_positiveEndCoord inf (by rw [endCenter_inf]; exact h₀ rfl)
  | some i =>
    by_cases hai : a i = 0
    · have hconst : movingEndCoord c a (some i) = fun _ ↦ 0 :=
        funext fun _ ↦ movingEndCoord_some_eq_zero (.inl hai)
      rw [hconst]
      exact contDiffAt_const
    · have haff :
          ContDiffAt ℝ n (fun w : ℝ × ℝ ↦ (Complex.equivRealProdCLM.symm w - c i) / a i) z :=
        ((Complex.equivRealProdCLM.symm.contDiff.contDiffAt).sub contDiffAt_const).div_const _
      exact (contDiffAt_re_endCoord zero
        (sub_div_ne_endCenter_zero hai (hz i rfl hai))).comp z haff

/-- The longitudinal coordinate of an input end is continuous away from its center. -/
private theorem continuousAt_movingEndCoord_some {i : ι} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c i) :
    ContinuousAt (movingEndCoord c a (some i)) z :=
  (contDiffAt_movingEndCoord (n := 0) (fun j hj _ ↦ by cases hj; exact hz)
    (by simp)).continuousAt

/-- **The ends are disjoint beyond the height `1`.** A point beyond the height `1` of one end has
longitudinal coordinate at most `1` on every other end. -/
theorem movingEndCoord_le_one_of_ne
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {z : ℝ × ℝ} {e e' : Option ι}
    (hee' : e ≠ e') (h : 1 < movingEndCoord c a e z) : movingEndCoord c a e' z ≤ 1 := by
  set w := Complex.equivRealProdCLM.symm z
  have hexp : Real.exp (-(2 * π * 1)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  -- An input coordinate is at most `1` off the disc of radius `‖a j‖ / 2` about the center.
  have hin (j : ι) (hj : ‖a j‖ / 2 ≤ ‖w - c j‖) : movingEndCoord c a (some j) z ≤ 1 := by
    by_cases haj : a j = 0
    · rw [movingEndCoord_some_eq_zero (.inl haj)]; exact zero_le_one
    by_cases hwj : w = c j
    · rw [movingEndCoord_some_eq_zero (.inr hwj)]; exact zero_le_one
    refine (movingEndCoord_some_le_iff haj hwj).2 (le_trans ?_ hj)
    have := norm_nonneg (a j)
    nlinarith
  cases e with
  | none =>
    -- Beyond the height `1` of the output end, `‖w‖ > 2 exp (2π)`.
    have hw0 : w ≠ 0 := equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none (by linarith)
    have hw := (lt_fst_positiveEndCoord_inf_iff hw0).1 h
    rw [mul_one] at hw
    obtain _ | j := e'
    · exact absurd rfl hee'
    refine hin j ?_
    linarith [hout j, norm_sub_norm_le w (c j)]
  | some i =>
    -- Beyond height `1` of input end `i`, `a i ≠ 0`, `w ≠ c i`, and `‖w - c i‖ < ‖a i‖ / 2`.
    obtain ⟨hai, hwi⟩ := ne_zero_and_ne_of_pos_movingEndCoord_some (zero_lt_one.trans h)
    have hapos := norm_pos_iff.2 hai
    have hi : ‖w - c i‖ < ‖a i‖ / 2 := by
      have h' := (not_congr (movingEndCoord_some_le_iff (r := 1) hai hwi)).1 h.not_ge
      push Not at h'
      nlinarith
    obtain _ | j := e'
    · refine movingEndCoord_none_le zero_le_one ?_
      rw [mul_one]
      linarith [hout i, norm_le_norm_add_norm_sub' w (c i), norm_sub_rev w (c i)]
    · have hij : i ≠ j := fun h' ↦ hee' (by rw [h'])
      refine hin j ?_
      have := hsep hij
      linarith [norm_sub_le_norm_sub_add_norm_sub (c i) w (c j), norm_sub_rev (c i) w]

/-- A point of the truncation `Σ_T`, `T ≥ 0`, lies in the sphere and has longitudinal coordinate
at most `T` on every end, and conversely. -/
theorem mem_movingEndsTruncation_iff (ha : ∀ i, a i ≠ 0) {T : ℝ} (hT : 0 ≤ T) {z : ℝ × ℝ} :
    z ∈ movingEndsTruncation c a T ↔
      z ∈ movingEndsDomain c ∧ ∀ e, movingEndCoord c a e z ≤ T := by
  constructor
  · intro hz
    have hU : z ∈ movingEndsDomain c := fun i ↦ ne_of_mem_puncturedSphereTruncation (ha i) hz
    have hz' := mem_puncturedSphereTruncation.1 hz
    refine ⟨hU, fun e ↦ ?_⟩
    cases e with
    | none => exact movingEndCoord_none_le hT hz'.2
    | some i => exact (movingEndCoord_some_le_iff (ha i) (hU i)).2 (hz'.1 i)
  · rintro ⟨hU, he⟩
    refine mem_puncturedSphereTruncation.2
      ⟨fun i ↦ (movingEndCoord_some_le_iff (ha i) (hU i)).1 (he (some i)), ?_⟩
    rcases eq_or_ne (Complex.equivRealProdCLM.symm z) 0 with h0 | h0
    · rw [h0, norm_zero]
      positivity
    · exact not_lt.1 fun h ↦ (he none).not_gt ((lt_fst_positiveEndCoord_inf_iff h0).2 h)

/-- The longitudinal coordinate of every end is bounded above on a compact subset of the sphere. -/
private theorem exists_forall_movingEndCoord_le {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ movingEndsDomain c) (e : Option ι) :
    ∃ N, ∀ z ∈ K, movingEndCoord c a e z ≤ N := by
  cases e with
  | none =>
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (f := fun z ↦ Complex.equivRealProdCLM.symm z)
      Complex.equivRealProdCLM.symm.continuous.continuousOn
    refine ⟨max M 0, fun z hz ↦ movingEndCoord_none_le (le_max_right _ _) ?_⟩
    -- `max M 0 ≤ 2 exp (2π max M 0)`, from `exp x ≥ 1 + x`.
    have h₁ := Real.add_one_le_exp (2 * π * max M 0)
    have h₂ : 0 ≤ max M 0 := le_max_right _ _
    nlinarith [hM z hz, le_max_left M 0, Real.two_le_pi]
  | some i =>
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (f := movingEndCoord c a (some i))
      fun z hz ↦ (continuousAt_movingEndCoord_some (hKU hz i)).continuousWithinAt
    exact ⟨N, fun z hz ↦ (le_abs_self _).trans (hN z hz)⟩

/-- A point at height `σ > 0` on the end `e` is the image of a point of first coordinate `σ` under
the chart of the end. -/
theorem exists_movingEndChart_eq {e : Option ι} {z : ℝ × ℝ}
    (h : 0 < movingEndCoord c a e z) :
    ∃ ζ : ℝ × ℝ, ζ.1 = movingEndCoord c a e z ∧ movingEndChart c a e ζ = z := by
  cases e with
  | none =>
    have h0 : Complex.equivRealProdCLM.symm z ≠ inf.endCenter := by
      rw [endCenter_inf]
      exact equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none h
    exact ⟨endBandCoord inf z, by simp [movingEndCoord_none, endBandCoord_apply],
      positiveEndChart_endBandCoord inf h0⟩
  | some i =>
    obtain ⟨hai, hzi⟩ := ne_zero_and_ne_of_pos_movingEndCoord_some h
    exact ⟨_, by simp [movingEndCoord_some], realChart_add_mul_cylindricalEndLift_endCoord hai hzi⟩

/-! ### Integrability of energy densities on the ends -/

section Integrability

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A `C¹` section with compact support in the sphere has integrable `W^{1,2}` energy density in
the chart of every end, over every half-cylinder `(b, ∞) × [0, 1]`: it vanishes far out on the
end. -/
private theorem integrableOn_sobolevDensity_comp_movingEndChart
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξU : tsupport ξ ⊆ movingEndsDomain c) (e : Option ι) (b : ℝ) :
    IntegrableOn (sobolevDensity (ξ ∘ movingEndChart c a e)) (Ioi b ×ˢ Icc 0 1) := by
  by_cases ha : ∀ i, e = some i → a i ≠ 0
  · obtain ⟨N, hN⟩ := exists_forall_movingEndCoord_le (a := a) hξc.isCompact hξU e
    refine integrableOn_sobolevDensity_of_eventuallyEq_zero
      (continuous_sobolevDensity (hξ.comp (contDiff_movingEndChart e))) (N := N) (fun ζ hζ ↦ ?_) b
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
    rw [Pi.zero_apply, Function.comp_apply]
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have := hN _ h
    rw [movingEndCoord_movingEndChart ha] at this
    exact (lt_irrefl _) (hζ'.trans_le this)
  · push Not at ha
    obtain ⟨i, rfl, hai⟩ := ha
    have hzero : ξ ∘ movingEndChart c a (some i) = 0 := by
      funext ζ
      rw [Function.comp_apply, Pi.zero_apply]
      refine image_eq_zero_of_notMem_tsupport fun h ↦ hξU h i ?_
      simp [movingEndChart_some, hai, equivRealProdCLM_symm_realChart]
    rw [hzero, funext sobolevDensity_zero]
    exact integrableOn_zero

/-- If `J` is `C¹` along `u` and `u` is `C¹` on the sphere, a `C¹` covector field with compact
support in the sphere has integrable `W^{1,2}` energy density in the chart of every end, read as the
pulled-back form, over every half-cylinder `(b, ∞) × [0, 1]`: it vanishes far out on the end. -/
private theorem integrableOn_sobolevDensity_covectorPullback_movingEndChart
    {J : ℝ × ℝ → V → V →L[ℝ] V} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hu : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 u z) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ movingEndsDomain c)
    (e : Option ι) (b : ℝ) :
    IntegrableOn (sobolevDensity (covectorPullback (movingEndChart c a e) J u η))
      (Ioi b ×ˢ Icc 0 1) := by
  by_cases ha : ∀ i, e = some i → a i ≠ 0
  · obtain ⟨N, hN⟩ := exists_forall_movingEndCoord_le (a := a) hηc.isCompact hηU e
    refine integrableOn_sobolevDensity_of_eventuallyEq_zero
      (continuous_sobolevDensity_covectorPullback (contDiff_movingEndChart e) hJ hu hη hηU)
      (N := N) (fun ζ hζ ↦ ?_) b
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζ] with ζ' hζ'
    rw [Pi.zero_apply]
    refine covectorPullback_eq_zero_of_apply_eq_zero _ J u
      (image_eq_zero_of_notMem_tsupport fun h ↦ ?_)
    have := hN _ h
    rw [movingEndCoord_movingEndChart ha] at this
    exact (lt_irrefl _) (hζ'.trans_le this)
  · push Not at ha
    obtain ⟨i, rfl, hai⟩ := ha
    have hzero : covectorPullback (movingEndChart c a (some i)) J u η = 0 := by
      funext ζ
      rw [Pi.zero_apply]
      refine covectorPullback_eq_zero_of_apply_eq_zero _ J u
        (image_eq_zero_of_notMem_tsupport fun h ↦ hηU h i ?_)
      simp [movingEndChart_some, hai, equivRealProdCLM_symm_realChart]
    rw [hzero, funext sobolevDensity_zero]
    exact integrableOn_zero

/-- A `C¹` section with compact support in the sphere with moving input ends, the plane minus the
centers `c i`, has integrable `W^{1,2}` energy density in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end `i`, over every half-cylinder
`(b, ∞) × [0, 1]`: it vanishes far out on the end. -/
theorem integrableOn_sobolevDensity_comp_realChart_of_movingEnds
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξU : tsupport ξ ⊆ movingEndsDomain c) (i : ι) (b : ℝ) :
    IntegrableOn
      (sobolevDensity (ξ ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z))
      (Ioi b ×ˢ Icc 0 1) :=
  integrableOn_sobolevDensity_comp_movingEndChart hξ hξc hξU (some i) b

/-- A `C¹` section with compact support in the sphere with moving input ends, the plane minus the
centers `c i`, has integrable `W^{1,2}` energy density in the positive end chart `φ'_∞` of the
output end, over every half-cylinder `(b, ∞) × [0, 1]`: it vanishes far out on the end. -/
theorem integrableOn_sobolevDensity_comp_positiveEndChart_of_movingEnds
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ)
    (hξU : tsupport ξ ⊆ movingEndsDomain c) (b : ℝ) :
    IntegrableOn (sobolevDensity (ξ ∘ positiveEndChart inf)) (Ioi b ×ˢ Icc 0 1) :=
  integrableOn_sobolevDensity_comp_movingEndChart (a := fun _ ↦ 1) hξ hξc hξU none b

/-- If `J` is `C¹` along `u` and `u` is `C¹` on the sphere with moving input ends, the plane minus
the centers `c i`, a `C¹` covector field with compact support there has integrable `W^{1,2}`
energy density, read as the pulled-back form (`TauCeti.Floer.covectorPullback`) in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end `i`, over every half-cylinder
`(b, ∞) × [0, 1]`: it vanishes far out on the end. -/
theorem integrableOn_sobolevDensity_covectorPullback_realChart_of_movingEnds
    {J : ℝ × ℝ → V → V →L[ℝ] V} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hu : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 u z)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ movingEndsDomain c) (i : ι) (b : ℝ) :
    IntegrableOn (sobolevDensity (covectorPullback
      (realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) J u η)) (Ioi b ×ˢ Icc 0 1) :=
  integrableOn_sobolevDensity_covectorPullback_movingEndChart hJ hu hη hηc hηU (some i) b

/-- If `J` is `C¹` along `u` and `u` is `C¹` on the sphere with moving input ends, the plane minus
the centers `c i`, a `C¹` covector field with compact support there has integrable `W^{1,2}`
energy density, read as the pulled-back form (`TauCeti.Floer.covectorPullback`) in the positive
end chart `φ'_∞` of the output end, over every half-cylinder `(b, ∞) × [0, 1]`: it vanishes far
out on the end. -/
theorem integrableOn_sobolevDensity_covectorPullback_positiveEndChart_of_movingEnds
    {J : ℝ × ℝ → V → V →L[ℝ] V} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hu : ∀ z ∈ movingEndsDomain c, ContDiffAt ℝ 1 u z)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ⊆ movingEndsDomain c) (b : ℝ) :
    IntegrableOn (sobolevDensity (covectorPullback (positiveEndChart inf) J u η))
      (Ioi b ×ˢ Icc 0 1) :=
  integrableOn_sobolevDensity_covectorPullback_movingEndChart (a := fun _ ↦ 1) hJ hu hη hηc hηU
    none b

end Integrability

end TauCeti.Floer
