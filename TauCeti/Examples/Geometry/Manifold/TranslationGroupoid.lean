/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.TranslationGroupoid

/-!
# Checks for the translation groupoid of `ℂ`

* The translation `z ↦ 3i + z` is a member.
* The maps `z ↦ 2z`, `z ↦ conj z` and `z ↦ -z` are not members. For `z ↦ -z` this separates the
  translation groupoid from the groupoid of the maps that are locally `z ↦ ±z + c`.
* The map equal to `z` on `{Re z < 0}` and to `z + 1` on `{Re z > 0}` is a member, although it is
  the restriction of no single translation.
-/

public section

open Set
open scoped ComplexConjugate

namespace TauCeti.Examples.TranslationGroupoid

/-- The translation `z ↦ 3i + z` lies in the translation groupoid. -/
theorem add_three_mul_I_mem :
    (Homeomorph.vadd (3 * Complex.I) : ℂ ≃ₜ ℂ).toOpenPartialHomeomorph ∈ translationGroupoid ℂ :=
  vadd_mem_translationGroupoid _

/-- A homeomorphism of `ℂ` that lies in the translation groupoid is a translation. -/
theorem apply_eq_of_mem {h : ℂ ≃ₜ ℂ}
    (hh : h.toOpenPartialHomeomorph ∈ translationGroupoid ℂ) (z : ℂ) : h z = h 0 + z := by
  obtain ⟨c, hc⟩ := (mem_translationGroupoid_iff_of_isPreconnected isPreconnected_univ).1 hh
  have h₀ : h 0 = c + 0 := hc (mem_univ 0)
  rw [h₀, add_zero]
  exact hc (mem_univ z)

/-- The map `z ↦ 2z` does not lie in the translation groupoid. -/
theorem two_mul_notMem :
    (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph ∉ translationGroupoid ℂ := by
  intro h
  have := apply_eq_of_mem h 1
  norm_num at this

/-- Complex conjugation does not lie in the translation groupoid. -/
theorem conj_notMem :
    Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph ∉ translationGroupoid ℂ := by
  intro h
  have : conj Complex.I = conj 0 + Complex.I := apply_eq_of_mem h Complex.I
  rw [map_zero, zero_add, Complex.conj_I, neg_eq_self] at this
  exact Complex.I_ne_zero this

/-- The map `z ↦ -z` does not lie in the translation groupoid. -/
theorem neg_notMem : (Homeomorph.neg ℂ).toOpenPartialHomeomorph ∉ translationGroupoid ℂ := by
  intro h
  have := apply_eq_of_mem h 1
  norm_num at this

/-- The map equal to `z` on `{Re z < 0}` and to `z + 1` on `{Re z > 0}`. -/
noncomputable def shiftRight : OpenPartialHomeomorph ℂ ℂ where
  toFun z := if z.re < 0 then z else z + 1
  invFun z := if z.re < 0 then z else z - 1
  source := {z | z.re ≠ 0}
  target := {z | z.re < 0 ∨ 1 < z.re}
  map_source' z hz := by
    rcases lt_or_gt_of_ne hz with h | h
    · simp [h]
    · simp [h.not_gt, h]
  map_target' z hz := by
    rcases hz with h | h
    · simp [h, h.ne]
    · simp [(zero_lt_one.trans h).not_gt, (sub_pos.2 h).ne']
  left_inv' z hz := by
    rcases lt_or_gt_of_ne hz with h | h
    · simp [h]
    · have : ¬ z.re + 1 < 0 := by linarith
      simp [h.not_gt, this]
  right_inv' z hz := by
    rcases hz with h | h
    · simp [h]
    · have h₁ : ¬ z.re < 0 := by linarith
      simp [h₁, (sub_pos.2 h).not_gt]
  open_source := isOpen_ne_fun Complex.continuous_re continuous_const
  open_target := (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)
  continuousOn_toFun z hz := by
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne hz with h | h
    · refine continuousAt_id.congr ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with w hw
      exact (ite_eq_left hw).symm
    · refine (continuousAt_id.add_const 1).congr ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with w hw
      exact (ite_eq_right (not_lt_of_gt hw)).symm
  continuousOn_invFun z hz := by
    refine ContinuousAt.continuousWithinAt ?_
    rcases hz with h | h
    · refine continuousAt_id.congr ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with w hw
      exact (ite_eq_left hw).symm
    · refine (continuous_sub_right (1 : ℂ)).continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (zero_lt_one.trans h)] with w hw
      exact (ite_eq_right (not_lt_of_gt hw)).symm

/-- On `{Re z < 0}` the map `shiftRight` is the identity. -/
theorem shiftRight_of_re_neg {z : ℂ} (hz : z.re < 0) : shiftRight z = z :=
  ite_eq_left hz

/-- On `{Re z > 0}` the map `shiftRight` is `z ↦ z + 1`. -/
theorem shiftRight_of_re_pos {z : ℂ} (hz : 0 < z.re) : shiftRight z = z + 1 :=
  ite_eq_right hz.not_gt

/-- The map `shiftRight` lies in the translation groupoid. -/
theorem shiftRight_mem : shiftRight ∈ translationGroupoid ℂ := by
  refine mem_translationGroupoid_iff.2 fun z (hz : z.re ≠ 0) ↦ ?_
  rcases lt_or_gt_of_ne hz with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with w hw
    rw [shiftRight_of_re_neg hw, zero_add]
  · refine ⟨1, ?_⟩
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with w hw
    rw [shiftRight_of_re_pos hw, add_comm]

/-- The map `shiftRight` is not the restriction of a translation. -/
theorem not_exists_eqOn_shiftRight : ¬ ∃ c : ℂ, EqOn shiftRight (c + ·) shiftRight.source := by
  rintro ⟨c, hc⟩
  have h₁ : (-1 : ℂ) = c + -1 :=
    (shiftRight_of_re_neg (by simp)).symm.trans (hc (show (-1 : ℂ).re ≠ 0 by simp))
  have h₂ : (1 : ℂ) + 1 = c + 1 :=
    (shiftRight_of_re_pos (by simp)).symm.trans (hc (show (1 : ℂ).re ≠ 0 by simp))
  rw [right_eq_add] at h₁
  simp [h₁] at h₂

end TauCeti.Examples.TranslationGroupoid
