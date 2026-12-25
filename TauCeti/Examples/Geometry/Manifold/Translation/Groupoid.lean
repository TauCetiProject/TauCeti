/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Translation.Groupoid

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

/-- The translation `z ↦ z + 1`, restricted to `{Re z > 0}`. -/
private noncomputable def shiftRightHalf : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph.restrOpen {z | 0 < z.re}
    (isOpen_lt continuous_const Complex.continuous_re)

private theorem mem_source_shiftRightHalf {z : ℂ} : z ∈ shiftRightHalf.source ↔ 0 < z.re := by
  simp [shiftRightHalf]

private theorem mem_target_shiftRightHalf {z : ℂ} : z ∈ shiftRightHalf.target ↔ 1 < z.re := by
  simp [shiftRightHalf, Homeomorph.addRight_symm, ← sub_eq_add_neg]

private theorem shiftRightHalf_apply (z : ℂ) : shiftRightHalf z = z + 1 := by
  simp [shiftRightHalf]

/-- The identity of `{Re z < 0}`. -/
private noncomputable def idLeftHalf : OpenPartialHomeomorph ℂ ℂ :=
  .ofSet {z : ℂ | z.re < 0} (isOpen_lt Complex.continuous_re continuous_const)

private theorem mem_source_idLeftHalf {z : ℂ} : z ∈ idLeftHalf.source ↔ z.re < 0 := by
  simp [idLeftHalf]

private theorem disjoint_source : Disjoint idLeftHalf.source shiftRightHalf.source :=
  disjoint_left.2 fun _ hz hz' ↦
    lt_asymm (mem_source_idLeftHalf.1 hz) (mem_source_shiftRightHalf.1 hz')

private theorem disjoint_target : Disjoint idLeftHalf.target shiftRightHalf.target :=
  disjoint_left.2 fun z hz hz' ↦ by
    have : z.re < 0 := by simpa [idLeftHalf] using hz
    linarith [mem_target_shiftRightHalf.1 hz']

open Classical in
/-- The map equal to `z` on `{Re z < 0}` and to `z + 1` on `{Re z > 0}`. -/
noncomputable def shiftRight : OpenPartialHomeomorph ℂ ℂ :=
  idLeftHalf.disjointUnion shiftRightHalf disjoint_source disjoint_target

open Classical in
-- `OpenPartialHomeomorph.disjointUnion` has `PartialEquiv.disjointUnion` as its `toPartialEquiv`
-- field, so this holds by definition.
private theorem toPartialEquiv_shiftRight :
    shiftRight.toPartialEquiv = idLeftHalf.toPartialEquiv.disjointUnion
      shiftRightHalf.toPartialEquiv disjoint_source disjoint_target :=
  rfl

open Classical in
private theorem coe_shiftRight :
    (shiftRight : ℂ → ℂ) = idLeftHalf.source.piecewise idLeftHalf shiftRightHalf :=
  (congrArg (fun e : PartialEquiv ℂ ℂ ↦ (e : ℂ → ℂ)) toPartialEquiv_shiftRight).trans
    (PartialEquiv.disjointUnion_apply ..)

/-- The source of `shiftRight` is the complement of the imaginary axis. -/
theorem mem_source_shiftRight {z : ℂ} : z ∈ shiftRight.source ↔ z.re ≠ 0 := by
  rw [toPartialEquiv_shiftRight, PartialEquiv.disjointUnion_source, mem_union,
    mem_source_idLeftHalf, mem_source_shiftRightHalf, lt_or_lt_iff_ne]

/-- On `{Re z < 0}` the map `shiftRight` is the identity. -/
theorem shiftRight_of_re_neg {z : ℂ} (hz : z.re < 0) : shiftRight z = z := by
  classical
  rw [coe_shiftRight, piecewise_eq_of_mem _ _ _ (mem_source_idLeftHalf.2 hz)]
  simp [idLeftHalf]

/-- On `{Re z > 0}` the map `shiftRight` is `z ↦ z + 1`. -/
theorem shiftRight_of_re_pos {z : ℂ} (hz : 0 < z.re) : shiftRight z = z + 1 := by
  classical
  rw [coe_shiftRight, piecewise_eq_of_notMem _ _ _ fun h ↦ hz.not_gt (mem_source_idLeftHalf.1 h),
    shiftRightHalf_apply]

/-- The map `shiftRight` lies in the translation groupoid. -/
theorem shiftRight_mem : shiftRight ∈ translationGroupoid ℂ := by
  refine mem_translationGroupoid_iff.2 fun z hz ↦ ?_
  rcases lt_or_gt_of_ne (mem_source_shiftRight.1 hz) with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [(Complex.continuous_re.tendsto z).eventually_lt_const h] with w hw
    rw [shiftRight_of_re_neg hw, zero_add]
  · refine ⟨1, ?_⟩
    filter_upwards [(Complex.continuous_re.tendsto z).eventually_const_lt h] with w hw
    rw [shiftRight_of_re_pos hw, add_comm]

/-- The map `shiftRight` is not the restriction of a translation. -/
theorem not_exists_eqOn_shiftRight : ¬ ∃ c : ℂ, EqOn shiftRight (c + ·) shiftRight.source := by
  rintro ⟨c, hc⟩
  have h₁ : (-1 : ℂ) = c + -1 :=
    (shiftRight_of_re_neg (by simp)).symm.trans (hc (mem_source_shiftRight.2 (by simp)))
  have h₂ : (1 : ℂ) + 1 = c + 1 :=
    (shiftRight_of_re_pos (by simp)).symm.trans (hc (mem_source_shiftRight.2 (by simp)))
  rw [right_eq_add] at h₁
  simp [h₁] at h₂

end TauCeti.Examples.TranslationGroupoid
