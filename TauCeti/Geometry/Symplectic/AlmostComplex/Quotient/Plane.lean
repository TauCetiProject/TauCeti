/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Real-linear maps to the plane with invariant kernel

Let `J` be a linear complex structure on a real vector space `V` and `L : V → ℂ` a real-linear map
whose kernel is `J`-invariant. Where `L` is surjective, `J` induces a complex structure `j` on `ℂ`
with `j (L v) = L (J v)` (`TauCeti.AlmostComplexStructure.descend`). This file records the
elementary facts about the pairs `(L v, L (J v))` on which the comparison of `j` with
multiplication by `i` rests; surjectivity is not assumed.

For `L v ≠ 0` the pair `(L v, L (J v))` is independent (`TauCeti.im_conj_mul_apply_ne_zero`).

* All these pairs are multiples `(s + t j) (L v, L (J v))` of one of them, with `s` and `t` real and
  `j (L v) = L (J v)`, `j (L (J v)) = -L v`
  (`TauCeti.AlmostComplexStructure.exists_apply_eq_smul_add_smul`). Hence their areas all have the
  same sign (`TauCeti.AlmostComplexStructure.stdComplexSymplecticForm_apply_pos`), so `j` is
  tamed or anti-tamed by the area form, and the quotient
  `|L v + i L (J v)| / |L v - i L (J v)|` does not depend on `v`
  (`TauCeti.AlmostComplexStructure.norm_add_mul_norm_sub_eq`). It is less than one when the areas
  are positive (`TauCeti.norm_add_I_mul_lt_norm_sub_I_mul`).
-/

public section

open Complex
open scoped ComplexConjugate

namespace TauCeti

namespace AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)
  {L : V →ₗ[ℝ] ℂ}

/-- If the kernel of `L` is `J`-invariant and `v` is not in it, then for every `w` there are real
`s` and `t` with `L w = s L v + t L (J v)` and `L (J w) = s L (J v) - t L v`: modulo the kernel, `w`
is `(s + t J) v`. -/
theorem exists_apply_eq_smul_add_smul (hJ : ∀ v, L v = 0 → L (J v) = 0) {v : V} (hv : L v ≠ 0)
    (w : V) : ∃ s t : ℝ, L w = s • L v + t • L (J v) ∧ L (J w) = s • L (J v) - t • L v := by
  have hd : (L v * conj (L (J v))).im ≠ 0 := by
    rw [im_mul_conj_eq_neg_im_conj_mul]
    exact neg_ne_zero.2 (im_conj_mul_apply_ne_zero (A := J.toLinearMap) J.apply_apply hJ hv)
  -- The coordinates of `L w` in the basis `(L v, L (J v))`, by oriented areas.
  obtain ⟨s, t, h1⟩ : ∃ s t : ℝ, L w = s • L v + t • L (J v) := by
    refine ⟨(L w * conj (L (J v))).im / (L v * conj (L (J v))).im,
      -(L w * conj (L v)).im / (L v * conj (L (J v))).im, ?_⟩
    have hd' : ((L v * conj (L (J v))).im : ℂ) ≠ 0 := ofReal_ne_zero.2 hd
    have h := im_mul_conj_mul (L v) (L (J v)) (L w)
    rw [real_smul, real_smul, ofReal_div, ofReal_div, ofReal_neg]
    generalize (L v * conj (L (J v))).im = d at h hd'
    field_simp
    linear_combination h
  refine ⟨s, t, h1, ?_⟩
  have h2 := hJ (w - s • v - t • J v) (by
    rw [map_sub, map_sub, map_smul, map_smul, h1]; abel)
  rw [map_sub, map_sub, map_smul, map_smul, J.apply_apply, map_sub, map_sub, map_smul, map_smul,
    map_neg] at h2
  rw [← sub_eq_zero, ← h2]
  module

/-- If the kernel of `L` is `J`-invariant and one pair `(L v, L (J v))` spans a positive area, so
does every pair `(L w, L (J w))` with `L w ≠ 0`. -/
theorem stdComplexSymplecticForm_apply_pos (hJ : ∀ v, L v = 0 → L (J v) = 0) {v w : V}
    (hv : 0 < stdComplexSymplecticForm (L v) (L (J v))) (hw : L w ≠ 0) :
    0 < stdComplexSymplecticForm (L w) (L (J w)) := by
  have hv0 : L v ≠ 0 := fun h ↦ by simp [h] at hv
  obtain ⟨s, t, h1, h2⟩ := J.exists_apply_eq_smul_add_smul hJ hv0 w
  have hne := im_conj_mul_apply_ne_zero (A := J.toLinearMap) J.apply_apply hJ hw
  rw [stdComplexSymplecticForm_eq_im_conj_mul] at hv ⊢
  have h : (conj (L w) * L (J w)).im = (s ^ 2 + t ^ 2) * (conj (L v) * L (J v)).im := by
    have h3 : L (J w) = ((-t : ℝ) : ℂ) * L v + s * L (J v) := by
      rw [h2, real_smul, real_smul, ofReal_neg]
      ring
    rw [h3, h1, real_smul, real_smul, im_conj_ofReal_mul_add_mul_ofReal_mul_add]
    ring
  exact lt_of_le_of_ne (h ▸ by positivity) hne.symm

/-- If the kernel of `L` is `J`-invariant, the quotient of `|L w + i L (J w)|` by
`|L w - i L (J w)|` is the same for all `w` outside the kernel, in the form
`|L w + i L (J w)| |L v - i L (J v)| = |L v + i L (J v)| |L w - i L (J w)|` for `L v ≠ 0`. -/
theorem norm_add_mul_norm_sub_eq (hJ : ∀ v, L v = 0 → L (J v) = 0) {v : V} (hv : L v ≠ 0)
    (w : V) : ‖L w + I * L (J w)‖ * ‖L v - I * L (J v)‖ =
      ‖L v + I * L (J v)‖ * ‖L w - I * L (J w)‖ := by
  obtain ⟨s, t, h1, h2⟩ := J.exists_apply_eq_smul_add_smul hJ hv w
  have ha : L w + I * L (J w) = conj (s + t * I : ℂ) * (L v + I * L (J v)) := by
    rw [h1, h2]
    simp only [real_smul, map_add, map_mul, conj_ofReal, conj_I]
    linear_combination (t : ℂ) * L (J v) * I_sq
  have hb : L w - I * L (J w) = (s + t * I : ℂ) * (L v - I * L (J v)) := by
    rw [h1, h2]
    simp only [real_smul]
    linear_combination (t : ℂ) * L (J v) * I_sq
  rw [ha, hb, norm_mul, norm_mul, norm_conj]
  ring

end AlmostComplexStructure

end TauCeti
