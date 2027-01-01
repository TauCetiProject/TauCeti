/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.Quotient
public import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Real-linear maps to the plane with invariant kernel

Let `J` be a linear complex structure on a real vector space `V` and `L : V → ℂ` a real-linear map
whose kernel is `J`-invariant. Where `L` is surjective, `J` induces a complex structure `j` on `ℂ`
with `j (L v) = L (J v)` (`TauCeti.AlmostComplexStructure.descend`). This file records the
elementary facts about the pairs `(L v, L (J v))` on which the comparison of `j` with
multiplication by `i` rests; surjectivity is not assumed.

* For `L v ≠ 0` the pair `(L v, L (J v))` is independent, so its area is nonzero
  (`TauCeti.AlmostComplexStructure.stdComplexSymplecticForm_apply_ne_zero`): this is the
  independence of `(w, J w)` for the structure `J` induces on `V ⧸ ker L`.
* All these pairs are complex multiples of one of them
  (`TauCeti.AlmostComplexStructure.exists_apply_eq_smul_add_smul`). Hence their areas all have the
  same sign (`TauCeti.AlmostComplexStructure.stdComplexSymplecticForm_apply_pos`), so `j` is
  tamed or anti-tamed by the area form, and the quotient
  `|L v + i L (J v)| / |L v - i L (J v)|` does not depend on `v`
  (`TauCeti.AlmostComplexStructure.norm_add_mul_norm_sub_eq`).
* For a positive pair `(g, h)` the number `g + i h` is shorter than `g - i h`
  (`TauCeti.norm_add_I_mul_lt_norm_sub_I_mul`), so the above quotient is less than one when the
  areas are positive.
-/

public section

open Complex
open scoped ComplexConjugate

namespace TauCeti

/-- For a positive pair `(g, h)`, the number `g + i h` is shorter than `g - i h`: the difference of
the squares of their norms is four times the area. -/
theorem norm_add_I_mul_lt_norm_sub_I_mul {g h : ℂ} (hgh : 0 < stdComplexSymplecticForm g h) :
    ‖g + I * h‖ < ‖g - I * h‖ := by
  have h1 : ‖g - I * h‖ ^ 2 - ‖g + I * h‖ ^ 2 = 4 * stdComplexSymplecticForm g h := by
    simp only [Complex.sq_norm, normSq_apply, stdComplexSymplecticForm_apply, sub_re, sub_im,
      add_re, add_im, mul_re, mul_im, I_re, I_im]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- For a positive pair `(g, h)`, the number `g - i h` is nonzero. -/
theorem norm_sub_I_mul_pos {g h : ℂ} (hgh : 0 < stdComplexSymplecticForm g h) :
    0 < ‖g - I * h‖ :=
  (norm_nonneg _).trans_lt (norm_add_I_mul_lt_norm_sub_I_mul hgh)

namespace AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)
  {L : V →ₗ[ℝ] ℂ}

/-- If the kernel of `L` is `J`-invariant and `L v ≠ 0`, the vectors `L v` and `L (J v)` are
independent, that is, they span a nonzero area. -/
theorem stdComplexSymplecticForm_apply_ne_zero (hJ : ∀ v, L v = 0 → L (J v) = 0) {v : V}
    (hv : L v ≠ 0) : stdComplexSymplecticForm (L v) (L (J v)) ≠ 0 := by
  have hp (w) (hw : w ∈ LinearMap.ker L) : J w ∈ LinearMap.ker L := hJ w hw
  have hmk : (Submodule.Quotient.mk v : V ⧸ LinearMap.ker L) ≠ 0 :=
    fun h ↦ hv ((Submodule.Quotient.mk_eq_zero _).1 h)
  have h := ((J.quotient _ hp).linearIndependent_pair hmk).map' _
    ((LinearMap.ker L).ker_liftQ_eq_bot L le_rfl le_rfl)
  rw [stdComplexSymplecticForm_eq_im_conj_mul]
  refine linearIndependent_pair_iff_im_conj_mul_ne_zero.1 ?_
  convert h using 1
  ext i
  fin_cases i <;> simp

/-- If the kernel of `L` is `J`-invariant and `v` is not in it, then for every `w` the pair
`(L w, L (J w))` arises from `(L v, L (J v))` by a complex linear combination. -/
theorem exists_apply_eq_smul_add_smul (hJ : ∀ v, L v = 0 → L (J v) = 0) {v : V} (hv : L v ≠ 0)
    (w : V) : ∃ s t : ℝ, L w = s • L v + t • L (J v) ∧ L (J w) = s • L (J v) - t • L v := by
  have hd := J.stdComplexSymplecticForm_apply_ne_zero hJ hv
  -- Cramer's rule for `L w` in the basis `(L v, L (J v))`.
  have h0 : stdComplexSymplecticForm (L v) (L (J v)) • L w =
      stdComplexSymplecticForm (L w) (L (J v)) • L v +
        stdComplexSymplecticForm (L v) (L w) • L (J v) := by
    apply Complex.ext <;>
      simp only [stdComplexSymplecticForm_apply, add_re, add_im, real_smul, re_ofReal_mul,
        im_ofReal_mul] <;>
      ring
  obtain ⟨s, t, h1⟩ : ∃ s t : ℝ, L w = s • L v + t • L (J v) :=
    ⟨stdComplexSymplecticForm (L w) (L (J v)) / stdComplexSymplecticForm (L v) (L (J v)),
      stdComplexSymplecticForm (L v) (L w) / stdComplexSymplecticForm (L v) (L (J v)), by
        rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← h0,
          inv_smul_smul₀ hd]⟩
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
  have h : stdComplexSymplecticForm (L w) (L (J w)) =
      (s ^ 2 + t ^ 2) * stdComplexSymplecticForm (L v) (L (J v)) := by
    rw [h1, h2]
    simp only [stdComplexSymplecticForm_apply, add_re, add_im, sub_re, sub_im, real_smul,
      re_ofReal_mul, im_ofReal_mul]
    ring
  exact lt_of_le_of_ne (h ▸ by positivity) (J.stdComplexSymplecticForm_apply_ne_zero hJ hw).symm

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
