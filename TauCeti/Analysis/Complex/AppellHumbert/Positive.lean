/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Positive Appell–Humbert data, ample data, and the parts of the form

Let `D = (B, χ)` be an Appell–Humbert datum for a subgroup `L` of a complex normed space `V`, with
Riemann form `E` (`TauCeti.AppellHumbertData`).

**Positivity.** The Riemann form is *positive* (`TauCeti.AppellHumbertData.IsPositive`) if
`E (i u, u) > 0` for `u ≠ 0`; equivalently, the Hermitian form `H (u, v) = E (i u, v) + i E (u, v)`
of `E` is positive definite. A positive Riemann form is nondegenerate
(`TauCeti.AppellHumbertData.IsPositive.nondegenerate`), and on a finite-dimensional space
`E (i u, u)` is bounded below by a positive multiple of `‖u‖²`
(`TauCeti.AppellHumbertData.IsPositive.exists_pos_mul_sq_le`, from the coercivity of positive
continuous bilinear forms, `IsCompact.exists_pos_forall_mul_norm_sq_le`).

**The parts of `B`.** The form `B` is real linear in its first and complex linear in its second
variable. Its part that is complex linear in both variables,
`B₁ (u, v) = (B (u, v) - i B (i u, v)) / 2` (`TauCeti.AppellHumbertData.complexBilinearPart`), is
symmetric because the real part of `B` is; so `B - B₁`
(`TauCeti.AppellHumbertData.hermitianPart`) has the same Riemann form as `B`, and its real part on
the diagonal is `Re (B - B₁) (u, u) = π E (i u, u)`. For a positive datum this grows like `‖u‖²`.

## Main declarations

* `TauCeti.AppellHumbertData.IsPositive`: positivity of the Riemann form.
* `TauCeti.AppellHumbertData.complexBilinearPart`, `TauCeti.AppellHumbertData.hermitianPart`: the
  complex bilinear part of `B` and the rest.

## Provenance

`TauCeti.AppellHumbertData.complexBilinearPart_comm` is adapted from
`New.IsAppellHumbert.linearPart_symm` (file `src/Lib/Shimura/ComplexTheta/DimensionFormula.lean`)
in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC).

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 3 (classical factors) and Section 4.1.
-/

public section

open Complex
open scoped Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D : AppellHumbertData L)

/-! ### Positivity -/

/-- The Riemann form `E` of an Appell–Humbert datum is **positive** if `E (i u, u) > 0` for every
`u ≠ 0`, that is if the Hermitian form `E (i u, v) + i E (u, v)` is positive definite. -/
def IsPositive : Prop :=
  ∀ u : V, u ≠ 0 → 0 < D.riemannForm (I • u) u

/-- The defining property of a positive Riemann form. -/
theorem isPositive_iff : D.IsPositive ↔ ∀ u : V, u ≠ 0 → 0 < D.riemannForm (I • u) u := Iff.rfl

variable {D}

/-- For a positive Riemann form, `E (i u, u) > 0` for `u ≠ 0`. -/
theorem IsPositive.pos (hD : D.IsPositive) {u : V} (hu : u ≠ 0) : 0 < D.riemannForm (I • u) u :=
  D.isPositive_iff.mp hD u hu

/-- A continuous `(ℝ, ℂ)`-bilinear form `B : V →L[ℝ] V →L[ℂ] ℂ` has **positive Riemann form** if
`Im (B (u, i u) - B (i u, u)) / (2π) > 0` for all `u ≠ 0`. For an Appell–Humbert datum `D`, this
agrees with `D.IsPositive` (`isPositive_iff_isPositiveForm`). -/
def IsPositiveForm (B : V →L[ℝ] V →L[ℂ] ℂ) : Prop :=
  ∀ u : V, u ≠ 0 → 0 < riemannFormOfForm B (I • u) u

/-- Unfolding lemma for `IsPositiveForm`. -/
theorem isPositiveForm_iff {B : V →L[ℝ] V →L[ℂ] ℂ} :
    IsPositiveForm B ↔ ∀ u : V, u ≠ 0 → 0 < riemannFormOfForm B (I • u) u := Iff.rfl

/-- An Appell–Humbert datum has positive Riemann form if and only if its underlying form does. -/
theorem isPositive_iff_isPositiveForm {D : AppellHumbertData L} :
    D.IsPositive ↔ IsPositiveForm D.form := by
  simp only [isPositive_iff, isPositiveForm_iff, riemannForm_eq_riemannFormOfForm]

/-- The sum of two forms with positive Riemann form has positive Riemann form. -/
theorem IsPositiveForm.add {B B' : V →L[ℝ] V →L[ℂ] ℂ} (hB : IsPositiveForm B)
    (hB' : IsPositiveForm B') : IsPositiveForm (B + B') := fun u hu ↦ by
  have h : riemannFormOfForm (B + B') (I • u) u =
      riemannFormOfForm B (I • u) u + riemannFormOfForm B' (I • u) u := by
    simp only [riemannFormOfForm_apply, _root_.add_apply, add_sub_add_comm, Complex.add_im, add_div]
  rw [h]
  exact add_pos (hB u hu) (hB' u hu)

/-- A positive natural multiple of a form with positive Riemann form has positive Riemann form. -/
theorem IsPositiveForm.nsmul {B : V →L[ℝ] V →L[ℂ] ℂ} (hB : IsPositiveForm B) {n : ℕ}
    (hn : n ≠ 0) : IsPositiveForm (n • B) := fun u hu ↦ by
  have h : riemannFormOfForm (n • B) (I • u) u =
      (n : ℝ) * riemannFormOfForm B (I • u) u := by
    simp only [riemannFormOfForm_apply, _root_.smul_apply, nsmul_eq_mul, ← mul_sub,
      ← Complex.ofReal_natCast, Complex.im_ofReal_mul, mul_div_assoc]
  rw [h]
  exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (hB u hu)

/-- On a finite-dimensional space, a positive form is coercive on the diagonal `(i u, u)`. -/
theorem IsPositiveForm.exists_pos_mul_sq_le [FiniteDimensional ℂ V] {B : V →L[ℝ] V →L[ℂ] ℂ}
    (hB : IsPositiveForm B) :
    ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ riemannFormOfForm B (I • u) u := by
  let b : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ riemannFormOfForm B ∘ₗ
      ((I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ))
  have hb (u v : V) : b u v = riemannFormOfForm B (I • u) v := by simp [b]
  obtain ⟨c, hc, hle⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ b) continuousOn_const fun _ _ u hu ↦ by simpa only [hb] using hB u hu
  exact ⟨c, hc, fun u ↦ by simpa only [hb] using hle () rfl u⟩

/-- On a finite-dimensional space, if `B` has positive Riemann form and `A` is any continuous
`(ℝ, ℂ)`-bilinear form, then `m • B - A` has positive Riemann form for all sufficiently large
`m : ℕ`. -/
theorem IsPositiveForm.eventually_nsmul_sub [FiniteDimensional ℂ V] {B : V →L[ℝ] V →L[ℂ] ℂ}
    (hB : IsPositiveForm B) (A : V →L[ℝ] V →L[ℂ] ℂ) :
    ∀ᶠ m : ℕ in Filter.atTop, m ≠ 0 ∧ IsPositiveForm (m • B - A) := by
  obtain ⟨c, hc, hB_lb⟩ := hB.exists_pos_mul_sq_le
  have hA (u : V) : |riemannFormOfForm A (I • u) u| ≤ ‖A‖ / π * ‖u‖ ^ 2 := by
    have h1 : |(A u (I • u) - A (I • u) u).im| ≤ ‖A u (I • u) - A (I • u) u‖ :=
      Complex.abs_im_le_norm _
    have h2 : ‖A u (I • u)‖ ≤ ‖A‖ * ‖u‖ ^ 2 := by
      calc ‖A u (I • u)‖ ≤ ‖A u‖ * ‖I • u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖A‖ * ‖u‖) * ‖I • u‖ := by gcongr; exact ContinuousLinearMap.le_opNorm A u
        _ = ‖A‖ * ‖u‖ ^ 2 := by rw [norm_smul, Complex.norm_I, one_mul]; ring
    have h3 : ‖A (I • u) u‖ ≤ ‖A‖ * ‖u‖ ^ 2 := by
      calc ‖A (I • u) u‖ ≤ ‖A (I • u)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖A‖ * ‖I • u‖) * ‖u‖ := by gcongr; exact ContinuousLinearMap.le_opNorm A _
        _ = ‖A‖ * ‖u‖ ^ 2 := by rw [norm_smul, Complex.norm_I, one_mul]; ring
    rw [riemannFormOfForm_apply, abs_div, abs_of_pos Real.two_pi_pos]
    calc |(A u (I • u) - A (I • u) u).im| / (2 * π)
        ≤ (‖A u (I • u)‖ + ‖A (I • u) u‖) / (2 * π) := by
          gcongr; exact h1.trans (norm_sub_le _ _)
      _ ≤ (‖A‖ * ‖u‖ ^ 2 + ‖A‖ * ‖u‖ ^ 2) / (2 * π) := by gcongr
      _ = ‖A‖ / π * ‖u‖ ^ 2 := by field_simp; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (‖A‖ / (π * c))
  refine Filter.eventually_atTop.mpr ⟨max M 1, fun m hm ↦ ⟨by omega, fun u hu ↦ ?_⟩⟩
  have hmM : ‖A‖ / (π * c) < (m : ℝ) := hM.trans_le (Nat.cast_le.mpr (le_of_max_le_left hm))
  have hmc : ‖A‖ / π < (m : ℝ) * c := by
    rw [div_lt_iff₀ (mul_pos Real.pi_pos hc)] at hmM
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have h_eq : riemannFormOfForm (m • B - A) (I • u) u =
      (m : ℝ) * riemannFormOfForm B (I • u) u - riemannFormOfForm A (I • u) u := by
    simp only [riemannFormOfForm_apply, _root_.sub_apply, _root_.smul_apply, nsmul_eq_mul,
      ← Complex.ofReal_natCast, Complex.sub_im, Complex.im_ofReal_mul]
    ring
  rw [h_eq, sub_pos]
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  calc riemannFormOfForm A (I • u) u
      ≤ |riemannFormOfForm A (I • u) u| := le_abs_self _
    _ ≤ ‖A‖ / π * ‖u‖ ^ 2 := hA u
    _ < ((m : ℝ) * c) * ‖u‖ ^ 2 := mul_lt_mul_of_pos_right hmc hu2
    _ = (m : ℝ) * (c * ‖u‖ ^ 2) := mul_assoc _ _ _
    _ ≤ (m : ℝ) * riemannFormOfForm B (I • u) u := by gcongr; exact hB_lb u

/-- A positive Riemann form is bounded below by a positive multiple of `‖u‖²` on the diagonal
`(i u, u)`. -/
theorem IsPositive.exists_pos_mul_sq_le [FiniteDimensional ℂ V] (hD : D.IsPositive) :
    ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ D.riemannForm (I • u) u := by
  simpa only [riemannForm_eq_riemannFormOfForm] using
    (isPositive_iff_isPositiveForm.mp hD).exists_pos_mul_sq_le

/-- The sum of two positive Appell–Humbert data is positive. -/
theorem IsPositive.add {D D' : AppellHumbertData L} (hD : D.IsPositive) (hD' : D'.IsPositive) :
    (D + D').IsPositive :=
  isPositive_iff_isPositiveForm.mpr
    (IsPositiveForm.add (isPositive_iff_isPositiveForm.mp hD)
      (isPositive_iff_isPositiveForm.mp hD'))

/-- A positive natural multiple of a positive Appell–Humbert datum is positive. -/
theorem IsPositive.nsmul {D : AppellHumbertData L} (hD : D.IsPositive) {n : ℕ} (hn : n ≠ 0) :
    (n • D).IsPositive :=
  isPositive_iff_isPositiveForm.mpr
    (IsPositiveForm.nsmul (isPositive_iff_isPositiveForm.mp hD) hn)

/-- For a positive Appell–Humbert datum `D` and any datum `A`, `m • D - A` is positive for all
sufficiently large `m : ℕ`. -/
theorem IsPositive.eventually_nsmul_sub [FiniteDimensional ℂ V] {D : AppellHumbertData L}
    (hD : D.IsPositive) (A : AppellHumbertData L) :
    ∀ᶠ m : ℕ in Filter.atTop, m ≠ 0 ∧ (m • D - A).IsPositive := by
  simpa only [isPositive_iff_isPositiveForm, form_sub, form_nsmul] using
    IsPositiveForm.eventually_nsmul_sub (isPositive_iff_isPositiveForm.mp hD) A.form

/-- An Appell–Humbert datum `D` is **ample** (of ample type) if its Riemann form is positive and
its semicharacter has finite order on `L`. -/
structure IsAmple (D : AppellHumbertData L) : Prop where
  /-- The Riemann form of `D` is positive. -/
  isPositive : D.IsPositive
  /-- The semicharacter of `D` has finite order on `L`. -/
  exists_semichar_pow_eq_one : ∃ n ≠ (0 : ℕ), ∀ l : L, D.semichar l ^ n = 1

/-- The sum of two ample Appell–Humbert data is ample. -/
theorem IsAmple.add {D D' : AppellHumbertData L} (hD : D.IsAmple) (hD' : D'.IsAmple) :
    (D + D').IsAmple := by
  obtain ⟨n, hn, hχ⟩ := hD.exists_semichar_pow_eq_one
  obtain ⟨m, hm, hχ'⟩ := hD'.exists_semichar_pow_eq_one
  refine ⟨hD.isPositive.add hD'.isPositive, n * m, mul_ne_zero hn hm, fun l ↦ ?_⟩
  simp only [semichar_add, Pi.mul_apply, mul_pow, pow_mul, hχ l, one_mul]
  rw [pow_right_comm, hχ' l, one_pow]

/-- A positive natural multiple of an ample Appell–Humbert datum is ample. -/
theorem IsAmple.nsmul {D : AppellHumbertData L} (hD : D.IsAmple) {n : ℕ} (hn : n ≠ 0) :
    (n • D).IsAmple := by
  obtain ⟨m, hm, hχ⟩ := hD.exists_semichar_pow_eq_one
  refine ⟨hD.isPositive.nsmul hn, m, hm, fun l ↦ ?_⟩
  rw [semichar_nsmul, Pi.pow_apply, pow_right_comm, hχ l, one_pow]

/-- If `D` and `D'` are ample and `D - D'` is positive, then `D - D'` is ample. -/
theorem IsAmple.sub {D D' : AppellHumbertData L} (hD : D.IsAmple) (hD' : D'.IsAmple)
    (hpos : (D - D').IsPositive) : (D - D').IsAmple := by
  obtain ⟨n, hn, hχ⟩ := hD.exists_semichar_pow_eq_one
  obtain ⟨m, hm, hχ'⟩ := hD'.exists_semichar_pow_eq_one
  refine ⟨hpos, n * m, mul_ne_zero hn hm, fun l ↦ ?_⟩
  simp only [semichar_sub, Pi.div_apply, div_pow, pow_mul, hχ l, one_pow]
  rw [pow_right_comm, hχ' l, one_pow, div_one]

/-- A positive Riemann form is nondegenerate. -/
theorem IsPositive.nondegenerate (hD : D.IsPositive) : D.riemannForm.Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;> by_contra h <;> have := hD.pos h
  · rw [D.riemannForm_swap, hu] at this
    simp at this
  · rw [hu] at this
    exact this.false

/-! ### The parts of the form -/

variable (D)

/-- `Re B (i u, v) = -Im B (v, u)`: the real part of `B` is symmetric and `B` is complex linear in
its second variable. -/
theorem re_form_I_smul (u v : V) : (D.form (I • u) v).re = -(D.form v u).im := by
  rw [D.re_form_comm, (D.form v).map_smul, smul_eq_mul, mul_re, I_re, I_im]
  ring

/-- If `(D.form z z).re = (D.form (I • z) z).im` for every `z ∈ V`, then the Riemann form of `D`
vanishes identically. -/
theorem riemannForm_eq_zero_of_re_eq_im_I_smul {D : AppellHumbertData L}
    (hre : ∀ z : V, (D.form z z).re = (D.form (I • z) z).im) : D.riemannForm = 0 := by
  refine LinearMap.ext₂ fun u v ↦ ?_
  have hpolar := hre (u + I • v)
  have h1 : (D.form (u + I • v) (u + I • v)).re =
      (D.form u u).re - 2 * (D.form u v).im + (D.form (I • v) (I • v)).re := by
    simp only [map_add, _root_.add_apply, map_smul, smul_eq_mul, add_re, add_im, mul_re, I_re,
      I_im, zero_mul, one_mul, zero_sub]
    linarith [D.re_form_I_smul v u]
  have h2 : (D.form (I • (u + I • v)) (u + I • v)).im =
      (D.form (I • u) u).im - 2 * (D.form v u).im - (D.form v v).re := by
    have hI : I • (u + I • v) = I • u - v := by
      rw [smul_add, smul_smul, I_mul_I, neg_one_smul, sub_eq_add_neg]
    rw [hI]
    simp only [map_sub, map_add, _root_.sub_apply, map_smul, smul_eq_mul,
      sub_re, sub_im, add_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    linarith [D.re_form_I_smul u v]
  have h3 : (D.form (I • v) (I • v)).re = -(D.form (I • v) v).im := by
    rw [map_smul, smul_eq_mul, I_mul_re]
  have h_im : (D.form v u).im = (D.form u v).im := by linarith [hre u, hre v, h1, h2, h3]
  rw [riemannForm_apply, sub_im, h_im, sub_self, zero_div, LinearMap.zero_apply,
    LinearMap.zero_apply]

/-- If `D.riemannForm (I • u) u ≤ 0`, then `(D.form (s • u) (s • u)).re ≤ (s * s * D.form u u).re`
for every `s : ℂ`. -/
theorem re_form_smul_le_of_riemannForm_nonpos {D : AppellHumbertData L} {u : V}
    (h_nonpos : D.riemannForm (I • u) u ≤ 0) (s : ℂ) :
    (D.form (s • u) (s • u)).re ≤ (s * s * D.form u u).re := by
  have h_im : (D.form u u).re ≤ (D.form (I • u) u).im := by
    rw [riemannForm_apply, div_nonpos_iff] at h_nonpos
    have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
    have hsub : (D.form u (I • u) - D.form (I • u) u).im ≤ 0 := by
      rcases h_nonpos with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have hIu : (D.form u (I • u)).im = (D.form u u).re := by
      rw [map_smul, smul_eq_mul, I_mul_im]
    rw [sub_im, hIu] at hsub
    linarith
  have h_expand : (s * s * D.form u u).re - (D.form (s • u) (s • u)).re =
      s.im ^ 2 * ((D.form (I • u) u).im - (D.form u u).re) := by
    have hs : s • u = s.re • u + s.im • (I • u) := by
      conv_lhs => rw [← Complex.re_add_im s]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have h1 : D.form (s • u) (s • u) =
        s * (s.re * D.form u u + s.im * D.form (I • u) u) := by
      rw [map_smul, smul_eq_mul, hs, map_add, D.form.map_smul, D.form.map_smul, _root_.add_apply,
        _root_.smul_apply, _root_.smul_apply, Complex.real_smul, Complex.real_smul]
    rw [h1]
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, D.re_form_I_smul u u]
    ring
  linarith [mul_nonneg (sq_nonneg s.im) (sub_nonneg.mpr h_im)]

/-- The **complex bilinear part** `B₁ (u, v) = (B (u, v) - i B (i u, v)) / 2` of the form `B` of an
Appell–Humbert datum. It is symmetric (`TauCeti.AppellHumbertData.complexBilinearPart_comm`). -/
noncomputable def complexBilinearPart : V →L[ℂ] V →L[ℂ] ℂ where
  toFun u := (2 : ℂ)⁻¹ • (D.form u - I • D.form (I • u))
  map_add' u v := by
    simp only [smul_add, map_add]
    module
  map_smul' c u := by
    -- Write `c = a + b i`: the form is real linear in its first variable.
    have hc : c • u = c.re • u + c.im • (I • u) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hIc : I • c • u = c.re • (I • u) - c.im • u := by
      rw [hc, smul_add, smul_comm I c.re u, smul_comm I c.im (I • u), smul_smul I I u, I_mul_I,
        neg_one_smul, smul_neg, sub_eq_add_neg]
    have h1 (v : V) : D.form (c • u) v = c.re * D.form u v + c.im * D.form (I • u) v := by
      rw [hc, map_add, D.form.map_smul c.re u, D.form.map_smul c.im (I • u)]
      simp [Complex.real_smul]
    have h2 (v : V) : D.form (I • c • u) v = c.re * D.form (I • u) v - c.im * D.form u v := by
      rw [hIc, map_sub, D.form.map_smul c.re (I • u), D.form.map_smul c.im u]
      simp [Complex.real_smul]
    ext v
    simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul,
      RingHom.id_apply, h1, h2]
    conv_rhs => rw [← Complex.re_add_im c]
    linear_combination (2⁻¹ * c.im * D.form (I • u) v) * I_sq
  cont := by fun_prop

/-- The defining formula of the complex bilinear part of `B`. -/
theorem complexBilinearPart_apply (u v : V) :
    D.complexBilinearPart u v = (D.form u v - I * D.form (I • u) v) / 2 := by
  simp [complexBilinearPart, div_eq_inv_mul]

/-- The complex bilinear part of `B` is symmetric, as the real part of `B` is. -/
theorem complexBilinearPart_comm (u v : V) :
    D.complexBilinearPart u v = D.complexBilinearPart v u := by
  have hre (u v : V) : (D.form (I • u) v).im = (D.form (I • v) u).im := by
    have h := D.re_form_comm (I • u) (I • v)
    simp only [(D.form _).map_smul, smul_eq_mul, mul_re, I_re, I_im, zero_mul, one_mul,
      zero_sub] at h
    linarith
  rw [complexBilinearPart_apply, complexBilinearPart_apply]
  congr 1
  apply Complex.ext
  · simp only [sub_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add,
      D.re_form_comm u v, hre u v]
  · simp only [sub_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, re_form_I_smul]
    ring

/-- The **Hermitian part** `B - B₁` of the form `B` of an Appell–Humbert datum: it is conjugate
linear in its first variable, and `B - B₁ = π H (·₂, ·₁)` for a Hermitian form `H`. It has the
same Riemann form as `B` (`TauCeti.AppellHumbertData.hermitianPart_sub_hermitianPart`). -/
noncomputable def hermitianPart : V →L[ℝ] V →L[ℂ] ℂ :=
  D.form - D.complexBilinearPart.restrictScalars ℝ

/-- The defining formula of the Hermitian part of `B`. -/
theorem hermitianPart_apply (u v : V) :
    D.hermitianPart u v = D.form u v - D.complexBilinearPart u v := (rfl)

/-- The Hermitian part of `B` has the same Riemann form as `B`:
`(B - B₁) (v, u) - (B - B₁) (u, v) = 2πi E (u, v)`. -/
theorem hermitianPart_sub_hermitianPart (u v : V) :
    D.hermitianPart v u - D.hermitianPart u v = 2 * π * I * D.riemannForm u v := by
  rw [hermitianPart_apply, hermitianPart_apply, D.complexBilinearPart_comm v u, ← D.form_sub_form]
  ring

/-- On the diagonal, the real part of the Hermitian part of `B` is `π E (i u, u)`. -/
theorem re_hermitianPart_self (u : V) : (D.hermitianPart u u).re = π * D.riemannForm (I • u) u := by
  rw [hermitianPart_apply, complexBilinearPart_apply, riemannForm_apply, (D.form u).map_smul,
    smul_eq_mul]
  simp only [sub_re, div_ofNat_re, mul_re, I_re, I_im, sub_im, mul_im]
  field_simp
  ring

/-- The imaginary parts of `B` and of its complex bilinear part agree on the diagonal. -/
theorem im_complexBilinearPart_self (u : V) : (D.complexBilinearPart u u).im = (D.form u u).im := by
  rw [complexBilinearPart_apply, div_ofNat_im, sub_im, mul_im, I_re, I_im, re_form_I_smul]
  ring

end TauCeti.AppellHumbertData
