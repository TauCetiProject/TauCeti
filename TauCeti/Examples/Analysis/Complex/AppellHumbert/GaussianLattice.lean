/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.ComplexLattice
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.AppellHumbert.InvariantMetric

/-!
# Checks for Appell–Humbert data on the Gaussian lattice

The lattice `L = ℤ + iℤ` in `ℂ` has covolume `1`, so its Hermitian form `ZLattice.hermitianForm` is
`H (z, w) = z conj(w)`. With `E = Im H`:

* for real numbers `s` and `t`, the function `α (a + b i) = (-1) ^ (a b) exp (2πi (s a + t b))` is a
  semicharacter for `E`, so `(H, α)` is an Appell–Humbert datum;
* `E (1, i) = -1` and `E (i, 1) = 1`, so the homological polarizing form `-E` takes the value `1` on
  the positively oriented pair `(1, i)`;
* the datum is positive, and the zero datum, that of the trivial line bundle, is not;
* the invariant metric is `exp (-π |z|²)`;
* changing `α` with `H` fixed does not change the Riemann form, and changes the factor of
  automorphy by a unitary character of `L`.
-/

public section

open Complex
open scoped ComplexConjugate Real

namespace TauCeti.AppellHumbertExamples

/-- The Gaussian lattice `ℤ + iℤ` in `ℂ`, the lattice of the period pair `(1, i)`. -/
noncomputable abbrev gaussianLattice : Submodule ℤ ℂ :=
  (PeriodPair.ofReal 1 I one_ne_zero (by simp)).lattice

/-- A complex number is in the Gaussian lattice if and only if its real and imaginary parts are
integers. -/
@[simp]
theorem mem_gaussianLattice {z : ℂ} :
    z ∈ gaussianLattice ↔ (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, by simp⟩, b, by simp⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨a, b, by apply Complex.ext <;> simp [ha, hb]⟩

/-- The Gaussian lattice has covolume `1`. -/
@[simp]
theorem covolume_gaussianLattice : ZLattice.covolume gaussianLattice = 1 := by
  simp [PeriodPair.covolume_lattice]

/-- The function `α (a + b i) = (-1) ^ (a b) exp (2πi (s a + t b))` on the Gaussian lattice. -/
noncomputable def semichar (s t : ℝ) (l : gaussianLattice) : Circle :=
  Circle.exp (π * ((l : ℂ).re * (l : ℂ).im) + 2 * π * (s * (l : ℂ).re + t * (l : ℂ).im))

/-- The defining formula of `semichar`. -/
theorem semichar_def (s t : ℝ) (l : gaussianLattice) :
    semichar s t l =
      Circle.exp (π * ((l : ℂ).re * (l : ℂ).im) + 2 * π * (s * (l : ℂ).re + t * (l : ℂ).im)) :=
  (rfl)

/-- **The semicharacter law** `α (l + m) = (-1) ^ E (l, m) α (l) α (m)` on the Gaussian lattice. -/
theorem isAppellHumbertMultiplier_semichar (s t : ℝ) :
    ZLattice.IsAppellHumbertMultiplier gaussianLattice (semichar s t) := fun l m n hn ↦ by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := mem_gaussianLattice.1 l.property
  obtain ⟨⟨c, hc⟩, d, hd⟩ := mem_gaussianLattice.1 m.property
  have hn' : (n : ℝ) = b * c - a * d := by
    rw [← hn, ZLattice.im_hermitianForm, covolume_gaussianLattice]
    simp only [mul_im, conj_re, conj_im, ha, hb, hc, hd]
    ring
  -- The exponents differ by `2πi a d`.
  have h : semichar s t (l + m) =
      Circle.exp (n * π) * semichar s t l * semichar s t m *
        Circle.exp (2 * π * (a * d : ℤ)) := by
    simp only [semichar_def, ← Circle.exp_add, Submodule.coe_add, add_re, add_im, ha, hb, hc,
      hd, hn']
    congr 1
    push_cast
    ring
  rw [h, Circle.exp_two_pi_mul_int, mul_one, Circle.exp_intCast_mul]
  simp only [Circle.coe_mul, Circle.coe_zpow, Circle.coe_exp, exp_pi_mul_I]

/-- **The Appell–Humbert datum** `(H, α)` on the Gaussian lattice, for `H (z, w) = z conj(w)` and
`α (a + b i) = (-1) ^ (a b) exp (2πi (s a + t b))`. -/
noncomputable def datum (s t : ℝ) : AppellHumbertData gaussianLattice :=
  ZLattice.appellHumbertData gaussianLattice (semichar s t) (isAppellHumbertMultiplier_semichar s t)

/-- The semicharacter of the datum is `α`. -/
@[simp]
theorem semichar_datum (s t : ℝ) : (datum s t).semichar = semichar s t :=
  ZLattice.semichar_appellHumbertData _

/-- The form of the datum is `B (u, z) = π z conj(u)`. -/
@[simp]
theorem form_datum (s t : ℝ) (u z : ℂ) : (datum s t).form u z = π * (z * conj u) := by
  simp [datum, mul_comm z]

/-- The Riemann form of the datum is `E (u, v) = Im (u conj(v))`; it does not depend on the
semicharacter. -/
@[simp]
theorem riemannForm_datum (s t : ℝ) (u v : ℂ) :
    (datum s t).riemannForm u v = (u * conj v).im := by
  rw [datum, ZLattice.riemannForm_appellHumbertData_apply, covolume_gaussianLattice, div_one]

/-- `E (1, i) = -1`: the form `-E` has the value `1` on the positively oriented pair `(1, i)`. -/
theorem riemannForm_datum_one_I (s t : ℝ) : (datum s t).riemannForm 1 I = -1 := by
  simp

/-- `E (i, 1) = 1`. -/
theorem riemannForm_datum_I_one (s t : ℝ) : (datum s t).riemannForm I 1 = 1 := by
  simp

/-- The datum is positive. -/
theorem isPositive_datum (s t : ℝ) : (datum s t).IsPositive :=
  ZLattice.isPositive_appellHumbertData _

/-- The zero datum, which is that of the trivial line bundle, is not positive. -/
theorem not_isPositive_zero : ¬ (0 : AppellHumbertData gaussianLattice).IsPositive := fun h ↦ by
  simpa using h.pos one_ne_zero

/-- **The invariant metric is `exp (-π |z|²)`**: for a theta function `θ` of the datum, the function
`|θ (z)|² exp (-π |z|²)` is periodic for the Gaussian lattice. -/
theorem periodic_norm_sq_mul_exp_datum (s t : ℝ) {θ : ℂ → ℂ} (hθ : θ ∈ (datum s t).thetaSpace)
    (l : gaussianLattice) :
    Function.Periodic (fun z ↦ ‖θ z‖ ^ 2 * Real.exp (-(π * ‖z‖ ^ 2))) l := by
  have h := (datum s t).periodic_norm_sq_mul_exp (l := l)
    (AppellHumbertData.apply_add_of_mem_thetaSpace hθ l)
  simpa only [form_datum, mul_conj, re_ofReal_mul, ofReal_re, normSq_eq_norm_sq] using h

/-- Changing the semicharacter with `H` fixed multiplies the factor of automorphy by the unitary
character `a + b i ↦ exp (2πi (s a + t b))` of the lattice. -/
theorem factor_datum (s t : ℝ) (l : gaussianLattice) (z : ℂ) :
    (datum s t).factor l z =
      Circle.exp (2 * π * (s * (l : ℂ).re + t * (l : ℂ).im)) * (datum 0 0).factor l z := by
  have h : (datum s t).form = (datum 0 0).form := by
    ext u
    simp
  rw [AppellHumbertData.factor_eq_semichar_div_mul_factor_of_form_eq _ _ h, semichar_datum,
    semichar_datum, semichar_def, semichar_def, ← Circle.exp_sub]
  simp

end TauCeti.AppellHumbertExamples
