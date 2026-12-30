/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.Complex.AppellHumbert.Positive
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.AppellHumbert.InvariantMetric

/-!
# Checks for Appell–Humbert data on the Gaussian lattice

On the lattice `L = ℤ + iℤ` in `ℂ`, with the Hermitian form `H (z, w) = z conj(w)` and
`E = Im H`:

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

/-- The Gaussian lattice `ℤ + iℤ` in `ℂ`. -/
def gaussianLattice : Submodule ℤ ℂ where
  carrier := {z | (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b}
  zero_mem' := ⟨⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro z w ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
    exact ⟨⟨a + c, by simp [ha, hc]⟩, b + d, by simp [hb, hd]⟩
  smul_mem' := by
    rintro n z ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨⟨n * a, by simp [ha]⟩, n * b, by simp [hb]⟩

/-- A complex number is in the Gaussian lattice if and only if its real and imaginary parts are
integers. -/
theorem mem_gaussianLattice {z : ℂ} :
    z ∈ gaussianLattice ↔ (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b := Iff.rfl

/-- The function `α (a + b i) = (-1) ^ (a b) exp (2πi (s a + t b))` on the Gaussian lattice. -/
noncomputable def semichar (s t : ℝ) (l : gaussianLattice) : Circle :=
  Circle.exp (π * ((l : ℂ).re * (l : ℂ).im) + 2 * π * (s * (l : ℂ).re + t * (l : ℂ).im))

/-- The defining formula of `semichar`. -/
theorem semichar_def (s t : ℝ) (l : gaussianLattice) :
    semichar s t l =
      Circle.exp (π * ((l : ℂ).re * (l : ℂ).im) + 2 * π * (s * (l : ℂ).re + t * (l : ℂ).im)) :=
  (rfl)

/-- **The Appell–Humbert datum** `(H, α)` on the Gaussian lattice, for `H (z, w) = z conj(w)` and
`α (a + b i) = (-1) ^ (a b) exp (2πi (s a + t b))`. -/
noncomputable def datum (s t : ℝ) : AppellHumbertData gaussianLattice :=
  .ofHermitian (innerSLFlip ℂ) (fun u v ↦ by simp [mul_comm])
    (fun l m ↦ by
      obtain ⟨⟨a, ha⟩, b, hb⟩ := mem_gaussianLattice.1 l.property
      obtain ⟨⟨c, hc⟩, d, hd⟩ := mem_gaussianLattice.1 m.property
      exact ⟨b * c - a * d, by simp [ha, hb, hc, hd]; ring⟩)
    (semichar s t)
    (fun l m n hn ↦ by
      obtain ⟨⟨a, ha⟩, b, hb⟩ := mem_gaussianLattice.1 l.property
      obtain ⟨⟨c, hc⟩, d, hd⟩ := mem_gaussianLattice.1 m.property
      have hn' : (n : ℝ) = b * c - a * d := by
        rw [← hn]
        simp [ha, hb, hc, hd]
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
      simp only [Circle.coe_mul, Circle.coe_zpow, Circle.coe_exp, exp_pi_mul_I])

/-- The semicharacter of the datum is `α`. -/
theorem semichar_datum (s t : ℝ) : (datum s t).semichar = semichar s t :=
  AppellHumbertData.semichar_ofHermitian _ _ _ _ _

/-- The form of the datum is `B (u, z) = π z conj(u)`. -/
theorem form_datum (s t : ℝ) (u z : ℂ) : (datum s t).form u z = π * (z * conj u) :=
  (AppellHumbertData.form_ofHermitian_apply _ _ _ _ _ u z).trans (by simp)

/-- The Riemann form of the datum is `E (u, v) = Im (u conj(v))`; it does not depend on the
semicharacter. -/
theorem riemannForm_datum (s t : ℝ) (u v : ℂ) :
    (datum s t).riemannForm u v = (u * conj v).im :=
  (AppellHumbertData.riemannForm_ofHermitian_apply _ _ _ _ _ u v).trans (by simp)

/-- `E (1, i) = -1`: the form `-E` has the value `1` on the positively oriented pair `(1, i)`. -/
theorem riemannForm_datum_one_I (s t : ℝ) : (datum s t).riemannForm 1 I = -1 := by
  simp [riemannForm_datum]

/-- `E (i, 1) = 1`. -/
theorem riemannForm_datum_I_one (s t : ℝ) : (datum s t).riemannForm I 1 = 1 := by
  simp [riemannForm_datum]

/-- The datum is positive. -/
theorem isPositive_datum (s t : ℝ) : (datum s t).IsPositive :=
  (AppellHumbertData.isPositive_iff _).2 fun u hu ↦ by
    rw [riemannForm_datum, smul_eq_mul, mul_assoc, mul_conj, I_mul_im, ofReal_re]
    exact normSq_pos.2 hu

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
  have h : semichar s t l =
      Circle.exp (2 * π * (s * (l : ℂ).re + t * (l : ℂ).im)) * semichar 0 0 l := by
    simp only [semichar_def, zero_mul, add_zero, mul_zero, ← Circle.exp_add]
    rw [add_comm]
  simp only [AppellHumbertData.factor_def, form_datum, semichar_datum, h, Circle.coe_mul, mul_assoc]

end TauCeti.AppellHumbertExamples
