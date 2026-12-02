/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Subinterval
public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection

/-!
# Checks for the scattering data of a Dirac subinterval

Write `a_{s→t}`, `b_{s→t}` for the scattering functions of the translated potential `q(s + ·)` at
time `t - s`, and `E`, `E~` for the Hermite–Biehler functions of `q`.

* **The left endpoint `0`.** Since `E(0) = 1` and `E~(0) = -i`, the subinterval formulas reduce to
  `a_{0→t} = e^{itz} (E + i E~) / 2` and `b_{0→t} = e^{itz} (E - i E~) / 2`
  (`TauCeti.Examples.DiracSubinterval.diracScatteringA_comp_add_zero`,
  `TauCeti.Examples.DiracSubinterval.diracScatteringB_comp_add_zero`).
* **Equal endpoints.** `a_{t→t} = 1` and `b_{t→t} = 0`
  (`TauCeti.Examples.DiracSubinterval.diracScatteringA_comp_add_self`,
  `TauCeti.Examples.DiracSubinterval.diracScatteringB_comp_add_self`); in the Hermite–Biehler
  form the first is `(E E~# - E~ E#) / (2i) = 1`, the determinant identity
  (`TauCeti.Examples.DiracSubinterval.hermiteBiehler_formula_self`).
* **The free case.** For `q = 0`, `a_{s→t} = 1` and `b_{s→t} = 0`
  (`TauCeti.Examples.DiracSubinterval.diracScatteringA_comp_add_zero_potential`,
  `TauCeti.Examples.DiracSubinterval.diracScatteringB_comp_add_zero_potential`), and both sides of
  the subinterval Plancherel identity vanish.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace TauCeti.Examples.DiracSubinterval

variable {q : ℝ → ℂ} {t : ℝ}

/-- For `s = 0`, `a_{0→t} = e^{itz} (E + i E~) / 2`. -/
theorem diracScatteringA_comp_add_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    diracScatteringA (fun u ↦ q (0 + u)) (t - 0) z =
      exp (I * (t * z)) * (diracHermiteBiehler q t z + I * diracHermiteBiehlerDirichlet q t z) /
        2 := by
  rw [diracScatteringA_comp_add_eq_hermiteBiehler hq ⟨le_rfl, ht⟩, diracHermiteBiehler_zero,
    diracHermiteBiehlerDirichlet_zero]
  simp only [map_neg, conj_I, neg_neg, map_one, sub_zero]
  field_simp [I_ne_zero]
  ring_nf
  simp [I_sq]
  ring

/-- For `s = 0`, `b_{0→t} = e^{itz} (E - i E~) / 2`. -/
theorem diracScatteringB_comp_add_zero (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    diracScatteringB (fun u ↦ q (0 + u)) (t - 0) z =
      exp (I * (t * z)) * (diracHermiteBiehler q t z - I * diracHermiteBiehlerDirichlet q t z) /
        2 := by
  rw [diracScatteringB_comp_add_eq_hermiteBiehler hq ⟨le_rfl, ht⟩, diracHermiteBiehler_zero,
    diracHermiteBiehlerDirichlet_zero]
  simp only [sub_zero]
  field_simp [I_ne_zero]
  ring_nf
  simp [I_sq]

/-- For equal endpoints, `a_{t→t} = 1`. -/
theorem diracScatteringA_comp_add_self (z : ℂ) :
    diracScatteringA (fun u ↦ q (t + u)) (t - t) z = 1 := by
  rw [sub_self, diracScatteringA_zero]

/-- For equal endpoints, `b_{t→t} = 0`. -/
theorem diracScatteringB_comp_add_self (z : ℂ) :
    diracScatteringB (fun u ↦ q (t + u)) (t - t) z = 0 := by
  rw [sub_self, diracScatteringB_zero]

/-- For equal endpoints the Hermite–Biehler form of `a_{t→t}` is `(E E~# - E~ E#) / (2i) = 1`. -/
theorem hermiteBiehler_formula_self (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    exp (I * ((t - t : ℝ) * z)) *
        (diracHermiteBiehler q t z * conj (diracHermiteBiehlerDirichlet q t (conj z)) -
          diracHermiteBiehlerDirichlet q t z * conj (diracHermiteBiehler q t (conj z))) /
        (2 * I) = 1 := by
  rw [← diracScatteringA_comp_add_eq_hermiteBiehler hq ⟨ht, le_rfl⟩,
    diracScatteringA_comp_add_self]

/-- The determinant identity `E E~# - E~ E# = 2i` recovered from `a_{t→t} = 1`. -/
example (hq : IntegrableOn q (Icc 0 t)) (ht : 0 ≤ t) (z : ℂ) :
    diracHermiteBiehler q t z * conj (diracHermiteBiehlerDirichlet q t (conj z)) -
      diracHermiteBiehlerDirichlet q t z * conj (diracHermiteBiehler q t (conj z)) = 2 * I := by
  have h := hermiteBiehler_formula_self hq ht z
  rw [sub_self, ofReal_zero, zero_mul, mul_zero, exp_zero, one_mul,
    div_eq_one_iff_eq (mul_ne_zero two_ne_zero I_ne_zero)] at h
  exact h

/-- In the free case, `a_{s→t} = 1`. -/
theorem diracScatteringA_comp_add_zero_potential (s t : ℝ) (z : ℂ) :
    diracScatteringA (fun u ↦ (0 : ℝ → ℂ) (s + u)) (t - s) z = 1 :=
  diracScatteringA_zero_potential _ _

/-- In the free case, `b_{s→t} = 0`. -/
theorem diracScatteringB_comp_add_zero_potential (s t : ℝ) (z : ℂ) :
    diracScatteringB (fun u ↦ (0 : ℝ → ℂ) (s + u)) (t - s) z = 0 :=
  diracScatteringB_zero_potential _ _

/-- In the free case both sides of the subinterval Plancherel identity vanish. -/
example (s t : ℝ) :
    ∫ x : ℝ, Real.log ‖diracScatteringA (fun u ↦ (0 : ℝ → ℂ) (s + u)) (t - s) x‖ =
      Real.pi / 2 * ∫ r in s..t, ‖(0 : ℝ → ℂ) r‖ ^ 2 := by
  simp_rw [diracScatteringA_comp_add_zero_potential]
  simp

end TauCeti.Examples.DiracSubinterval
