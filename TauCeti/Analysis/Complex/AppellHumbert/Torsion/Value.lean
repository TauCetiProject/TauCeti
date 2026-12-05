/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Sizes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Torsion values of theta functions for Appell–Humbert data

For an Appell–Humbert datum `D` on a complex normed space `V` with subgroup `L`, the **torsion
value** of a function `f : V → ℂ` at `u ∈ V` is `D.torsionValue f u := D.twistedTranslate u f 0`,
which equals `exp (-(D.form u u / 2)) * f u` (`TauCeti.AppellHumbertData.torsionValue_eq`). Its
valuation at a torsion point `x ∈ L.torsionPoints` is `thetaSize L v D.form f x`
(`TauCeti.AppellHumbertData.valuation_torsionValue_eq_thetaSize`).

This file proves the multiplicativity of `torsionValue` under addition and `ℕ`-scaling of
Appell–Humbert data (`torsionValue_add`, `torsionValue_nsmul`), its Heisenberg transformation law
under twisted translation (`torsionValue_twistedTranslate`), and the invariance of its valuation
under twisted translation by a torsion point (`valuation_torsionValue_twistedTranslate`).

## Provenance

Adapted and generalized from `New.CMLattice.torsionValue`, `torsionValue_eq`, `torsionValue_mul`,
`torsionValue_pow`, `torsionValue_twistedTranslate`, and `norm_torsionValue_twistedTranslate` in
`grh-lean` (commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
file `grh/src/Lib/CM/Integrality/TorsionValues.lean`), generalized from `CMLattice` over `ℂ` and
`ℂ_[p]` to arbitrary `TauCeti.AppellHumbertData L` and arbitrary valuations `Valuation ℂ Γ₀`.
-/

public noncomputable section

open Complex Submodule
open scoped NNReal Real

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-- The value at `0` of the twisted translate of `f` by `u` for the Appell–Humbert datum `D`. -/
def torsionValue (D : AppellHumbertData L) (f : V → ℂ) (u : V) : ℂ :=
  D.twistedTranslate u f 0

/-- Unfolding lemma for `TauCeti.AppellHumbertData.torsionValue`. -/
theorem torsionValue_def (D : AppellHumbertData L) (f : V → ℂ) (u : V) :
    D.torsionValue f u = D.twistedTranslate u f 0 :=
  (rfl)

/-- Explicit formula: `D.torsionValue f u = exp (-(D.form u u / 2)) * f u`. -/
theorem torsionValue_eq (D : AppellHumbertData L) (f : V → ℂ) (u : V) :
    D.torsionValue f u = exp (-(D.form u u / 2)) * f u := by
  simp [torsionValue_def, twistedTranslate_apply]

/-- Adding Appell–Humbert data multiplies torsion values of products of functions. -/
theorem torsionValue_add (D₁ D₂ : AppellHumbertData L) (f g : V → ℂ) (u : V) :
    (D₁ + D₂).torsionValue (f * g) u = D₁.torsionValue f u * D₂.torsionValue g u := by
  simp only [torsionValue_eq, form_add, add_apply, Pi.mul_apply, add_div, neg_add, exp_add]
  ring

/-- Scaling an Appell–Humbert datum by `k : ℕ` raises the torsion value of `f ^ k` to the
`k`-th power. -/
theorem torsionValue_nsmul (D : AppellHumbertData L) (k : ℕ) (f : V → ℂ) (u : V) :
    (k • D).torsionValue (f ^ k) u = D.torsionValue f u ^ k := by
  simp only [torsionValue_eq, form_nsmul, smul_apply, nsmul_eq_mul, Pi.pow_apply, mul_pow,
    ← exp_natCast_mul]
  ring_nf

/-- Twisting `f` by `v` shifts the torsion value at `u` to `u + v` up to the Heisenberg phase
`exp (-(π * I * D.riemannForm u v))`. -/
theorem torsionValue_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ) (u v : V) :
    D.torsionValue (D.twistedTranslate v f) u =
      exp (-(π * I * D.riemannForm u v)) * D.torsionValue f (u + v) := by
  rw [torsionValue_def, torsionValue_def, twistedTranslate_twistedTranslate, Pi.smul_apply,
    smul_eq_mul]

/-- At a torsion point `x`, the valuation of `D.torsionValue f x` is `thetaSize L v D.form f x`. -/
theorem valuation_torsionValue_eq_thetaSize (v : Valuation ℂ ℝ≥0) (D : AppellHumbertData L)
    (f : V → ℂ) (x : L.torsionPoints) :
    v (D.torsionValue f x) = thetaSize L v D.form f x := by
  rw [torsionValue_def, thetaSize_eq_valuation_twistedTranslate]

/-- For torsion points `u, v ∈ L.torsionPoints`, the Heisenberg phase relating the torsion values
of `D.twistedTranslate v f` at `u` and `f` at `u + v` is a root of unity, so every valuation takes
the same value on both. -/
theorem valuation_torsionValue_twistedTranslate {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    (val : Valuation ℂ Γ₀) (D : AppellHumbertData L) (f : V → ℂ) {u v : V}
    (hu : u ∈ L.torsionPoints) (hv : v ∈ L.torsionPoints) :
    val (D.torsionValue (D.twistedTranslate v f) u) = val (D.torsionValue f (u + v)) := by
  obtain ⟨m, hm, hmu⟩ := Submodule.mem_torsionPoints_iff.mp hu
  obtain ⟨n, hn, hnv⟩ := Submodule.mem_torsionPoints_iff.mp hv
  have hpow : exp (-(π * I * D.riemannForm u v)) ^ (2 * m * n) = 1 := by
    rw [← exp_natCast_mul]
    have hmul : ((2 * m * n : ℕ) : ℂ) * -(π * I * D.riemannForm u v) =
        -((2 * π * D.riemannForm (m • u) (n • v) : ℝ) : ℂ) * I := by
      simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    rw [hmul, neg_mul, exp_neg, ← Circle.coe_exp,
      D.circleExp_two_pi_mul_riemannForm_eq_one ⟨m • u, hmu⟩ ⟨n • v, hnv⟩,
      Circle.coe_one, inv_one]
  rw [torsionValue_twistedTranslate, map_mul,
    val.map_eq_one_of_pow_eq_one (mul_ne_zero (mul_ne_zero two_ne_zero hm) hn) hpow, one_mul]

end TauCeti.AppellHumbertData
