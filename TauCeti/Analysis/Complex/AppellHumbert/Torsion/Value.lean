/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Sizes

/-!
# Torsion values of theta functions for Appell–Humbert data

For an Appell–Humbert datum `D` on a complex normed space `V` with subgroup `L`, the **torsion
value** of a function `f : V → ℂ` at `u ∈ V` is `D.torsionValue f u := D.twistedTranslate u f 0`,
which equals `exp (-(D.form u u / 2)) * f u` (`TauCeti.AppellHumbertData.torsionValue_eq`). Its
valuation at a torsion point `x ∈ L.torsionPoints` is `thetaSize L v D.form f x`
(`TauCeti.AppellHumbertData.thetaSize_eq_valuation_torsionValue`).

This file proves the multiplicativity of `torsionValue` under addition and `ℕ`-scaling of
Appell–Humbert data (`torsionValue_add_mul`, `torsionValue_nsmul_pow`, `torsionValue_nsmul`) and
its Heisenberg transformation law under twisted translation (`torsionValue_twistedTranslate`), and
its pull-back along a complex linear endomorphism pulling one form back to the other
(`torsionValue_comp`).
Combined with `thetaSize_eq_valuation_torsionValue`, the invariance of valuations of torsion values
under twisted translation by a torsion point is
`TauCeti.AppellHumbertData.thetaSize_twistedTranslate`.

## Provenance

Adapted and generalized from `New.CMLattice.torsionValue`, `torsionValue_eq`, `torsionValue_mul`,
`torsionValue_pow`, and `torsionValue_twistedTranslate` in
`grh/src/Lib/CM/Integrality/TorsionValues.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `CMLattice` over `ℂ` and `ℂ_[p]` to arbitrary `TauCeti.AppellHumbertData L`.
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
@[simp]
theorem torsionValue_add_mul (D₁ D₂ : AppellHumbertData L) (f g : V → ℂ) (u : V) :
    (D₁ + D₂).torsionValue (f * g) u = D₁.torsionValue f u * D₂.torsionValue g u := by
  simpa only [torsionValue_def, Pi.mul_apply] using congrFun (D₁.twistedTranslate_mul D₂ u f g) 0

/-- The torsion value of `f ^ k` for `k • D` equals the `k`-th power of the torsion value of `f`
for `D`. -/
@[simp]
theorem torsionValue_nsmul_pow (D : AppellHumbertData L) (k : ℕ) (f : V → ℂ) (u : V) :
    (k • D).torsionValue (f ^ k) u = D.torsionValue f u ^ k := by
  simpa only [torsionValue_def, Pi.pow_apply] using congrFun (D.twistedTranslate_pow u f k) 0

/-- Scaling the datum by `n` multiplies the torsion value of `f` at `u` by the `n`-th power of the
torsion value of the constant function `1`. -/
theorem torsionValue_nsmul (D : AppellHumbertData L) (n : ℕ) (f : V → ℂ) (u : V) :
    (n • D).torsionValue f u = D.torsionValue 1 u ^ n * f u := by
  simp only [torsionValue_eq, form_nsmul, _root_.smul_apply, Pi.one_apply, mul_one,
    ← exp_natCast_mul]
  simp only [nsmul_eq_mul]
  congr 2
  ring

/-- Twisting `f` by `v` shifts the torsion value at `u` to `u + v` up to the Heisenberg phase
`exp (-(π * I * D.riemannForm u v))`. -/
theorem torsionValue_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ) (u v : V) :
    D.torsionValue (D.twistedTranslate v f) u =
      exp (-(π * I * D.riemannForm u v)) * D.torsionValue f (u + v) := by
  rw [torsionValue_def, torsionValue_def, twistedTranslate_twistedTranslate, Pi.smul_apply,
    smul_eq_mul]

/-- Torsion values pull back along a continuous complex linear endomorphism `g`: for data `D` and
`D'` on possibly different subgroups `L` and `L'`, if `g` pulls the form of `D'` back to the form
of `D` (`ContinuousLinearMap.pullbackForm`), then the torsion value of `f ∘ g` at `u` for `D` is
the torsion value of `f` at `g u` for `D'`. -/
theorem torsionValue_comp {L' : Submodule ℤ V} {D : AppellHumbertData L}
    {D' : AppellHumbertData L'} {g : V →L[ℂ] V}
    (hg : D'.form.pullbackForm g = D.form) (f : V → ℂ) (u : V) :
    D.torsionValue (f ∘ g) u = D'.torsionValue f (g u) := by
  rw [torsionValue_eq, torsionValue_eq, ← hg, ContinuousLinearMap.pullbackForm_apply,
    Function.comp_apply]

/-- The size `thetaSize L v D.form f` at a torsion point `x` is the valuation of the torsion value
`D.torsionValue f x`. -/
theorem thetaSize_eq_valuation_torsionValue {v : Valuation ℂ ℝ≥0} (D : AppellHumbertData L)
    (f : V → ℂ) (x : L.torsionPoints) :
    thetaSize L v D.form f x = v (D.torsionValue f x) := by
  rw [torsionValue_def, thetaSize_eq_valuation_twistedTranslate]

end TauCeti.AppellHumbertData
