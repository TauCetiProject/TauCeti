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
which equals `exp (-(D.form u u / 2)) * f u` (`TauCeti.AppellHumbertData.torsionValue_eq`). Since
`torsionValue` unfolds by `rfl`, its valuation at a torsion point `x ∈ L.torsionPoints` is
`thetaSize L v D.form f x` by `TauCeti.AppellHumbertData.thetaSize_eq_valuation_twistedTranslate`.

This file proves the multiplicativity of `torsionValue` under addition and `ℕ`-scaling of
Appell–Humbert data (`torsionValue_add_mul`, `torsionValue_nsmul_pow`), its Heisenberg
transformation law under twisted translation (`torsionValue_twistedTranslate`), and the invariance
of its valuation under twisted translation by a torsion point
(`valuation_torsionValue_twistedTranslate`).

## Provenance

Adapted and generalized from `New.CMLattice.torsionValue`, `torsionValue_eq`, `torsionValue_mul`,
`torsionValue_pow`, `torsionValue_twistedTranslate`, and `norm_torsionValue_twistedTranslate` in
`grh/src/Lib/CM/Integrality/TorsionValues.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `CMLattice` over `ℂ` and `ℂ_[p]` to arbitrary `TauCeti.AppellHumbertData L` and
arbitrary valuations `Valuation ℂ Γ₀`.
-/

public noncomputable section

open Complex Submodule
open scoped Real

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

/-- Twisting `f` by `v` shifts the torsion value at `u` to `u + v` up to the Heisenberg phase
`exp (-(π * I * D.riemannForm u v))`. -/
theorem torsionValue_twistedTranslate (D : AppellHumbertData L) (f : V → ℂ) (u v : V) :
    D.torsionValue (D.twistedTranslate v f) u =
      exp (-(π * I * D.riemannForm u v)) * D.torsionValue f (u + v) := by
  rw [torsionValue_def, torsionValue_def, twistedTranslate_twistedTranslate, Pi.smul_apply,
    smul_eq_mul]

/-- For torsion points `u, v ∈ L.torsionPoints`, the Heisenberg phase relating the torsion values
of `D.twistedTranslate v f` at `u` and `f` at `u + v` is a root of unity, so every valuation takes
the same value on both. -/
@[simp]
theorem valuation_torsionValue_twistedTranslate {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    (D : AppellHumbertData L) (val : Valuation ℂ Γ₀) (f : V → ℂ) {u v : V}
    (hu : u ∈ L.torsionPoints) (hv : v ∈ L.torsionPoints) :
    val (D.torsionValue (D.twistedTranslate v f) u) = val (D.torsionValue f (u + v)) := by
  rw [torsionValue_twistedTranslate, map_mul,
    valuation_exp_neg_pi_mul_I_riemannForm_eq_one (v := val) D ⟨u, hu⟩ ⟨v, hv⟩, one_mul]

end TauCeti.AppellHumbertData
