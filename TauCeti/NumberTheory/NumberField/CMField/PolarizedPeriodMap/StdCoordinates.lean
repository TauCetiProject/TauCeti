/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.AnalyticFamily
public import TauCeti.NumberTheory.NumberField.CMType.PeriodMap.StdCoordinates

/-!
# Standard coordinates on a theta torus

A theta torus `Y = (β_Y, Q, B)` on `V` (`TauCeti.PolarizedPeriodMap.IsThetaTorus`) is a polarized
period map for `(g, ℓ)` with `ℓ` a negative reflection. Its period map `Q` gives complex
coordinates `V ≅ (ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` (`TauCeti.CMType.StdCoordinates`) in which `c ∈ E`
acts by `φ₀(c)`, `conj φ₀(c)` and `φ(c)`; the construction, which does not use the polarization, is
`TauCeti.CMType.IsPeriodMap.exists_std_equiv`.

## Main results

* `TauCeti.PolarizedPeriodMap.IsThetaTorus.exists_std_equiv`: the complex coordinates above.

## References

* Adapted from the field `exists_std_equiv` of `New.ThetaTori.ThetaTorus` in
  `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  where the coordinates are part of the data of a theta torus; here they are constructed.
-/

public section

open Matrix NumberField

namespace TauCeti.PolarizedPeriodMap

open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Standard coordinates on a theta torus.** A theta torus has complex coordinates
`V ≅ (ℂ × ℂⁿ⁻¹) × ∏_{φ ≠ φ₀} ℂⁿ` in which `c ∈ E` acts by `φ₀(c)`, `conj φ₀(c)` and `φ(c)`. -/
theorem IsThetaTorus.exists_std_equiv {x : PolarizedPeriodMap D g ℓ V} (hx : x.IsThetaTorus) :
    ∃ e : V ≃ₗ[ℂ] Φ.StdCoordinates φ₀ n, ∀ (c : E) (v : V),
      e (x.scalarAction c v) =
        (((φ₀ : E →+* ℂ) c * (e v).1.1, star ((φ₀ : E →+* ℂ) c) • (e v).1.2),
          fun φ : {φ : Φ // φ ≠ φ₀} ↦ ((φ : Φ) : E →+* ℂ) c • (e v).2 φ) := by
  obtain ⟨e, he⟩ := x.isPeriodMap.exists_std_equiv hx.isNegReflection
  refine ⟨e, fun c v ↦ ?_⟩
  rw [← he, ← coe_scalarAction, ContinuousLinearMap.coe_coe]

end TauCeti.PolarizedPeriodMap
