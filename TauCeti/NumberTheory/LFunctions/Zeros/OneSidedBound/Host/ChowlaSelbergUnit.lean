/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.NumberField.Quadratic.ChowlaSelberg.Conjugate
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Ideal
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

/-!
# The Chowla–Selberg unit of the CM Taylor scale

The integers of the quadratic base `K = ℚ(√-d)` of the host are `ℤ + ℤ ω` with
`ω = (1 + √-d) / 2` (`TauCeti.exists_map_ringOfIntegers_eq_iff_cmOmega`), and the Dedekind zeta
function of `K` is `ζ(s) L(s, (· / d))`
(`TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar`). With these,
the Chowla–Selberg formula for the conjugates of a CM lattice provides one number `u`, a unit at
every ultrametric place, such that `covolume L' · |σ u|² = π e^c · 2π / √d` for every automorphism
`σ` of `ℂ` over `K` and every CM lattice `(L', t', σ a₁)`, where `c` is the quadratic logarithmic
correction `P.jetLogCorrection`. This is the unit in the Taylor scale
`TauCeti.OneSidedBound.Parameters.cmTaylorScale`.

## Main results

* `TauCeti.OneSidedBound.Parameters.exists_covolume_mul_norm_sq_eq_exp_jetLogCorrection`: the
  Chowla–Selberg unit.

## References

The unit is `New.Parameters.chowlaSelbergUnit` in `src/New/Derivatives/Vacuum/TightFrames.lean`,
and its area identity is a step of `New.Parameters.norm_gal_periodFactor_div_mul_areaScale_sq` in
`src/New/Derivatives/Vacuum/IntegralVacuum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). Here it is derived from
`TauCeti.NumberField.exists_covolume_mul_norm_sq_eq`.
-/

public section

open NumberField TauCeti Real

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters)

/-- **The Chowla–Selberg unit of the Taylor scale.** For a CM lattice `(L, t, a₁)` of
discriminant `-d` there is `u`, a unit at every ultrametric place, such that every conjugate
`σ` of `ℂ` over the quadratic base and every CM lattice `(L', t', σ a₁)` satisfy
`covolume L' · ‖σ u‖² = π e^c · 2π / √d`, where `c` is the quadratic logarithmic correction. -/
theorem exists_covolume_mul_norm_sq_eq_exp_jetLogCorrection {L : PeriodPair} {t a₁ : ℂ}
    (hC : L.IsCMLattice P.d t a₁) :
    ∃ u : ℂ, (∀ {F : Type*} [NormedField F] [IsUltrametricDist F] (ι' : ℂ →+* F), ‖ι' u‖ = 1) ∧
      ∀ σ : ℂ ≃ₐ[P.baseField] ℂ, ∀ {L' : PeriodPair} {t' : ℂ},
        L'.IsCMLattice P.d t' (σ a₁) →
          ZLattice.covolume L'.lattice * ‖σ u‖ ^ 2 =
            π * exp P.jetLogCorrection * (2 * π / √(P.d : ℝ)) := by
  have : Fact P.d.Prime := ⟨P.prime_d⟩
  have hd : P.d % 4 = 3 := by have := P.d_mod_eight; omega
  obtain ⟨u, hu₁, hu₂⟩ := TauCeti.NumberField.exists_covolume_mul_norm_sq_eq
    (ι := algebraMap P.baseField ℂ)
    P.prime_d P.discr_baseField P.d_mod_eight
    (exists_map_ringOfIntegers_eq_iff_cmOmega P.finrank_baseField P.discr_baseField hd _) _
    (fun s hs ↦ TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar hd
      P.baseRoot_sq_eq_algebraMap P.adjoin_baseRoot_eq_top hs) hC
  refine ⟨u, hu₁, fun σ L' t' hC' ↦ ?_⟩
  rw [P.jetLogCorrection_def, logDeriv_apply]
  exact hu₂ σ.toRingEquiv (fun x ↦ σ.commutes x) L' t' hC'

end TauCeti.OneSidedBound.Parameters
