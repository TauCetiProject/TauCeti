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
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Quadratic.EmbeddingBound
import TauCeti.NumberTheory.NumberField.IntegralSqrt

/-!
# The Chowla–Selberg unit of the CM Taylor scale

The integers of the quadratic base `K = ℚ(√-d)` of the host are `ℤ + ℤ ω` with
`ω = (1 + √-d) / 2`, and the Dedekind zeta function of `K` is `ζ(s) L(s, (· / d))`. With these,
the Chowla–Selberg formula for the conjugates of a CM lattice provides one number `u`, a unit at
every ultrametric place, such that `covolume L' · |σ u|² = π e^c · 2π / √d` for every automorphism
`σ` of `ℂ` over `K` and every CM lattice `(L', t', σ a₁)`, where `c` is the quadratic logarithmic
correction `P.jetLogCorrection`. This is the unit in the Taylor scale
`TauCeti.OneSidedBound.Parameters.cmTaylorScale`.

## Main results

* `TauCeti.OneSidedBound.Parameters.exists_algebraMap_ringOfIntegers_baseField_iff`: the integers
  of the quadratic base are the numbers `m + n ω`.
* `TauCeti.OneSidedBound.Parameters.dedekindZeta_baseField_eq`: `ζ_K(s) = ζ(s) L(s, (· / d))`
  for `Re s > 1`.
* `TauCeti.OneSidedBound.Parameters.exists_covolume_mul_norm_sq_eq_jetLogCorrection`: the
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

/-- Every integer of the quadratic base `ℚ(√-d)` is `m + n ω` in `ℂ`, with `m n : ℤ` and
`ω = (1 + √-d) / 2`. -/
theorem exists_coe_ringOfIntegers_baseField_eq (x : 𝓞 P.baseField) :
    ∃ m n : ℤ, ((x : P.baseField) : ℂ) = m + n * cmOmega P.d := by
  have hd := P.d_mod_eight
  have h := QuadraticOrder.apply_coe_mem_complexOrder P.finrank_baseField
    (by rw [P.discr_baseField]; omega) (algebraMap P.baseField ℂ) x
  rw [QuadraticOrder.mem_complexOrder_iff, P.discr_baseField,
    complexGenerator_eq_cmOmega_sub (by omega)] at h
  obtain ⟨m, k, hmk⟩ := h
  refine ⟨m - k * ((P.d + 1) / 2 : ℕ), k, ?_⟩
  rw [IntermediateField.algebraMap_apply] at hmk
  rw [hmk, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

/-- In `ℂ`, the element `(1 + √-d) / 2` of the quadratic base is `ω`. -/
theorem coe_one_add_baseRoot_div_two :
    (((1 + P.baseRoot) / 2 : P.baseField) : ℂ) = cmOmega P.d := by
  have h : (-(P.d : ℚ) : ℝ) ≤ 0 := by push_cast; linarith [P.prime_d.pos]
  rw [cmOmega_def, IntermediateField.coe_div, IntermediateField.coe_add, coe_baseRoot,
    QuadraticAlgebra.sqrtRadicand_of_nonpos (by exact_mod_cast h)]
  push_cast [neg_neg]
  rfl

/-- The integers of the quadratic base are exactly the numbers `m + n ω` with `m n : ℤ`. -/
theorem exists_algebraMap_ringOfIntegers_baseField_iff (z : ℂ) :
    (∃ y : 𝓞 P.baseField, algebraMap P.baseField ℂ y = z) ↔
      ∃ m n : ℤ, z = m + n * cmOmega P.d := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨m, n, h⟩ := P.exists_coe_ringOfIntegers_baseField_eq y
    exact ⟨m, n, h⟩
  · rintro ⟨m, n, rfl⟩
    have hint : IsIntegral ℤ ((1 + P.baseRoot) / 2 : P.baseField) :=
      isIntegral_one_add_div_two_of_sq_eq P.baseRoot_sq_eq_algebraMap
        (by have := P.d_mod_eight; omega)
    refine ⟨m + n * ⟨_, hint⟩, ?_⟩
    rw [← P.coe_one_add_baseRoot_div_two]
    -- the coercion from the integers of the base is its algebra map
    change algebraMap P.baseField ℂ (algebraMap (𝓞 P.baseField) P.baseField (m + n * ⟨_, hint⟩)) = _
    simp only [map_add, map_intCast, IntermediateField.algebraMap_apply]
    rfl

/-- The Dedekind zeta function of the quadratic base is `ζ(s) L(s, (· / d))` for `Re s > 1`. -/
theorem dedekindZeta_baseField_eq [NeZero P.d] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta P.baseField s = riemannZeta s * DirichletCharacter.LFunction
      ((quadraticChar (ZMod P.d)).ringHomComp (Int.castRingHom ℂ)) s := by
  have : Fact P.d.Prime := ⟨P.prime_d⟩
  rw [TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction P.finrank_baseField hs,
    DirichletCharacter.LFunction_eq_LSeries _ hs, DirichletCharacter.LFunction_eq_LSeries _ hs]
  congr 2
  funext n
  have h := P.fundamentalDiscriminantChar_discr_baseField_eq_legendreSym n
  simp only [Int.cast_natCast] at h
  simp only [MulChar.ringHomComp_apply, h, legendreSym, Int.cast_natCast]

/-- **The Chowla–Selberg unit of the Taylor scale.** For a CM lattice `(L, t, a₁)` of
discriminant `-d` there is `u`, a unit at every ultrametric place, such that every conjugate
`σ` of `ℂ` over the quadratic base and every CM lattice `(L', t', σ a₁)` satisfy
`covolume L' · ‖σ u‖² = π e^c · 2π / √d`, where `c` is the quadratic logarithmic correction. -/
theorem exists_covolume_mul_norm_sq_eq_jetLogCorrection {L : PeriodPair} {t a₁ : ℂ}
    (hC : L.IsCMLattice P.d t a₁) :
    ∃ u : ℂ, (∀ {F : Type*} [NormedField F] [IsUltrametricDist F] (ι' : ℂ →+* F), ‖ι' u‖ = 1) ∧
      ∀ σ : ℂ ≃ₐ[P.baseField] ℂ, ∀ {L' : PeriodPair} {t' : ℂ},
        L'.IsCMLattice P.d t' (σ a₁) →
          ZLattice.covolume L'.lattice * ‖σ u‖ ^ 2 =
            π * exp P.jetLogCorrection * (2 * π / √(P.d : ℝ)) := by
  have : NeZero P.d := ⟨P.prime_d.ne_zero⟩
  obtain ⟨u, hu₁, hu₂⟩ := TauCeti.NumberField.exists_covolume_mul_norm_sq_eq
    (ι := algebraMap P.baseField ℂ)
    P.prime_d P.discr_baseField P.d_mod_eight P.exists_algebraMap_ringOfIntegers_baseField_iff
    _ (fun s hs ↦ P.dedekindZeta_baseField_eq hs) hC
  refine ⟨u, hu₁, fun σ L' t' hC' ↦ ?_⟩
  rw [P.jetLogCorrection_def, logDeriv_apply]
  exact hu₂ σ.toRingEquiv (fun x ↦ σ.commutes x) L' t' hC'

end TauCeti.OneSidedBound.Parameters
