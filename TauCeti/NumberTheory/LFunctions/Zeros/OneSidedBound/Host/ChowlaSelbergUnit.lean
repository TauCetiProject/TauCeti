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
import TauCeti.NumberTheory.NumberField.Quadratic.Model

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

/-- `ω = (1 + √-d) / 2` is an algebraic integer when `d ≡ 3 (mod 4)`: it is a root of
`X² - X + (d + 1) / 4`. -/
theorem _root_.TauCeti.isIntegral_cmOmega {d : ℕ} (hd : d % 4 = 3) : IsIntegral ℤ (cmOmega d) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d + 1 = 4 * k := ⟨(d + 1) / 4, by omega⟩
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (k : ℤ), by monicity!, ?_⟩
  have hk' : (d : ℂ) + 1 = 4 * k := by exact_mod_cast hk
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_natCast, map_natCast, cmOmega_sq]
  linear_combination (-1 / 4 : ℂ) * hk'

/-- Every integer of the quadratic base `ℚ(√-d)` is `m + n ω` in `ℂ`, with `m n : ℤ` and
`ω = (1 + √-d) / 2`. -/
theorem exists_coe_ringOfIntegers_baseField_eq (x : 𝓞 P.baseField) :
    ∃ m n : ℤ, ((x : P.baseField) : ℂ) = m + n * cmOmega P.d := by
  have hd := P.d_mod_eight
  have hsq : ¬ IsSquare (-(P.d : ℤ)) := fun ⟨r, hr⟩ ↦ by
    nlinarith [P.prime_d.pos, mul_self_nonneg r]
  have : Fact (¬ IsSquare (-(P.d : ℤ))) := ⟨hsq⟩
  have hsf : Squarefree (-(P.d : ℤ)) :=
    Int.squarefree_natAbs.mp (by simpa using P.prime_d.squarefree)
  have hd4 : -(P.d : ℤ) % 4 = 1 := by omega
  set e := QuadraticAlgebra.sqrtEmbedding (((-(P.d : ℤ)) : ℤ) : ℚ)
  -- `x` is the image of an element `z` of the model `ℚ(√-d)` under `√-d ↦ sqrtRadicand (-d)`.
  have hle : P.baseField ≤ e.fieldRange := by
    rw [baseField_eq_adjoin]
    exact IntermediateField.adjoin_simple_le_iff.mpr
      (e.mem_fieldRange.mpr ⟨QuadraticAlgebra.omega, by
        simpa [e] using QuadraticAlgebra.sqrtEmbedding_omega (((-(P.d : ℤ)) : ℤ) : ℚ)⟩)
  obtain ⟨z, hz⟩ := hle (x : P.baseField).property
  replace hz : e z = ((x : P.baseField) : ℂ) := hz
  have hint : IsIntegral ℤ z := by
    have h := (RingOfIntegers.isIntegral_coe x).map (IntermediateField.val P.baseField)
    rw [IntermediateField.coe_val, ← hz] at h
    exact (isIntegral_algHom_iff (e.restrictScalars ℤ) e.toRingHom.injective).mp h
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ :=
    (QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one hsf hd4 z).mp hint
  refine ⟨m, n, ?_⟩
  rw [← hz, QuadraticAlgebra.sqrtEmbedding_apply, cmOmega_def,
    QuadraticAlgebra.sqrtRadicand_of_nonpos (by push_cast; linarith [P.prime_d.pos])]
  have hre : (z.re : ℂ) = m + z.im := by exact_mod_cast (by linarith : z.re = m + z.im)
  have him : (z.im : ℂ) = n / 2 := by
    rw [eq_div_iff two_ne_zero]
    exact_mod_cast (by linarith : z.im * 2 = n)
  rw [hre, him]
  push_cast [neg_neg]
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
    have hint : IsIntegral ℤ ((1 + P.baseRoot) / 2 : P.baseField) := by
      refine (isIntegral_algHom_iff ((IsScalarTower.toAlgHom ℚ P.baseField ℂ).restrictScalars ℤ)
        (algebraMap P.baseField ℂ).injective).mp ?_
      simpa only [AlgHom.coe_restrictScalars', IsScalarTower.coe_toAlgHom',
        IntermediateField.algebraMap_apply, coe_one_add_baseRoot_div_two] using
        (isIntegral_cmOmega (by have := P.d_mod_eight; omega))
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
