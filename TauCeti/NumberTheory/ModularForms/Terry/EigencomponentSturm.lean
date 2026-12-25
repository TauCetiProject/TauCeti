/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.VectorValued.SturmBound

/-!
# Sturm comparison in shifted eigencomponents

This file implements the eigencomponent conversion in
`TauCetiRoadmap/VectorValuedModularFunctions/README.md`, Section 4.2.  If the original strict
width is `w`, the principal-congruence width is `N = t w`, and the normalized translation shift
has integral residue `uⱼ = t rⱼ`, then the original coefficient with index `n` occurs at the
common-width exponent `ℓ = t n + uⱼ`.  All other exponents in coordinate `j` have coefficient
zero.

`TauCeti.EigencomponentSturm.eq_of_shifted_sturm_bound` feeds that exact conversion into the
native `TauCeti.VectorValuedModularForm.eq_of_sturm_bound`; it introduces no second automorphy
predicate or scalar weak-form proof.
-/

public section

open Function UpperHalfPlane ModularForm CongruenceSubgroup Asymptotics Matrix
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Manifold

namespace TauCeti.EigencomponentSturm

public noncomputable section

/-- Transport coefficients from the original strict width to the common width.  Coordinate `j`
is supported on the residue class `u j` modulo `t`. -/
def shiftedCoefficientVector {d : ℕ} (t : ℕ) (u : Fin d → ℤ)
    (b : Fin d → ℤ → ℂ) (ell : ℤ) : Fin d → ℂ :=
  fun j ↦ if (t : ℤ) ∣ ell - u j then b j ((ell - u j) / (t : ℤ)) else 0

@[simp] theorem shiftedCoefficientVector_apply_of_dvd {d : ℕ} (t : ℕ)
    (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (ell : ℤ) (j : Fin d)
    (hdiv : (t : ℤ) ∣ ell - u j) :
    shiftedCoefficientVector t u b ell j = b j ((ell - u j) / (t : ℤ)) := by
  simp [shiftedCoefficientVector, hdiv]

@[simp] theorem shiftedCoefficientVector_apply_of_not_dvd {d : ℕ} (t : ℕ)
    (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (ell : ℤ) (j : Fin d)
    (hdiv : ¬(t : ℤ) ∣ ell - u j) :
    shiftedCoefficientVector t u b ell j = 0 := by
  simp [shiftedCoefficientVector, hdiv]

/-- At the supported common-width exponent `ℓ = t n + uⱼ`, the original coefficient is recovered
without truncating negative indices. -/
theorem shiftedCoefficientVector_apply_integerLift {d : ℕ} {t : ℕ}
    (ht : t ≠ 0) (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (n : ℤ) (j : Fin d) :
    shiftedCoefficientVector t u b ((t : ℤ) * n + u j) j = b j n := by
  simp [shiftedCoefficientVector, ht]

/-- Strict-width data for transport to the width of `Γ(N)`. -/
structure DiagonalCuspLift (N d : ℕ) where
  /-- The original positive strict width. -/
  width : ℕ
  width_pos : 0 < width
  /-- The positive enlargement factor. -/
  factor : ℕ
  factor_pos : 0 < factor
  commonWidth : N = factor * width
  /-- The integral common-width residue `uⱼ = t rⱼ`. -/
  residue : Fin d → ℤ

/-- A diagonal translation gauge at the original strict width. -/
structure DiagonalPeriodicGauge {d N : ℕ} (S : DiagonalCuspLift N d)
    (F : ℍ → Fin d → ℂ) where
  /-- The normalized translation shift in each eigencomponent. -/
  shift : Fin d → ℝ
  residue_spec : ∀ j, (S.factor : ℝ) * shift j = S.residue j
  translate : ∀ j τ, F ((S.width : ℝ) +ᵥ τ) j =
    Complex.exp (2 * Real.pi * Complex.I * shift j) * F τ j
  gauge_meromorphic : ∀ j, MeromorphicAt
    (UpperHalfPlane.cuspFunction S.width
      (TauCeti.UpperHalfPlane.exponentGauge S.width (shift j) (fun τ ↦ F τ j))) 0

/-- The gauged eigencomponent is periodic at the original strict width. -/
theorem DiagonalPeriodicGauge.gauge_periodic
    {d N : ℕ} {S : DiagonalCuspLift N d} {F : ℍ → Fin d → ℂ}
    (D : DiagonalPeriodicGauge S F) (j : Fin d) :
    Periodic (TauCeti.UpperHalfPlane.exponentGauge S.width (D.shift j) (fun τ ↦ F τ j) ∘
      UpperHalfPlane.ofComplex) (S.width : ℝ) := by
  exact (TauCeti.UpperHalfPlane.periodic_exponentGauge_comp_ofComplex_iff
    (by exact_mod_cast S.width_pos.ne')).mpr (D.translate j)

/-- Coefficients of the periodic gauge at the original strict width. -/
def DiagonalPeriodicGauge.gaugeCoefficient
    {d N : ℕ} {S : DiagonalCuspLift N d} {F : ℍ → Fin d → ℂ}
    (D : DiagonalPeriodicGauge S F) (j : Fin d) (n : ℤ) : ℂ :=
  (TauCeti.UpperHalfPlane.laurentQExpansion S.width
    (TauCeti.UpperHalfPlane.exponentGauge S.width (D.shift j) (fun τ ↦ F τ j))).coeff n

/-- Enlarging the period gives the residue-class Laurent series at common width `N`. -/
theorem DiagonalPeriodicGauge.laurentQExpansion_coordinate
    {d N : ℕ} {S : DiagonalCuspLift N d} {F : ℍ → Fin d → ℂ}
    (D : DiagonalPeriodicGauge S F) (j : Fin d) :
    TauCeti.UpperHalfPlane.laurentQExpansion N (fun τ ↦ F τ j) =
      HahnSeries.single (S.residue j) 1 *
        LaurentSeries.expand ℂ (S.factor.toPNat S.factor_pos)
          (TauCeti.UpperHalfPlane.laurentQExpansion S.width
            (TauCeti.UpperHalfPlane.exponentGauge S.width (D.shift j)
              (fun τ ↦ F τ j))) := by
  let t : ℕ+ := S.factor.toPNat S.factor_pos
  have ht : (t : ℕ) = S.factor := rfl
  have hNreal : (N : ℝ) = (S.factor : ℝ) * (S.width : ℝ) := by
    exact_mod_cast S.commonWidth
  rw [hNreal]
  simpa only [TauCeti.UpperHalfPlane.exponentGauge_zero_exponent, ht] using
    TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul_exponentGauge
      (h := (S.width : ℝ)) (r := (D.shift j : ℂ)) (s := 0) (t := t)
      (d := S.residue j) (by exact_mod_cast S.width_pos)
      (D.gauge_periodic j) (D.gauge_meromorphic j)
      (by simpa [t, Nat.toPNat] using congrArg Complex.ofReal (D.residue_spec j))

/-- The common-width Laurent coefficient is exactly the shifted eigencomponent coefficient. -/
theorem DiagonalPeriodicGauge.laurentQExpansion_coeff
    {d N : ℕ} {S : DiagonalCuspLift N d} {F : ℍ → Fin d → ℂ}
    (D : DiagonalPeriodicGauge S F) (ell : ℤ) (j : Fin d) :
    (TauCeti.UpperHalfPlane.laurentQExpansion N (fun τ ↦ F τ j)).coeff ell =
      shiftedCoefficientVector S.factor S.residue D.gaugeCoefficient ell j := by
  rw [D.laurentQExpansion_coordinate j, LaurentSeries.coeff_single_mul_expand]
  have hfactor : ((S.factor.toPNat S.factor_pos : ℕ+) : ℤ) = (S.factor : ℤ) := rfl
  simp only [shiftedCoefficientVector, DiagonalPeriodicGauge.gaugeCoefficient, hfactor]

/-- **Sturm comparison in shifted eigencomponents.** The finite equalities are stated in the
original eigencomponent indices and transported by `ℓ = t n + uⱼ`; the native vector-valued
Sturm theorem supplies the comparison on `Γ(N)`. -/
theorem eq_of_shifted_sturm_bound
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ} [NeZero N] {k : ℤ}
    (m : ℕ) (ρ : Γ →* GL (Fin d) ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (F G : ℍ → Fin d → ℂ) (SF SG : DiagonalCuspLift N d)
    (DF : DiagonalPeriodicGauge SF F) (DG : DiagonalPeriodicGauge SG G)
    (hFhol : ∀ j, MDiff (fun τ ↦ F τ j))
    (hGhol : ∀ j, MDiff (fun τ ↦ G τ j))
    (hFaut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      ((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ = ((ρ γ).val *ᵥ F τ) j)
    (hGaut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      ((fun z ↦ G z j) ∣[k] (γ : SL(2, ℤ))) τ = ((ρ γ).val *ᵥ G τ) j)
    (hFgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty] fun τ : ℍ ↦ Real.exp (C * τ.im))
    (hGgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ G τ j) ∣[k] g) =O[atImInfty] fun τ : ℍ ↦ Real.exp (C * τ.im))
    (hpole : ∀ (j : Fin d) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ F τ j - G τ j) * discriminant ^ m) ∣[k + 12 * (m : ℤ)] g))
    (hcoeff : ∀ (ell : ℤ), -(m : ℤ) * N ≤ ell →
      ell ≤ ((((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12 : ℕ) : ℤ) - m * N →
      shiftedCoefficientVector SF.factor SF.residue DF.gaugeCoefficient ell =
        shiftedCoefficientVector SG.factor SG.residue DG.gaugeCoefficient ell) :
    F = G := by
  apply VectorValuedModularForm.eq_of_sturm_bound m ρ hΓ hker
    hFhol hGhol hFaut hGaut hFgrowth hGgrowth hpole
  intro j ell hell hell'
  rw [DF.laurentQExpansion_coeff ell j, DG.laurentQExpansion_coeff ell j]
  exact congrFun (hcoeff ell hell hell') j

end

end EigencomponentSturm

end TauCeti

