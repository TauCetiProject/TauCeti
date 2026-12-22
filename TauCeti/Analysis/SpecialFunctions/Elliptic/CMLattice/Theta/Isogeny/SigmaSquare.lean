/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Integrality
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.IntegralCoefficients
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The pullback of `σ²` under a CM self-isogeny

Let `(L, t, a₁)` be a CM lattice for a squarefree `d ≡ 7 mod 8` (`PeriodPair.IsCMLattice`), and let
`ι : ℂ →+* K` be a ring homomorphism into an ultrametric normed field `K`. Write `σ` for the
reduced sigma function of `L`, `θ = L.translatedTheta t`, `x = L.translatedX t`,
`y = L.translatedY t a₁` and `𝒪⟦y⟧` for
`PowerSeries.substSubring (Subring.unitClosedBall K) ((taylorSeries y 0).map ι)`, and let
`z ↦ α z` (`α ≠ 0`) be a self-isogeny of `L` of degree `ν`.

* `PeriodPair.IsCMLattice.exists_taylorSeries_reducedSigma_sq_comp_mul_eq`: the Taylor series of
  `σ (α z) ^ 2` at `0` is `θ ^ (2 ν) R (x)` for a polynomial `R` of degree at most `ν` whose
  coefficients are integral at `ι`, and some coefficient of `R` is a unit at `ι`. The unit comes
  from the torsion value of `σ (α z) ^ 2` at `t / α`, which is that of `σ²` at `t`, a unit.
* `PeriodPair.IsCMLattice.exists_rescale_map_taylorSeries_translatedX_mul_sq_eq_aeval`: hence,
  through `ι`, `x (α z) · u ^ 2 = R (x)` for a series `u ∈ 𝒪⟦y⟧` with constant coefficient `1`.

`PeriodPair.IsCMLattice.exists_rescale_map_taylorSeries_translatedX_mul_sq_eq_aeval` is the input
of the bound by `ν` on the order modulo the maximal ideal of the rescaled series `y (α z)` in `y`,
the inseparable degree of `α`.

## Provenance

Adapted from `New.CMLattice.exists_norm_coeff_eq_one` and `New.CMLattice.exists_rescale_sigma_sq_eq`
(the first theorem), and from `New.CMLattice.taylorVia_sigma_sq` (`σ² = x θ²`, here
`PeriodPair.IsNormalizedPointed.taylorSeries_monomialSection`) and the first steps of
`New.CMLattice.insepDegree_le` (the second theorem), in
`src/Lib/CM/FormalGroup/InseparableDegree.lean` of leanprover-community/riemann-hypothesis
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC). There they are stated over
`ℂ_[p]` for the integers of `ℚ(√-d)`; here over any ultrametric normed field, for every nonzero
self-isogeny of the lattice.
-/

public section

open Complex PowerSeries TauCeti
open scoped Polynomial Pointwise

namespace PeriodPair.IsCMLattice

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The pullback of `σ²` under a CM self-isogeny.** If `z ↦ α z` (`α ≠ 0`) is a self-isogeny of
degree `ν` of a CM lattice `L`, the Taylor series of `σ (α z) ^ 2` at `0` is `θ ^ (2 ν) R (x)`
for a polynomial `R` of degree at most `ν` with coefficients integral at `ι`, one of which is a
unit at `ι`. -/
theorem exists_taylorSeries_reducedSigma_sq_comp_mul_eq (h : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {α : ℂ} {ν : ℕ}
    (hiso : ZLattice.IsIsogeny L.lattice L.lattice α ν) (hα : α ≠ 0) :
    ∃ R : ℂ[X], (∀ i, ‖ι (R.coeff i)‖ ≤ 1) ∧ (∀ i, R.coeff i ≠ 0 → i ≤ ν) ∧
      (∃ i ≤ ν, ‖ι (R.coeff i)‖ = 1) ∧
      taylorSeries (fun z ↦ L.reducedSigma (α * z) ^ 2) 0 =
        taylorSeries (L.translatedTheta t) 0 ^ (2 * ν) *
          Polynomial.aeval (taylorSeries (L.translatedX t) 0) R := by
  have hP := h.isNormalizedPointed
  have hdisc := h.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι
  have hσ : L.monomialSection t a₁ 0 1 0 = L.reducedSigma ^ 2 :=
    funext fun z ↦ by simp [Pi.pow_apply]
  have hmem := L.reducedSigma_sq_mem_thetaSpace hP.two_mul_mem
  have hint (u : ℂ) (n : ℕ) (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L.lattice) :
      ‖ι ((2 • ZLattice.sigmaSignData L.lattice).torsionValue (L.reducedSigma ^ 2) u)‖ ≤ 1 := by
    simpa [hσ, AppellHumbertData.torsionValue_def] using
      hP.norm_twistedTranslate_monomialSection_zero_le_one ι hdisc hn hnu 0 1 0
  obtain ⟨R, hR_int, hR_deg, hR_eq, hR_taylor⟩ :=
    hP.exists_integral_expansion_of_even ι hdisc
      (h.isCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny h.isCMPoint hd hiso hmem)
      (fun z ↦ by simp [mul_neg, reducedSigma_neg])
      (fun _ _ hn hnu ↦ norm_map_torsionValue_comp_mul_le_one hiso ι hint hn hnu)
  rw [show 2 * ν / 2 = ν by omega] at hR_eq
  refine ⟨R, hR_int, fun i hi ↦ by have := hR_deg i hi; omega, ?_, by simpa using hR_taylor⟩
  have htor : ((2 * ν : ℕ) : ℂ) * (t / α) ∈ L.lattice := by
    convert hiso.natCast_mul_div_mem hP.two_mul_mem using 1
    push_cast
    ring
  -- Expand the torsion value along `R`; the largest term carries a unit coefficient.
  let m (i : ℕ) : ℂ := ((2 * ν) • ZLattice.sigmaSignData L.lattice).torsionValue
    (L.monomialSection t a₁ (2 * ν - 2 * i) i 0) (t / α)
  have hsum : (2 • ZLattice.sigmaSignData L.lattice).torsionValue (L.reducedSigma ^ 2) t =
      ∑ i ∈ Finset.range (ν + 1), R.coeff i * m i := by
    have hval := torsionValue_comp_mul_of_isIsogeny hiso 2 (L.reducedSigma ^ 2) (t / α)
    rw [mul_div_cancel₀ t hα] at hval
    rw [← hval, hR_eq]
    simp only [m, AppellHumbertData.torsionValue_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hν : ν ≠ 0 := hiso.degree_ne_zero hα
  have hm_le (i : ℕ) (hi : i ≤ ν) : ‖ι (m i)‖ ≤ 1 := by
    have h1 := hP.norm_twistedTranslate_monomialSection_zero_le_one ι hdisc
      (by positivity) htor (2 * ν - 2 * i) i 0
    rwa [show 2 * ν - 2 * i + 2 * i + 3 * 0 = 2 * ν by omega,
      ← AppellHumbertData.torsionValue_def] at h1
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    Finset.nonempty_range_add_one (fun j ↦ ι (R.coeff j * m j))
  have hi_le : i ≤ ν := Finset.mem_range_succ_iff.1 hi
  refine ⟨i, hi_le, (hR_int i).antisymm ?_⟩
  calc
    1 = ‖∑ j ∈ Finset.range (ν + 1), ι (R.coeff j * m j)‖ := by
      rw [← map_sum, ← hsum, hP.norm_map_torsionValue_reducedSigma_pow_eq_one ι 2]
    _ ≤ ‖ι (R.coeff i)‖ * ‖ι (m i)‖ := by rwa [← norm_mul, ← map_mul]
    _ ≤ ‖ι (R.coeff i)‖ := mul_le_of_le_one_right (norm_nonneg _) (hm_le i hi_le)

/-- **`x (α z)` against a polynomial in `x`.** If `z ↦ α z` (`α ≠ 0`) is a self-isogeny of degree
`ν` of a CM lattice `L`, then through `ι` the series `x (α z) · u ^ 2` equals `R (x)` for a series
`u ∈ 𝒪⟦y⟧` with constant coefficient `1` and a polynomial `R` of degree at most `ν` with
coefficients integral at `ι`, one of which is a unit at `ι`. The series `u` is the one of
`exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul`, with `θ (α z) = θ ^ ν u`. -/
theorem exists_rescale_map_taylorSeries_translatedX_mul_sq_eq_aeval (h : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {α : ℂ} {ν : ℕ}
    (hiso : ZLattice.IsIsogeny L.lattice L.lattice α ν) (hα : α ≠ 0) :
    ∃ R : ℂ[X], (∀ i, ‖ι (R.coeff i)‖ ≤ 1) ∧ (∀ i, R.coeff i ≠ 0 → i ≤ ν) ∧
      (∃ i ≤ ν, ‖ι (R.coeff i)‖ = 1) ∧
      ∃ u ∈ PowerSeries.substSubring (Subring.unitClosedBall K)
          ((taylorSeries (L.translatedY t a₁) 0).map ι)
          (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
            ι).constantCoeff_y,
        constantCoeff u = 1 ∧
        ((taylorSeries (L.translatedX t) 0).map ι).rescale (ι α) * u ^ 2 =
          (Polynomial.aeval (taylorSeries (L.translatedX t) 0) R).map ι := by
  obtain ⟨R, hR_int, hR_deg, hR_unit, hT⟩ :=
    h.exists_taylorSeries_reducedSigma_sq_comp_mul_eq hd hsq ι hiso hα
  obtain ⟨u, hu, hθ⟩ :=
    h.exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul h.isCMPoint hd hsq ι hiso
  have hθ₀ : constantCoeff ((taylorSeries (L.translatedTheta t) 0).map ι) = 1 := by
    rw [PowerSeries.constantCoeff_map, constantCoeff_taylorSeries,
      L.translatedTheta_zero h.isNormalizedPointed.notMem, map_one]
  have hu₀ : constantCoeff u = 1 := by
    have e := congrArg (coeff 0) hθ
    simp only [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
      map_pow, hθ₀, one_pow] at e
    exact e.symm
  have hσ : L.monomialSection t a₁ 0 1 0 = L.reducedSigma ^ 2 :=
    funext fun z ↦ by simp [Pi.pow_apply]
  have hσ₂ : taylorSeries (L.reducedSigma ^ 2) 0 =
      taylorSeries (L.translatedTheta t) 0 ^ 2 * taylorSeries (L.translatedX t) 0 := by
    simpa [hσ] using h.isNormalizedPointed.taylorSeries_monomialSection 0 1 0
  have han : AnalyticAt ℂ (L.reducedSigma ^ 2) 0 :=
    (L.differentiable_reducedSigma.pow 2).analyticAt 0
  refine ⟨R, hR_int, hR_deg, hR_unit, u, hu, hu₀, ?_⟩
  have hunit : IsUnit ((taylorSeries (L.translatedTheta t) 0).map ι) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hθ₀]; exact isUnit_one)
  refine (hunit.pow (2 * ν)).mul_left_cancel ?_
  calc
    _ = (((taylorSeries (L.translatedTheta t) 0).map ι).rescale (ι α)) ^ 2 *
        ((taylorSeries (L.translatedX t) 0).map ι).rescale (ι α) := by
      rw [hθ]
      ring
    _ = ((taylorSeries (L.reducedSigma ^ 2) 0).map ι).rescale (ι α) := by
      rw [hσ₂, map_mul, map_pow, map_mul, map_pow]
    _ = (taylorSeries (fun z ↦ L.reducedSigma (α * z) ^ 2) 0).map ι := by
      rw [PowerSeries.rescale_map, ← taylorSeries_comp_mul_left_zero han]
      simp only [Pi.pow_apply]
    _ = _ := by
      rw [hT, map_mul, map_pow]

end PeriodPair.IsCMLattice
