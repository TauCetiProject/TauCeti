/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.HilbertModular.Siegel.Sum
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.LinearAlgebra.Submodule.Zeta.Semilinear
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.HilbertModular.Siegel.DirichletSeries
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.LFunctions.DedekindZeta.FunctionalEquation
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.QuadraticOrder.Field
import TauCeti.NumberTheory.QuadraticOrder.Zeta

/-!
# Siegel's formula for `ζ_K(-1)` of a real quadratic field

Let `K` be a real quadratic field of discriminant `D`. Siegel's formula is

`ζ_K(-1) = (1 / 60) ∑ σ₁((D - b²) / 4)`,

the sum running over the integers `b` with `b² < D` and `b ≡ D mod 2`. The right side is the
rational number `TauCeti.HilbertModular.siegelZetaMinusOne D`. The formula is proved for the
continued Dedekind zeta function `TauCeti.LFunctions.dedekindZetaC K`, and hence for every
meromorphic continuation of the Dirichlet series `NumberField.dedekindZeta K` that is analytic at
`-1`.

The formula comes from the value of `ζ_K(2)`. Write `𝓞 K ≃ QuadraticAlgebra ℤ a b` with
`b² + 4 a = D`, let `r(n)` be the number of `u` modulo `n` with `u² = a + b u`, and put
`R = ∑ r(n) / n²`. Counting the ideals of `𝓞 K` gives `ζ_K(2) = ζ(4) R = π⁴ R / 90`, and Siegel's
divisor sum is `S = D ^ (3 / 2) R / 6`. So `D ^ (3 / 2) ζ_K(2) = π⁴ S / 15`, and the functional
equation `ζ_K(-1) = D ^ (3 / 2) ζ_K(2) / (4 π⁴)` gives `ζ_K(-1) = S / 60`.

Since also `ζ_K(-1) = B₂,χ_D / 24`, where `B₂,χ_D` is the second generalized Bernoulli number of the
quadratic character of `K` (`TauCeti.LFunctions.dedekindZetaC_neg_one`), the formula evaluates
`B₂,χ_D` for every fundamental discriminant `D > 1`.

## Main results

* `TauCeti.HilbertModular.dedekindZetaC_neg_one_eq_siegelZetaMinusOne`: Siegel's formula for the
  continued Dedekind zeta function.
* `TauCeti.HilbertModular.dedekindZeta_neg_one_eq_siegel`: Siegel's formula for any meromorphic
  continuation of the Dirichlet series that is analytic at `-1`.
* `TauCeti.HilbertModular.dedekindZeta_two_eq_siegelDivisorSum`: the value
  `ζ_K(2) = π⁴ S / (15 D ^ (3 / 2))`.
* `TauCeti.HilbertModular.generalizedBernoulli_two_eq_mul_siegelZetaMinusOne`: the value
  `B₂,χ_D = 2 S / 5`, for a fundamental discriminant `D > 1`.

## References

* C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*, Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II (1969), 87–102.
* D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic
  field*, Enseign. Math. (2) **22** (1976), 55–95, §3.
* G. van der Geer, *Hilbert Modular Surfaces*, Springer (1988), Chapter IV, §2.
-/

public section

open NumberField
open scoped ENNReal Real

namespace TauCeti.HilbertModular

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- The real part of `ζ_K(2)`, for a real quadratic field `K` of discriminant `D`, satisfies
`D ^ (3 / 2) ζ_K(2) = π⁴ S / 15`, where `S` is Siegel's divisor sum of `D`. -/
private theorem rpow_mul_dedekindZeta_two_re (hK : Module.finrank ℚ K = 2) :
    ((discr K).natAbs : ℝ) ^ (3 / 2 : ℝ) * (dedekindZeta K 2).re =
      π ^ 4 / 15 * siegelDivisorSum (discr K).natAbs := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hpos : 0 < discr K := (InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr K).mp (by simp)
  have hD : ((discr K).natAbs : ℤ) = discr K := Int.natAbs_of_nonneg hpos.le
  have hsq : ¬ IsSquare (discr K).natAbs := by
    rw [← Int.isSquare_natCast_iff, hD]
    exact QuadraticField.not_isSquare_discr K
  -- Both `S` and `ζ_K(2)` are multiples of the same series over the roots of `u² = a + b u`.
  obtain ⟨e⟩ := QuadraticField.nonempty_algEquiv_quadraticAlgebra_int K
  have hS := siegelDivisorSum_eq_mul_tsum_card_root
    ((QuadraticAlgebra.discr_ediv_emod (discr_emod_four_eq_zero_or_one K)).trans hD.symm) hsq
  have hζ4 : ∑' m : ℕ+, ((m : ℕ) : ℝ≥0∞)⁻¹ ^ (2 * 2) = ENNReal.ofReal (π ^ 4 / 90) := by
    have h : HasSum (fun m : ℕ+ ↦ ((m : ℕ) : ℝ)⁻¹ ^ (2 * 2)) (π ^ 4 / 90) := by
      rw [hasSum_pnat_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹ ^ (2 * 2))]
      simpa using hasSum_zeta_four
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h.summable]
    refine tsum_congr fun m ↦ ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast m.pos),
      ENNReal.ofReal_natCast]
  have hζ := submoduleZeta_eq_ofReal_dedekindZeta_re (K := K) le_rfl
  rw [e.toRingEquiv.submoduleZeta_self_eq,
    QuadraticAlgebra.submoduleZeta_eq_tsum_mul_tsum_card_root, hζ4, Nat.cast_ofNat] at hζ
  have hζ₀ : 0 ≤ (dedekindZeta K 2).re := by
    simpa using (dedekindZeta_re_pos (K := K) one_lt_two).le
  have h : ENNReal.ofReal (((discr K).natAbs : ℝ) ^ (3 / 2 : ℝ) / 6 * (dedekindZeta K 2).re) =
      ENNReal.ofReal (π ^ 4 / 90 * siegelDivisorSum (discr K).natAbs) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← hζ,
      ENNReal.ofReal_natCast, hS, mul_left_comm]
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
  linear_combination 6 * h

/-- **The value `ζ_K(2)` of a real quadratic field.** If `K` is a real quadratic field of
discriminant `D`, then `ζ_K(2) = π⁴ S / (15 D ^ (3 / 2))`, where `S = ∑ σ₁((D - b²) / 4)` is
Siegel's divisor sum, over the integers `b` with `b² < D` and `b ≡ D mod 2`. For `K = ℚ(√5)` the
value is `2 π⁴ / (75 √5)`. -/
theorem dedekindZeta_two_eq_siegelDivisorSum (hK : Module.finrank ℚ K = 2) :
    dedekindZeta K 2 = π ^ 4 * siegelDivisorSum (discr K).natAbs /
      (15 * ((discr K).natAbs : ℂ) ^ (3 / 2 : ℂ)) := by
  have hD : ((discr K).natAbs : ℂ) ^ (3 / 2 : ℂ) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, discr_ne_zero]
  have hζ : ((dedekindZeta K 2).re : ℂ) = dedekindZeta K 2 := by
    simpa using dedekindZeta_ofReal_re (K := K) 2
  have h := congrArg ((↑) : ℝ → ℂ) (rpow_mul_dedekindZeta_two_re hK)
  push_cast [Complex.ofReal_cpow (Nat.cast_nonneg _), hζ] at h
  rw [eq_div_iff (mul_ne_zero (by norm_num) hD)]
  linear_combination 15 * h

/-- **Siegel's formula.** For a real quadratic field `K` of discriminant `D`, the continued
Dedekind zeta function satisfies `ζ_K(-1) = (1 / 60) ∑ σ₁((D - b²) / 4)`, the sum running over the
integers `b` with `b² < D` and `b ≡ D mod 2`. -/
theorem dedekindZetaC_neg_one_eq_siegelZetaMinusOne (hK : Module.finrank ℚ K = 2) :
    LFunctions.dedekindZetaC K (-1) = (siegelZetaMinusOne (discr K).natAbs : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hD : ((discr K).natAbs : ℂ) ^ (3 / 2 : ℂ) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, discr_ne_zero]
  rw [LFunctions.dedekindZetaC_neg_one_of_isTotallyReal, hK, Int.abs_eq_natAbs, Int.cast_natCast,
    dedekindZeta_two_eq_siegelDivisorSum hK, siegelZetaMinusOne_def]
  push_cast
  field

/-- **Siegel's formula for an arbitrary continuation.** Let `K` be a real quadratic field of
discriminant `D`, and let `ζ` be a meromorphic function on the plane that is analytic at `-1` and
agrees with the Dirichlet series of `ζ_K` on `Re s > 1`. Then
`ζ(-1) = (1 / 60) ∑ σ₁((D - b²) / 4)`, the sum running over the integers `b` with `b² < D` and
`b ≡ D mod 2`.

Analyticity at `-1` cannot be dropped: changing the value of `ζ` at `-1` alone keeps it meromorphic
and does not affect its values on `Re s > 1`. -/
theorem dedekindZeta_neg_one_eq_siegel (hK : Module.finrank ℚ K = 2) (ζ : ℂ → ℂ)
    (hζ : MeromorphicOn ζ Set.univ) (hregular : AnalyticAt ℂ ζ (-1))
    (hagree : ∀ s : ℂ, 1 < s.re → ζ s = dedekindZeta K s) :
    ζ (-1) = (siegelZetaMinusOne (discr K).natAbs : ℂ) := by
  rw [← dedekindZetaC_neg_one_eq_siegelZetaMinusOne hK]
  exact eq_of_meromorphic_of_eqOn_halfPlane (σ := 1) (meromorphicOn_univ.mp hζ)
    (LFunctions.meromorphic_dedekindZetaC K)
    (fun s hs ↦ (hagree s hs).trans (LFunctions.dedekindZetaC_eq_dedekindZeta K hs).symm)
    hregular (LFunctions.analyticAt_dedekindZetaC K (by norm_num))

open Multiquadratic in
/-- **The second generalized Bernoulli number of a real quadratic character.** For a fundamental
discriminant `D > 1` with quadratic character `χ_D`, `B₂,χ_D = (2 / 5) ∑ σ₁((D - b²) / 4)`, the sum
running over the integers `b` with `b² < D` and `b ≡ D mod 2`; that is, `B₂,χ_D` is `24` times the
Siegel value.

The hypothesis `1 < D` cannot be dropped: for `D = 1` the left side is `1 / 6` and the right side is
`0`, while for `D = -4` the left side is `0` and the right side is `2 / 5`. -/
theorem generalizedBernoulli_two_eq_mul_siegelZetaMinusOne {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (h1 : 1 < D) :
    haveI := hD.neZero_natAbs
    (fundamentalDiscriminantCharCast ℚ D hD).generalizedBernoulli 2 =
      24 * siegelZetaMinusOne D.natAbs := by
  -- `D` is the discriminant of the real quadratic field `ℚ(√D)`
  obtain ⟨K, _, _, hK, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ discr K = D := by
    have : Fact (¬ IsSquare D) := ⟨Rat.isSquare_intCast_iff.not.mp (hD.not_isSquare_rat h1.ne')⟩
    exact ⟨QuadraticAlgebra ℚ (D : ℚ) 0, inferInstance, inferInstance,
      Algebra.IsQuadraticExtension.finrank_eq_two ℚ _,
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD⟩
  have : IsTotallyReal K := .of_zero_lt_discr (by omega) (by omega)
  have h := (LFunctions.dedekindZetaC_neg_one hK).symm.trans
    (dedekindZetaC_neg_one_eq_siegelZetaMinusOne hK)
  rw [Rat.cast_inj] at h
  linear_combination 24 * h

end TauCeti.HilbertModular
