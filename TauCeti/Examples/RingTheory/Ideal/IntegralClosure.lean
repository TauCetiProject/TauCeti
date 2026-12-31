/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.Ideal.Reduction
public import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder

import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.Ideal.IntegralClosure.PowersOfGenerators
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Ideal.AssociatedGraded
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.SquaresOfVariables
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries

/-!
# The integral closure of `(x², y²)`

In a polynomial ring `k[x, y]` over a reduced ring `k` the integral closure of `(x², y²)` is
`(x, y)²`. Over every nontrivial commutative ring `k` the closure lies strictly between the ideal
and its radical: `x y` lies in the closure but not in the ideal, and `x` lies in the radical but
not in the closure. Moreover the principal ideal `(x²)` is not a reduction of `(x², y²)`, although
`(x², y²)` is a reduction of `(x, y)²`.

In the power series ring `k⟦x, y⟧` over a field, with maximal ideal `𝔪` and `I = (x², y²)`, the
closures of all powers are `(Iⁿ)‾ = 𝔪²ⁿ`. Hence `(Iⁿ⁺¹)‾ = Iⁿ I‾` and `(I‾)ⁿ = (Iⁿ)‾` for every
`n`, while `I‾ ≠ I`: the exponent `1` in `(Iⁿ⁺¹)‾ = Iⁿ I‾` cannot be replaced by `0`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Corollary 1.2.5 and
  Proposition 5.3.4 (reductions, and the stability of integral closures of powers).
-/

public section

open Ideal

namespace TauCeti.IntegralClosureSquares

namespace MvPowerSeries

open IsLocalRing _root_.MvPowerSeries

/-- The monomial `x y` does not lie in the ideal `(x², y²)` of `k⟦x, y⟧`, for every nontrivial
commutative ring `k`. -/
theorem X_mul_X_notMem_span_sq (k : Type*) [CommRing k] [Nontrivial k] :
    X 0 * X 1 ∉ (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)) := by
  intro h
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp h
  -- compare the coefficients of `x y`
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have ha := X_pow_dvd_iff.mp (dvd_mul_left (X (0 : Fin 2) ^ 2) a) e (by simp [e])
  have hb := X_pow_dvd_iff.mp (dvd_mul_left (X (1 : Fin 2) ^ 2) b) e (by simp [e])
  have h1 : coeff e (X 0 * X 1 : MvPowerSeries (Fin 2) k) = 1 := by
    simp [e, X, monomial_mul_monomial]
  rw [← hab, map_add, ha, hb, add_zero] at h1
  exact zero_ne_one h1

variable (k : Type*) [Field k]

/-- For `I = (x², y²)` in `k⟦x, y⟧`, the integral closure of `Iⁿ` is `𝔪²ⁿ`. -/
theorem integralClosure_span_sq_pow (n : ℕ) :
    ((span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)) ^ n).integralClosure =
      maximalIdeal (MvPowerSeries (Fin 2) k) ^ (2 * n) := by
  simpa [Fin.range_fin_two fun i ↦ (X i : MvPowerSeries (Fin 2) k) ^ 2] using
    integralClosure_span_range_pow_pow_eq_pow
      (maximalIdeal_eq_span_range_X (σ := Fin 2) (k := k)).symm two_ne_zero n

/-- The ideals `(x², y²)` and `𝔪²` of `k⟦x, y⟧` have the same integral closure. -/
theorem integralClosure_span_sq_eq_integralClosure_maximalIdeal_sq :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).integralClosure =
      (maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2).integralClosure := by
  have h := integralClosure_span_sq_pow k 1
  rw [pow_one, mul_one] at h
  rw [← h, Ideal.integralClosure_idem]

/-- For `I = (x², y²)` in `k⟦x, y⟧`, `(Iⁿ⁺¹)‾ = Iⁿ I‾` for every `n`. -/
theorem integralClosure_span_sq_pow_add_one (n : ℕ) :
    ((span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)) ^ (n + 1)).integralClosure =
      span {X 0 ^ 2, X 1 ^ 2} ^ n *
        (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).integralClosure := by
  simpa [Fin.range_fin_two fun i ↦ (X i : MvPowerSeries (Fin 2) k) ^ 2] using
    integralClosure_span_range_pow_pow_add (d := 2) (k := 1)
      (maximalIdeal_eq_span_range_X (σ := Fin 2) (k := k)).symm (by simp) n

/-- For `I = (x², y²)` in `k⟦x, y⟧`, `(I‾)ⁿ = (Iⁿ)‾` for every `n`. -/
theorem pow_integralClosure_span_sq (n : ℕ) :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).integralClosure ^ n =
      ((span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)) ^ n).integralClosure := by
  have h := integralClosure_span_sq_pow k 1
  rw [pow_one, mul_one] at h
  rw [h, integralClosure_span_sq_pow, pow_mul]

/-- The ideal `(x², y²)` of `k⟦x, y⟧` is not integrally closed. -/
theorem integralClosure_span_sq_ne :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).integralClosure ≠
      span {X 0 ^ 2, X 1 ^ 2} := by
  have h := integralClosure_span_sq_pow k 1
  rw [pow_one, mul_one] at h
  refine fun heq ↦ X_mul_X_notMem_span_sq k ?_
  rw [← heq, h, pow_two]
  exact mul_mem_mul (X_mem_maximalIdeal 0) (X_mem_maximalIdeal 1)

end MvPowerSeries

namespace MvPolynomial

open _root_.MvPolynomial

variable (k : Type*) [CommRing k]

/-- The ideal `(x², y²)` of `k[x, y]` is a reduction of `(x, y)²`. -/
theorem isReductionOf_span_sq :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) k)).IsReductionOf
      (idealOfVars (Fin 2) k ^ 2) := by
  simpa [Fin.range_fin_two fun i ↦ (X i : MvPolynomial (Fin 2) k) ^ 2] using
    isReductionOf_span_range_pow (X : Fin 2 → MvPolynomial (Fin 2) k) two_ne_zero

/-- The integral closure of `(x², y²)` in `k[x, y]` is `(x, y)²`, for a reduced ring `k`. -/
theorem integralClosure_span_sq [IsReduced k] :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) k)).integralClosure =
      idealOfVars (Fin 2) k ^ 2 := by
  simpa [Fin.range_fin_two fun i ↦ (X i : MvPolynomial (Fin 2) k) ^ 2] using
    integralClosure_span_range_pow_pow_eq_pow (f := X) (I := idealOfVars (Fin 2) k) rfl
      two_ne_zero 1

/-- The monomial `x y` is integral over `(x², y²)`, over every commutative ring `k`. -/
theorem X_mul_X_mem_integralClosure_span_sq :
    X 0 * X 1 ∈ (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) k)).integralClosure := by
  refine mem_integralClosure_of_pow_mem_pow two_ne_zero ?_
  rw [mul_pow, pow_two (span _)]
  exact mul_mem_mul (subset_span (by simp)) (subset_span (by simp))

variable [Nontrivial k]

/-- The monomial `x y` does not lie in `(x², y²)`. -/
theorem X_mul_X_notMem_span_sq :
    X 0 * X 1 ∉ (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) k)) := by
  have h := quotient_mk_prod_X_span_range_X_sq_ne_zero (R := k) (σ := Fin 2)
  rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Fin.prod_univ_two, Fin.range_fin_two] at h

/-- Over a nontrivial ring `k`, the variable `x` lies in the radical of `(x², y²)`, but not in its
integral closure. -/
theorem X_mem_radical_and_notMem_integralClosure_span_sq :
    X 0 ∈ (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) k)).radical ∧
      X 0 ∉ (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) k)).integralClosure := by
  refine ⟨⟨2, subset_span (by simp)⟩, fun hx ↦ ?_⟩
  -- pass to a residue field of `k`, over which the closure is `(x, y)²`
  obtain ⟨m, hm⟩ := exists_maximal k
  have h := map_integralClosure_le (map (Ideal.Quotient.mk m)) _ (mem_map_of_mem _ hx)
  rw [map_span, Set.image_pair, map_pow, map_pow, map_X, map_X, integralClosure_span_sq] at h
  have h' := (X_pow_mem_pow_idealOfVars_iff (R := k ⧸ m) (i := (0 : Fin 2)) (m := 1) (n := 2)).mp
    (by simpa using h)
  omega

/-- Over a nontrivial ring `k`, the ideal `(x²)` is not a reduction of `(x², y²)`. -/
theorem not_isReductionOf_span_X_sq :
    ¬ (span {X 0 ^ 2} : Ideal (MvPolynomial (Fin 2) k)).IsReductionOf
      (span {X 0 ^ 2, X 1 ^ 2}) := by
  intro h
  have hmem : X 1 ^ 2 ∈ (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPolynomial (Fin 2) k)) :=
    subset_span (by simp)
  have hy := h.le_integralClosure (Submodule.fg_span (by simp)) hmem
  -- setting `x = 0` and `y = 1` in an equation of integral dependence of `y²` over `(x²)` makes `1`
  -- nilpotent
  have := integralClosure_le_radical _
    (map_integralClosure_le (eval ![(0 : k), 1]) _ (mem_map_of_mem _ hy))
  simp [map_span, mem_radical_iff] at this

end MvPolynomial

end TauCeti.IntegralClosureSquares
