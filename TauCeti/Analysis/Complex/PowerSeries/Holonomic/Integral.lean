/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowerSeries.Holonomic.Basic
public import TauCeti.RingTheory.PowerSeries.ScaledIntegral
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.RingTheory.PowerSeries.DFinite.Descent
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Holonomic power series with integral pullback

Let `U ⊆ ℂ`, and let `χ ∈ ℚ⟦t⟧` be a power series that can be substituted into others, such as the
expansion of a local parameter `χ = t + ⋯`. The ring `H(U, χ, ℤ)` of Calegari, Dimitrov and Tang
consists of the series `f ∈ ℚ⟦x⟧` such that

* `f ∘ χ` has integral coefficients, and
* `f` satisfies a nonzero linear differential equation with polynomial coefficients over the field
  of algebraic numbers that has a full basis of meromorphic solutions at every point of `U`.

Here it is `PowerSeries.integralHolonomicSeries U hχ`, a subring of `ℚ⟦X⟧`. An example is
`1 / (1 - X)`, for `U = ℂ` and `χ = t`: its equation `(1 - X) f' = f` is singular at `1`, but
the solutions are meromorphic there. The exponential series satisfies `f' = f`, but it does not have
integral coefficients.

## Main results

* `PowerSeries.mem_integralHolonomicSeries`: the description of the elements.
* `PowerSeries.mem_integralHolonomicSeries_of_coe_eq`: the expansion of a rational function `p`
  without a pole at the origin belongs to the ring as soon as `p ∘ χ` is integral, even if `p` has
  poles in `U`.
* `PowerSeries.isDFinite_of_mem_integralHolonomicSeries`: the elements are D-finite over `ℚ`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Definition 2.0.4, pp. 635–636.
-/

public section

open Polynomial TauCeti
open scoped LaurentSeries RatFunc

namespace PowerSeries

variable {U V : Set ℂ} {χ f : ℚ⟦X⟧} {hχ : HasSubst χ}

variable (U) in
/-- The ring `H(U, χ, ℤ)` of power series `f` over `ℚ` such that `f ∘ χ` has integral coefficients
and `f` is holonomic on `U` over the field of algebraic numbers: it satisfies a linear differential
equation with algebraic coefficients that has a full meromorphic solution basis at every point of
`U`. -/
noncomputable def integralHolonomicSeries (hχ : HasSubst χ) : Subring ℚ⟦X⟧ where
  carrier := {f | IsHolonomicOn (algebraicClosure ℚ ℂ) U (map (algebraMap ℚ ℂ) f)} ∩
    (scaledIntegralSeries ℤ 1).comap (substAlgHom hχ : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧).toRingHom
  mul_mem' hf hg := ⟨by simpa using hf.1.mul hg.1, mul_mem hf.2 hg.2⟩
  one_mem' := ⟨by simpa using isHolonomicOn_polynomial (1 : ℂ[X]), one_mem _⟩
  add_mem' hf hg := ⟨by simpa using hf.1.add hg.1, add_mem hf.2 hg.2⟩
  zero_mem' := ⟨by simpa using isHolonomicOn_polynomial (0 : ℂ[X]), zero_mem _⟩
  neg_mem' hf := ⟨by simpa using hf.1.neg, neg_mem hf.2⟩

/-- A series `f` belongs to `H(U, χ, ℤ)` exactly when it is holonomic on `U` over the algebraic
numbers and `f ∘ χ` has integral coefficients. -/
@[simp]
theorem mem_integralHolonomicSeries : f ∈ integralHolonomicSeries U hχ ↔
    IsHolonomicOn (algebraicClosure ℚ ℂ) U (map (algebraMap ℚ ℂ) f) ∧
      IntegralSeries ℤ (f.subst χ) := by
  rw [← mem_scaledIntegralSeries_one, ← coe_substAlgHom hχ]
  -- These are the two sets whose intersection is the carrier.
  rfl

/-- The ring `H(U, χ, ℤ)` shrinks as `U` grows. -/
theorem integralHolonomicSeries_antitone (hχ : HasSubst χ) :
    Antitone fun U ↦ integralHolonomicSeries U hχ := by
  intro U V h f
  simp only [mem_integralHolonomicSeries]
  exact And.imp_left (·.mono h)

/-- The elements of `H(U, χ, ℤ)` are D-finite, with polynomial coefficients over `ℚ`. -/
theorem isDFinite_of_mem_integralHolonomicSeries (hf : f ∈ integralHolonomicSeries U hχ) :
    IsDFinite ℚ f :=
  isDFinite_map_algebraMap_iff.1 (mem_integralHolonomicSeries.1 hf).1.isDFinite.tower_top

/-- A polynomial `P` over `ℚ` belongs to `H(U, χ, ℤ)` exactly when `P ∘ χ` has integral
coefficients. -/
theorem coe_mem_integralHolonomicSeries_iff {P : ℚ[X]} :
    (P : ℚ⟦X⟧) ∈ integralHolonomicSeries U hχ ↔ IntegralSeries ℤ ((P : ℚ⟦X⟧).subst χ) := by
  rw [mem_integralHolonomicSeries, ← Polynomial.polynomial_map_coe]
  exact and_iff_right (isHolonomicOn_polynomial _)

/-- If `χ` has integral coefficients, then `H(U, χ, ℤ)` contains the polynomials over `ℤ`. So it is
an algebra over `ℤ[X]`. -/
theorem algebraMap_polynomial_mem_integralHolonomicSeries (h : IntegralSeries ℤ χ) (P : ℤ[X]) :
    algebraMap ℤ[X] ℚ⟦X⟧ P ∈ integralHolonomicSeries U hχ := by
  have hX : (X : ℚ⟦X⟧) ∈ integralHolonomicSeries U hχ := by
    rw [← Polynomial.coe_X, coe_mem_integralHolonomicSeries_iff, Polynomial.coe_X, subst_X hχ]
    exact h
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [_root_.map_add]; exact add_mem hP hQ
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow]
    refine mul_mem ?_ (pow_mem (by simpa [algebraMap_apply'] using hX) n)
    simp

/-- The expansion at the origin of a rational function `p` without a pole there belongs to
`H(U, χ, ℤ)` as soon as `p ∘ χ` has integral coefficients. The function `p` may have poles
in `U`. -/
theorem mem_integralHolonomicSeries_of_coe_eq {p : ℚ⟮X⟯} (hp : (f : ℚ⸨X⸩) = p)
    (h : IntegralSeries ℤ (f.subst χ)) : f ∈ integralHolonomicSeries U hχ := by
  refine mem_integralHolonomicSeries.2 ⟨?_, h⟩
  have hf : (p.denom : ℚ⟦X⟧) * f = p.num := HahnSeries.ofPowerSeries_injective (Γ := ℤ) <| by
    rw [coe_mul, hp, RatFunc.coe_coe, RatFunc.coe_coe, ← _root_.map_mul]
    exact congrArg _ ((div_eq_iff (RatFunc.algebraMap_ne_zero p.denom_ne_zero)).1
      p.num_div_denom |>.trans (mul_comm _ _)).symm
  have hmap (P : ℚ[X]) : algebraMap (algebraicClosure ℚ ℂ)[X] ℂ⟦X⟧ (P.map (algebraMap ℚ _)) =
      map (algebraMap ℚ ℂ) P := by
    rw [algebraMap_apply', ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
      Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  refine (isHolonomicOn_polynomial (1 : ℂ[X])).of_smul_eq_smul
    (a := p.num.map (algebraMap ℚ _)) (b := p.denom.map (algebraMap ℚ _))
    (Polynomial.map_ne_zero p.denom_ne_zero) ?_
  rw [Algebra.smul_def, Algebra.smul_def, hmap, hmap, ← _root_.map_mul, hf, Polynomial.coe_one,
    mul_one]

/-- If `p` is a rational function without a pole at the origin such that `p ∘ χ` has integral
coefficients, then `H(U, χ, ℤ)` contains `ℤ[p]`. So it is an algebra over `ℤ[p]`. -/
theorem adjoin_le_integralHolonomicSeries {p : ℚ⟮X⟯} (hp : (f : ℚ⸨X⸩) = p)
    (h : IntegralSeries ℤ (f.subst χ)) :
    (Algebra.adjoin ℤ {f}).toSubring ≤ integralHolonomicSeries U hχ := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Set.mem_singleton_iff.1 hx ▸ mem_integralHolonomicSeries_of_coe_eq hp h
  | algebraMap n => simp
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The geometric series `1 / (1 - X)` belongs to `H(ℂ, t, ℤ)`, although `1` is a pole. -/
example : (mk 1 : ℚ⟦X⟧) ∈ integralHolonomicSeries Set.univ (HasSubst.X' : HasSubst (X : ℚ⟦X⟧)) := by
  refine mem_integralHolonomicSeries_of_coe_eq (p := (1 - RatFunc.X)⁻¹) ?_ ?_
  · refine eq_inv_of_mul_eq_one_left ?_ |>.trans (map_inv₀ _ _).symm
    simpa [coe_mul, coe_sub] using congrArg ((↑) : ℚ⟦X⟧ → ℚ⸨X⸩) (mk_one_mul_one_sub_eq_one ℚ)
  · rw [← map_algebraMap_eq_subst_X, integralSeries_int_iff]
    exact fun n ↦ ⟨1, by simp⟩

/-- The exponential series has the coefficient `1 / 2`, so it does not belong to `H(ℂ, t, ℤ)`. -/
example : exp ℚ ∉ integralHolonomicSeries Set.univ (HasSubst.X' : HasSubst (X : ℚ⟦X⟧)) := by
  intro h
  have h2 := integralSeries_int_iff.1 (mem_integralHolonomicSeries.1 h).2 2
  obtain ⟨a, ha⟩ := h2
  rw [← map_algebraMap_eq_subst_X, coeff_map, coeff_exp] at ha
  have : (2 * a : ℤ) = 1 := by exact_mod_cast (by simp [ha] : (2 * a : ℚ) = 1)
  omega

end PowerSeries
