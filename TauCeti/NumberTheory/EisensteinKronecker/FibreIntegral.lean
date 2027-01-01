/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.NumberTheory.EisensteinKronecker.Series
import TauCeti.Analysis.SpecialFunctions.Gamma.ProductOneTorus

/-!
# Fibre integrals of Eisenstein–Kronecker summands over the product-one torus

Let `r` run over the torus `∏ᵢ rᵢ = 1` in `(0, ∞)ⁿ⁺¹`, in the logarithmic coordinates `y ∈ ℝⁿ` of
its first `n` entries: `r = exp (Fin.snoc y (-∑ⱼ yⱼ))`, with measure `∏_{i < n} drᵢ / rᵢ = dy`.
For a vector `z + l ∈ ℂⁿ⁺¹` with all coordinates nonzero, a multi-index `ν` and complex `aᵢ` with
`Re aᵢ > 0`, the summand of the Eisenstein–Kronecker series for the diagonal Hermitian form
`H_r(u, v) = ∑ᵢ rᵢ uᵢ conj vᵢ` at `s = ∑ᵢ aᵢ` integrates to

```text
(n + 1) ∫ Γ(∑ᵢ aᵢ) · conj(z + l)^ν / H_r(z + l, z + l)^(∑ᵢ aᵢ) · ∏ᵢ rᵢ^aᵢ dy
  = conj(z + l)^ν ∏ᵢ Γ(aᵢ) |zᵢ + lᵢ|^(-2 aᵢ).
```

This is the termwise identity behind Kings and Sprang's Lemma 3.26, which writes the Gamma
factor times an Eisenstein series over the orbits of a group of units as an integral over the unit
torus of Eisenstein–Kronecker series with varying Hermitian form. For `aᵢ = αᵢ + s` and
`ν = β + α` the right side is `Γ(α + s) conj(λ)^β / (λ^α N(λ)^s)` at `λ = z + l`, the summand of
that orbit series; `TauCeti.NumberTheory.EisensteinKronecker.Unfolding` sums it over the lattice
and unfolds the torus integral over the unit orbits. The identity is
`TauCeti.integral_Gamma_mul_cpow_mul_prod_cpow_exp_snoc` with `xᵢ = |zᵢ + lᵢ|²`.

## Main results

* `TauCeti.EisensteinKronecker.integral_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc`: the
  fibre integral displayed above.
* `TauCeti.EisensteinKronecker.integrable_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc`: its
  integrand is integrable.
* `TauCeti.EisensteinKronecker.integral_norm_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc`: the
  integral of the absolute value of its integrand.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, Lemma 3.26.
-/

public section

noncomputable section

open Complex ComplexConjugate MeasureTheory Finset

namespace TauCeti.EisensteinKronecker

variable {n : ℕ} (ν : Fin (n + 1) → ℕ) {z l : Fin (n + 1) → ℂ} {a : Fin (n + 1) → ℂ}

/-- For a positive diagonal form `h` and `z + l` with all coordinates nonzero, the summand at `l`
of the series with `w = 0` is `conj(z + l)^ν (∑ᵢ hᵢ |zᵢ + lᵢ|²)^(-s)`. -/
private theorem kroneckerTerm_zero_eq_mul_cpow_neg {h : Fin (n + 1) → ℝ} (hh : ∀ i, 0 < h i)
    (hzl : ∀ i, z i + l i ≠ 0) (s : ℂ) :
    kroneckerTerm h ν z 0 s l =
      (∏ i, conj (z i + l i) ^ ν i) *
        (∑ i, ((‖z i + l i‖ ^ 2 : ℝ) : ℂ) * ((h i : ℝ) : ℂ)) ^ (-s) := by
  have hl : l ≠ -z := fun h ↦ hzl 0 (by simp [h])
  rw [kroneckerTerm_eq_cpow ν z 0 s hh hl, hermitianPairing_self, cpow_neg]
  simp [div_eq_mul_inv, mul_comm]

/-- The fibre integrand `Γ(∑ᵢ aᵢ) K_r(z + l) ∏ᵢ rᵢ^aᵢ` is `conj(z + l)^ν` times the integrand of
the Gamma integral over the product-one torus at `xᵢ = |zᵢ + lᵢ|²`. -/
private theorem Gamma_mul_kroneckerTerm_mul_prod_cpow_eq (hzl : ∀ i, z i + l i ≠ 0)
    (y : Fin n → ℝ) :
    Gamma (∑ i, a i) *
        kroneckerTerm (fun i ↦ Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i)) ν z 0
          (∑ i, a i) l *
        ∏ i, ((Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^ a i =
      (∏ i, conj (z i + l i) ^ ν i) * (Gamma (∑ i, a i) *
        (∑ i, ((‖z i + l i‖ ^ 2 : ℝ) : ℂ) *
          ((Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ)) ^ (-∑ i, a i) *
        ∏ i, ((Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^ a i) := by
  rw [kroneckerTerm_zero_eq_mul_cpow_neg ν (fun i ↦ Real.exp_pos _) hzl]
  ring

/-- **Fibre integral of an Eisenstein–Kronecker summand over the product-one torus.** Let
`r = exp (Fin.snoc y (-∑ⱼ yⱼ))` run over the torus `∏ᵢ rᵢ = 1` in its logarithmic coordinates
`y ∈ ℝⁿ`. If every coordinate of `z + l` is nonzero and `Re aᵢ > 0`, then
`(n + 1) ∫ Γ(∑ᵢ aᵢ) K_r(z + l) ∏ᵢ rᵢ^aᵢ dy = conj(z + l)^ν ∏ᵢ Γ(aᵢ) |zᵢ + lᵢ|^(-2 aᵢ)`, where
`K_r(z + l) = kroneckerTerm r ν z 0 (∑ᵢ aᵢ) l = conj(z + l)^ν / H_r(z + l, z + l)^(∑ᵢ aᵢ)`. -/
theorem integral_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc (hzl : ∀ i, z i + l i ≠ 0)
    (ha : ∀ i, 0 < (a i).re) :
    ((n : ℂ) + 1) * ∫ y : Fin n → ℝ, Gamma (∑ i, a i) *
        kroneckerTerm (fun i ↦ Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i)) ν z 0
          (∑ i, a i) l *
        ∏ i, ((Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^ a i =
      (∏ i, conj (z i + l i) ^ ν i) *
        ∏ i, Gamma (a i) * ((‖z i + l i‖ ^ 2 : ℝ) : ℂ) ^ (-a i) := by
  simp_rw [Gamma_mul_kroneckerTerm_mul_prod_cpow_eq ν hzl]
  rw [integral_const_mul, mul_left_comm, integral_Gamma_mul_cpow_mul_prod_cpow_exp_snoc ha
    fun i ↦ by rw [ofReal_re]; exact pow_pos (norm_pos_iff.2 (hzl i)) 2]

/-- The fibre integrand `y ↦ Γ(∑ᵢ aᵢ) K_r(z + l) ∏ᵢ rᵢ^aᵢ` of
`TauCeti.EisensteinKronecker.integral_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc` is
integrable. -/
theorem integrable_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc (hzl : ∀ i, z i + l i ≠ 0)
    (ha : ∀ i, 0 < (a i).re) :
    Integrable fun y : Fin n → ℝ ↦ Gamma (∑ i, a i) *
        kroneckerTerm (fun i ↦ Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i)) ν z 0
          (∑ i, a i) l *
        ∏ i, ((Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^ a i := by
  simp_rw [Gamma_mul_kroneckerTerm_mul_prod_cpow_eq ν hzl]
  exact (integrable_Gamma_mul_cpow_mul_prod_cpow_exp_snoc ha
    fun i ↦ by rw [ofReal_re]; exact pow_pos (norm_pos_iff.2 (hzl i)) 2).const_mul _

/-- **The absolute fibre integral of a summand.** The fibre integrand of
`TauCeti.EisensteinKronecker.integral_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc` has absolute
integral `|Γ(∑ᵢ aᵢ)| / Γ(∑ᵢ Re aᵢ) · ∏ᵢ |zᵢ + lᵢ|^νᵢ ∏ᵢ Γ(Re aᵢ) |zᵢ + lᵢ|^(-2 Re aᵢ) / (n + 1)`.
Apart from a factor that does not depend on `z + l`, this is the absolute value of the fibre
integral. -/
theorem integral_norm_Gamma_mul_kroneckerTerm_mul_prod_cpow_exp_snoc (hzl : ∀ i, z i + l i ≠ 0)
    (ha : ∀ i, 0 < (a i).re) :
    ((n : ℝ) + 1) * ∫ y : Fin n → ℝ, ‖Gamma (∑ i, a i) *
        kroneckerTerm (fun i ↦ Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i)) ν z 0
          (∑ i, a i) l *
        ∏ i, ((Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i) : ℝ) : ℂ) ^ a i‖ =
      ‖Gamma (∑ i, a i)‖ / Real.Gamma (∑ i, (a i).re) * ((∏ i, ‖z i + l i‖ ^ ν i) *
        ∏ i, Real.Gamma (a i).re * (‖z i + l i‖ ^ 2) ^ (-(a i).re)) := by
  have hx (i) : 0 < ‖z i + l i‖ ^ 2 := pow_pos (norm_pos_iff.2 (hzl i)) 2
  set r : (Fin n → ℝ) → Fin (n + 1) → ℝ :=
    fun y i ↦ Real.exp (Fin.snoc (α := fun _ ↦ ℝ) y (-∑ j, y j) i)
  have hX (y) : 0 < ∑ i, ‖z i + l i‖ ^ 2 * r y i :=
    sum_pos (fun i _ ↦ mul_pos (hx i) (Real.exp_pos _)) univ_nonempty
  have hA : 0 < ∑ i, (a i).re := sum_pos (fun i _ ↦ ha i) univ_nonempty
  -- The Gamma integral with the exponents `Re aᵢ`, as an identity between real numbers.
  have hreal : ((n : ℝ) + 1) * ∫ y, Real.Gamma (∑ i, (a i).re) *
      (∑ i, ‖z i + l i‖ ^ 2 * r y i) ^ (-∑ i, (a i).re) * ∏ i, r y i ^ (a i).re =
        ∏ i, Real.Gamma (a i).re * (‖z i + l i‖ ^ 2) ^ (-(a i).re) := by
    have h := integral_Gamma_mul_cpow_mul_prod_cpow_exp_snoc (a := fun i ↦ ((a i).re : ℂ))
      (x := fun i ↦ ((‖z i + l i‖ ^ 2 : ℝ) : ℂ)) (fun i ↦ by simpa using ha i)
      (fun i ↦ by simpa only [ofReal_re] using hx i)
    rw [← ofReal_inj, ofReal_mul, ← integral_complex_ofReal]
    simp only [r] at hX ⊢
    push_cast [ofReal_cpow (hX _).le, ofReal_cpow (Real.exp_pos _).le, ofReal_cpow (hx _).le,
      ← Gamma_ofReal] at h ⊢
    exact h
  have hnorm (y : Fin n → ℝ) : ‖Gamma (∑ i, a i) * kroneckerTerm (r y) ν z 0 (∑ i, a i) l *
      ∏ i, ((r y i : ℝ) : ℂ) ^ a i‖ =
      ‖Gamma (∑ i, a i)‖ / Real.Gamma (∑ i, (a i).re) * (∏ i, ‖z i + l i‖ ^ ν i) *
        (Real.Gamma (∑ i, (a i).re) * (∑ i, ‖z i + l i‖ ^ 2 * r y i) ^ (-∑ i, (a i).re) *
          ∏ i, r y i ^ (a i).re) := by
    have hcast : ∑ i, ((‖z i + l i‖ ^ 2 : ℝ) : ℂ) * (r y i : ℂ) =
        ((∑ i, ‖z i + l i‖ ^ 2 * r y i : ℝ) : ℂ) := by push_cast; rfl
    rw [Gamma_mul_kroneckerTerm_mul_prod_cpow_eq ν hzl, hcast]
    simp only [norm_mul, norm_prod, norm_pow, Complex.norm_conj,
      norm_cpow_eq_rpow_re_of_pos (hX y), norm_cpow_eq_rpow_re_of_pos (Real.exp_pos _), neg_re,
      re_sum, r]
    have hΓ := (Real.Gamma_pos_of_pos hA).ne'
    field_simp
  refine (congrArg _ (integral_congr_ae (.of_forall hnorm))).trans ?_
  rw [integral_const_mul, mul_left_comm, hreal, mul_assoc]

end TauCeti.EisensteinKronecker
