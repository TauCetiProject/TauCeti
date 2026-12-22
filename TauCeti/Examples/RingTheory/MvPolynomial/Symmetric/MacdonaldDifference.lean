/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary.Monomial

/-!
# Macdonald's difference operators in one and two variables

Checks of the conventions of Macdonald's difference operators `TauCeti.Macdonald.difference`,
`D_N^r = t^{r(r-1)/2} ∑_{|I| = r} ∏_{i ∈ I, j ∉ I} (t xᵢ - xⱼ) / (xᵢ - xⱼ) · τ_I`, in one and two
variables, which pin down the prefactor `t^{r(r-1)/2}`, the direction of the `q`-shift `τ_I` and
the orientation of the numerators `t xᵢ - xⱼ`. The variables are `x₀, …, x_{N-1}`.

* For `N = 1`, `D_1^1 f(x₀) = f(q x₀)`.
* For `N = 2`, `D_2^2 = t τ_I` for `I = {0, 1}`; in particular `D_2^2 1 = t`.
* For `N = 2`, `D_2^1 (x₀ + x₁) = (q t + 1)(x₀ + x₁)`. With the numerators `xᵢ - t xⱼ` in place
  of `t xᵢ - xⱼ` the same sum of shifts gives `(q + t)(x₀ + x₁)` instead.
* `P_(1) = p₁ = x₀ + x₁` and `P_(1,1) = e₂ = x₀ x₁` are joint eigenfunctions of `D_2^1` and
  `D_2^2`, instances of `TauCeti.Macdonald.difference_esymm`.
* `P_(2) = m_(2) + ((1 - t)(1 + q) / (1 - q t)) m_(1,1)` is a joint eigenfunction of `D_2^1` and
  `D_2^2`, with eigenvalues `q² t + 1` and `q² t`, whenever `q t ≠ 1`. It rests on the expansion
  `D_2^1 m_(2) = (q² t + 1) m_(2) + (1 - t)(1 - q²) m_(1,1)`
  (`TauCeti.Examples.difference_one_msymm_indiscrete_two`).

The `D_2^1`-eigenvalues of `m_(2)` and `m_(1,1)` are `q² t + 1` and `q t + q`, the diagonal
coefficients `e_1(q^{λ₀} t, q^{λ₁})` of the triangular expansion
`TauCeti.Macdonald.exists_algebraMap_sum_smul_msymm_eq_difference_msymm`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  §3, (3.4)–(3.5), for the operators `D_N^r`, and §4 for the Macdonald polynomials `P_λ` as their
  joint eigenfunctions.
-/

public section

namespace TauCeti.Examples

open MvPolynomial Finset TauCeti.Macdonald

variable {R : Type*} [CommRing R]

/-- In two variables, `e₂ = x₀ x₁`. -/
private theorem esymm_two_fin_two : esymm (Fin 2) R 2 = X 0 * X 1 := by
  simpa [Fin.prod_univ_two] using esymm_card (Fin 2) R

/-- In two variables, `m_(2) = x₀² + x₁²`. -/
private theorem msymm_indiscrete_two_fin_two :
    msymm (Fin 2) R (Nat.Partition.indiscrete 2) = X 0 ^ 2 + X 1 ^ 2 := by
  simp [psum, Fin.sum_univ_two]

variable [IsDomain R]

/-! ### The prefactor, the shift and the orientation of the numerators -/

/-- For `N = 1`, `D_1^1 f(x₀) = f(q x₀)`. -/
example (q t : R) (f : MvPolynomial (Fin 1) R) :
    difference q t 1 f = algebraMap (MvPolynomial (Fin 1) R) _ (rescale (fun _ ↦ q) f) := by
  simp [difference_self (N := 1), shift_eq_algebraMap, Subsingleton.elim _ (0 : Fin 1)]

/-- For `N = 2`, `D_2^2 = t τ_I` for `I = {0, 1}`, the shift of both variables. -/
example (q t : R) (f : MvPolynomial (Fin 2) R) :
    difference q t 2 f = algebraMap R _ t * shift q univ f := by
  simp [difference_self (N := 2)]

/-- For `N = 2`, `D_2^2 1 = t`. -/
example (q t : R) : difference q t 2 (1 : MvPolynomial (Fin 2) R) = algebraMap R _ t := by
  simp [difference_self (N := 2)]

/-- For `N = 2`, `D_2^1 (x₀ + x₁) = (q t + 1)(x₀ + x₁)`. -/
example (q t : R) :
    difference q t 1 (X 0 + X 1 : MvPolynomial (Fin 2) R) =
      algebraMap R _ (q * t + 1) * algebraMap (MvPolynomial (Fin 2) R) _ (X 0 + X 1) := by
  rw [show (X 0 + X 1 : MvPolynomial (Fin 2) R) = esymm (Fin 2) R 1 by
    simp [esymm_one, Fin.sum_univ_two], difference_esymm]
  simp [Multiset.esymm_one]

/-- With the numerators `xᵢ - t xⱼ` instead of `t xᵢ - xⱼ`, the sum of shifts defining `D_2^1`
would send `x₀ + x₁` to `(q + t)(x₀ + x₁)` rather than `(q t + 1)(x₀ + x₁)`. -/
example (q t : R) :
    (coordinate 0 - algebraMap R _ t * coordinate 1) / (coordinate 0 - coordinate 1) *
        shift q {0} (X 0 + X 1 : MvPolynomial (Fin 2) R) +
      (coordinate 1 - algebraMap R _ t * coordinate 0) / (coordinate 1 - coordinate 0) *
        shift q {1} (X 0 + X 1 : MvPolynomial (Fin 2) R) =
      algebraMap R _ (q + t) * algebraMap (MvPolynomial (Fin 2) R) _ (X 0 + X 1) := by
  have hne : coordinate (R := R) (0 : Fin 2) - coordinate 1 ≠ 0 :=
    sub_ne_zero.2 (coordinate_injective.ne (by decide))
  have hne' : coordinate (R := R) (1 : Fin 2) - coordinate 0 ≠ 0 :=
    sub_ne_zero.2 (coordinate_injective.ne (by decide))
  simp only [shift_add, shift_X, mem_singleton, map_add, ← coordinate_def]
  simp
  field_simp
  ring

/-! ### `P_(1) = p₁` and `P_(1,1) = e₂` -/

/-- For `N = 2`, `D_2^2 (x₀ + x₁) = q t (x₀ + x₁)`. -/
example (q t : R) :
    difference q t 2 (X 0 + X 1 : MvPolynomial (Fin 2) R) =
      algebraMap R _ (q * t) * algebraMap (MvPolynomial (Fin 2) R) _ (X 0 + X 1) := by
  rw [show (X 0 + X 1 : MvPolynomial (Fin 2) R) = esymm (Fin 2) R 1 by
    simp [esymm_one, Fin.sum_univ_two], difference_esymm]
  have h : (↑[q * t, 1] : Multiset R).esymm 2 = q * t := by
    simpa using Multiset.esymm_card_eq_prod (↑[q * t, 1] : Multiset R)
  simp [h]

/-- For `N = 2`, `D_2^1 (x₀ x₁) = (q t + q) x₀ x₁`. -/
example (q t : R) :
    difference q t 1 (X 0 * X 1 : MvPolynomial (Fin 2) R) =
      algebraMap R _ (q * t + q) * algebraMap (MvPolynomial (Fin 2) R) _ (X 0 * X 1) := by
  rw [← esymm_two_fin_two, difference_esymm]
  simp [Multiset.esymm_one]

/-- For `N = 2`, `D_2^2 (x₀ x₁) = q² t x₀ x₁`. -/
example (q t : R) :
    difference q t 2 (X 0 * X 1 : MvPolynomial (Fin 2) R) =
      algebraMap R _ (q ^ 2 * t) * algebraMap (MvPolynomial (Fin 2) R) _ (X 0 * X 1) := by
  rw [← esymm_two_fin_two, difference_esymm]
  have h : (↑[q * t, q] : Multiset R).esymm 2 = q ^ 2 * t := by
    simpa [sq, mul_comm, mul_left_comm] using
      Multiset.esymm_card_eq_prod (↑[q * t, q] : Multiset R)
  simp [h]

/-! ### `P_(2)` in two variables -/

/-- **`D_2^1` on `m_(2)`**: in two variables,
`D_2^1 m_(2) = (q² t + 1) m_(2) + (1 - t)(1 - q²) m_(1,1)`. -/
theorem difference_one_msymm_indiscrete_two (q t : R) :
    difference q t 1 (msymm (Fin 2) R (Nat.Partition.indiscrete 2)) =
      algebraMap R _ (q ^ 2 * t + 1) *
          algebraMap (MvPolynomial (Fin 2) R) _ (msymm (Fin 2) R (Nat.Partition.indiscrete 2)) +
        algebraMap R _ ((1 - t) * (1 - q ^ 2)) *
          algebraMap (MvPolynomial (Fin 2) R) _ (msymm (Fin 2) R (Nat.Partition.ones 2)) := by
  have hP : (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have h0 : (univ \ {0} : Finset (Fin 2)) = {1} := by decide
  have h1 : (univ \ {1} : Finset (Fin 2)) = {0} := by decide
  have hne : coordinate (R := R) (0 : Fin 2) - coordinate 1 ≠ 0 :=
    sub_ne_zero.2 (coordinate_injective.ne (by decide))
  have hne' : coordinate (R := R) (1 : Fin 2) - coordinate 0 ≠ 0 :=
    sub_ne_zero.2 (coordinate_injective.ne (by decide))
  rw [msymm_ones, esymm_two_fin_two, msymm_indiscrete_two_fin_two, difference_def, hP,
    sum_pair (by decide)]
  simp only [coefficient_def, h0, h1, prod_singleton, shift_add, shift_pow, shift_X, mem_singleton,
    map_add, map_mul, map_pow, ← coordinate_def]
  simp
  field_simp
  ring

section Field

variable {F : Type*} [Field F]

/-- `P_(2) = m_(2) + ((1 - t)(1 + q) / (1 - q t)) m_(1,1)` is an eigenfunction of `D_2^1`, with
eigenvalue `q² t + 1`, when `q t ≠ 1`. -/
example (q t : F) (hqt : q * t ≠ 1) :
    difference q t 1 (msymm (Fin 2) F (Nat.Partition.indiscrete 2) +
        ((1 - t) * (1 + q) / (1 - q * t)) • msymm (Fin 2) F (Nat.Partition.ones 2)) =
      algebraMap F _ (q ^ 2 * t + 1) * algebraMap (MvPolynomial (Fin 2) F) _
        (msymm (Fin 2) F (Nat.Partition.indiscrete 2) +
          ((1 - t) * (1 + q) / (1 - q * t)) • msymm (Fin 2) F (Nat.Partition.ones 2)) := by
  set c := (1 - t) * (1 + q) / (1 - q * t)
  have hc : c * (1 - q * t) = (1 - t) * (1 + q) := div_mul_cancel₀ _ (sub_ne_zero.2 hqt.symm)
  have h11 : difference q t 1 (msymm (Fin 2) F (Nat.Partition.ones 2)) =
      algebraMap F _ (q * t + q) * algebraMap _ _ (msymm (Fin 2) F (Nat.Partition.ones 2)) := by
    rw [msymm_ones, difference_esymm]
    simp [Multiset.esymm_one]
  have hsmul (f : MvPolynomial (Fin 2) F) :
      algebraMap (MvPolynomial (Fin 2) F) (FractionRing (MvPolynomial (Fin 2) F)) (c • f) =
        algebraMap F _ c * algebraMap _ _ f := by
    rw [smul_eq_C_mul, map_mul, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [smul_eq_C_mul, difference_add, difference_C_mul, difference_one_msymm_indiscrete_two, h11,
    ← smul_eq_C_mul, map_add (algebraMap (MvPolynomial (Fin 2) F) _), hsmul]
  have hc' := congrArg (algebraMap F (FractionRing (MvPolynomial (Fin 2) F))) hc
  simp only [map_add, map_mul, map_sub, map_pow, map_one] at hc' ⊢
  linear_combination (algebraMap F _ q - 1) *
    algebraMap (MvPolynomial (Fin 2) F) _ (msymm (Fin 2) F (Nat.Partition.ones 2)) * hc'

/-- `P_(2) = m_(2) + ((1 - t)(1 + q) / (1 - q t)) m_(1,1)` is an eigenfunction of `D_2^2`, with
eigenvalue `q² t`. -/
example (q t : F) :
    difference q t 2 (msymm (Fin 2) F (Nat.Partition.indiscrete 2) +
        ((1 - t) * (1 + q) / (1 - q * t)) • msymm (Fin 2) F (Nat.Partition.ones 2)) =
      algebraMap F _ (q ^ 2 * t) * algebraMap (MvPolynomial (Fin 2) F) _
        (msymm (Fin 2) F (Nat.Partition.indiscrete 2) +
          ((1 - t) * (1 + q) / (1 - q * t)) • msymm (Fin 2) F (Nat.Partition.ones 2)) := by
  rw [msymm_ones, esymm_two_fin_two, msymm_indiscrete_two_fin_two, difference_self, smul_eq_C_mul]
  simp only [shift_add, shift_mul, shift_pow, shift_X, shift_C, mem_univ, ite_true, map_add,
    map_mul, map_pow, ← coordinate_def]
  simp only [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  ring

end Field

end TauCeti.Examples
