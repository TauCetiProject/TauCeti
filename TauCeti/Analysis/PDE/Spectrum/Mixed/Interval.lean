/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
import TauCeti.Analysis.PDE.Spectrum.CompleteFamily

/-!
# The Neumann and mixed eigenvalues of `-Δ` on an interval, listed by min–max

On a bounded open interval `(a, b)`, realized as `TauCeti.PDE.intervalDomain a b` on the Euclidean
line, this file computes the min–max mixed eigenvalues `λₖ(Γ)` of `-Δ`
(`TauCeti.PDE.mixedEigenvalue`), counted from `k = 0` with multiplicity, for the two boundary
parts other than the whole frontier:

* with no Dirichlet part, `Γ = ∅`, the Neumann eigenvalues are `λₖ(∅) = (k π / (b - a))²`;
* with the Dirichlet part `Γ = {a}` and the Neumann condition at `b`, the mixed eigenvalues are
  `λₖ({a}) = ((2k + 1) π / (2 (b - a)))²`.

Together with the Dirichlet eigenvalues `λₖ(∂Ω) = ((k + 1) π / (b - a))²`
(`TauCeti.PDE.dirichletEigenvalue_laplacian_intervalDomain`) they interlace strictly,

`λₖ(∅) < λₖ({a}) < λₖ(∂Ω)` for every `k`,

refining the monotonicity in the boundary part (`TauCeti.PDE.mixedEigenvalue_laplacian_mono`).
At `k = 0` on `(0, 1)` this reads `0 < π² / 4 < π²`, and at `k = 1` the second Neumann eigenvalue
is `π²`, attained by `cos (π x)`.

The sets of weak eigenvalues are already known: the cosine modes and the quarter-wave sine modes
are weak eigenfunctions (`TauCeti.PDE.exists_value_ae_eq_cos_and_inner_gradient_eq`,
`TauCeti.PDE.exists_value_ae_eq_sin_two_mul_add_one_and_inner_gradient_eq`), and each system is
complete in `L²(a, b)` (`TauCeti.PDE.eq_zero_of_forall_setIntegral_mul_cos_eq_zero`,
`TauCeti.PDE.eq_zero_of_forall_setIntegral_mul_sin_two_mul_add_one_eq_zero`). Their eigenvalues are
distinct and increase with `k`, so the eigenfunctions are pairwise orthogonal, and the min–max
principle for a complete family of eigenfunctions
(`TauCeti.PDE.mixedEigenvalue_laplacian_eq_of_complete`) identifies the `k`-th eigenvalue of the
family with `λₖ(Γ)`.

## Main declarations

* `TauCeti.PDE.mixedEigenvalue_laplacian_intervalDomain_empty`: `λₖ(∅) = (k π / (b - a))²`.
* `TauCeti.PDE.mixedEigenvalue_laplacian_intervalDomain_left`:
  `λₖ({a}) = ((2k + 1) π / (2 (b - a)))²`.
* `TauCeti.PDE.mixedEigenvalue_laplacian_intervalDomain_empty_lt_left` and
  `TauCeti.PDE.mixedEigenvalue_laplacian_intervalDomain_left_lt_dirichletEigenvalue`: the strict
  interlacing of the Neumann, mixed and Dirichlet eigenvalues.

## References

* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Chapter VI, §1–§2 (the
  min–max characterization with natural boundary conditions, and the comparison of boundary
  conditions).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 8.6
  and §8.4, Example 5 (the Sturm–Liouville problem with a boundary condition at one endpoint).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set
open scoped Real

variable {a b : ℝ}

/-- **The Neumann eigenvalues of `-Δ` on an interval, listed by min–max.** On `(a, b)` with no
Dirichlet part, the `k`-th mixed eigenvalue `λₖ(∅)` of `TauCeti.PDE.mixedEigenvalue`, counted from
`k = 0` with multiplicity, is `(k π / (b - a))²`, with eigenfunction
`x ↦ cos (k π (x - a) / (b - a))`. -/
theorem mixedEigenvalue_laplacian_intervalDomain_empty (hab : a < b) (k : ℕ) :
    mixedEigenvalue volume (intervalDomain a b) ∅ (fun _ => 1) 0 0 k = (k * π / (b - a)) ^ 2 := by
  choose w hwv hw using exists_value_ae_eq_cos_and_inner_gradient_eq hab
  have := sub_pos.2 hab
  refine mixedEigenvalue_laplacian_eq_of_complete (kappas := fun j : ℕ => (j * π / (b - a)) ^ 2)
    (fun i j hij => by dsimp only; gcongr)
    (fun (j : ℕ) (x : EuclideanSpace ℝ (Fin 1)) => Real.cos (j * π * (x 0 - a) / (b - a))) w hwv
    (fun j => ?_)
    (fun i j hij => inner_value_eq_zero_of_forall_inner_gradient_eq
      (sq_natCast_mul_pi_div_ne hab hij) (hw i) (hw j))
    hw eq_zero_of_forall_setIntegral_mul_cos_eq_zero k
  -- At `a` the mode is `cos 0 = 1`.
  exact value_ne_zero_of_value_ae_eq_intervalDomain hab
    (F := fun t => Real.cos (j * π * (t - a) / (b - a))) (by fun_prop) (left_mem_Icc.2 hab.le)
    (by simp) (hwv j)

/-- The eigenvalues `((2k + 1) π / (2 (b - a)))²` of the quarter-wave sine modes of `(a, b)`
increase strictly with `k`. -/
private theorem strictMono_sq_two_mul_add_one_mul_pi_div (hab : a < b) :
    StrictMono fun k : ℕ => ((2 * k + 1) * π / (2 * (b - a))) ^ 2 := fun i j hij => by
  have := sub_pos.2 hab
  have hij : (i : ℝ) < j := Nat.cast_lt.2 hij
  dsimp only
  gcongr

/-- **The mixed eigenvalues of `-Δ` on an interval with one Dirichlet endpoint, listed by
min–max.** On `(a, b)` with the Dirichlet part `Γ = {a}` and the Neumann condition at `b`, the
`k`-th mixed eigenvalue `λₖ(Γ)` of `TauCeti.PDE.mixedEigenvalue`, counted from `k = 0` with
multiplicity, is `((2k + 1) π / (2 (b - a)))²`, with eigenfunction
`x ↦ sin ((2k + 1) π (x - a) / (2 (b - a)))`. -/
theorem mixedEigenvalue_laplacian_intervalDomain_left (hab : a < b) (k : ℕ) :
    mixedEigenvalue volume (intervalDomain a b) {x | x 0 = a} (fun _ => 1) 0 0 k =
      ((2 * k + 1) * π / (2 * (b - a))) ^ 2 := by
  choose w hwv hw using exists_value_ae_eq_sin_two_mul_add_one_and_inner_gradient_eq hab
  have hmono := strictMono_sq_two_mul_add_one_mul_pi_div hab
  refine mixedEigenvalue_laplacian_eq_of_complete
    (kappas := fun j : ℕ => ((2 * j + 1) * π / (2 * (b - a))) ^ 2) hmono.monotone
    (fun (j : ℕ) (x : EuclideanSpace ℝ (Fin 1)) =>
      Real.sin ((2 * j + 1) * π * (x 0 - a) / (2 * (b - a)))) w hwv (fun j => ?_)
    (fun i j hij => inner_value_eq_zero_of_forall_inner_gradient_eq (hmono.injective.ne hij)
      (hw i) (hw j))
    hw eq_zero_of_forall_setIntegral_mul_sin_two_mul_add_one_eq_zero k
  -- At `b` the mode is `sin (j π + π / 2) = ± 1`.
  refine value_ne_zero_of_value_ae_eq_intervalDomain hab
    (F := fun t => Real.sin ((2 * j + 1) * π * (t - a) / (2 * (b - a)))) (by fun_prop)
    (right_mem_Icc.2 hab.le) ?_ (hwv j)
  rw [show (2 * j + 1) * π * (b - a) / (2 * (b - a)) = j * π + π / 2 by
    field_simp [(sub_pos.2 hab).ne'], Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  exact pow_ne_zero _ (by norm_num)

/-- **The Neumann eigenvalues of an interval lie strictly below the mixed ones.** On `(a, b)`,
`λₖ(∅) = (k π / (b - a))² < ((2k + 1) π / (2 (b - a)))² = λₖ({a})` for every `k`. -/
theorem mixedEigenvalue_laplacian_intervalDomain_empty_lt_left (hab : a < b) (k : ℕ) :
    mixedEigenvalue volume (intervalDomain a b) ∅ (fun _ => 1) 0 0 k <
      mixedEigenvalue volume (intervalDomain a b) {x | x 0 = a} (fun _ => 1) 0 0 k := by
  have := sub_pos.2 hab
  rw [mixedEigenvalue_laplacian_intervalDomain_empty hab,
    mixedEigenvalue_laplacian_intervalDomain_left hab,
    show (k : ℝ) * π / (b - a) = 2 * k * π / (2 * (b - a)) by field_simp]
  gcongr
  linarith

/-- **The mixed eigenvalues of an interval lie strictly below the Dirichlet ones.** On `(a, b)`,
`λₖ({a}) = ((2k + 1) π / (2 (b - a)))² < ((k + 1) π / (b - a))²`, the `k`-th Dirichlet eigenvalue,
for every `k`. -/
theorem mixedEigenvalue_laplacian_intervalDomain_left_lt_dirichletEigenvalue (hab : a < b)
    (k : ℕ) :
    mixedEigenvalue volume (intervalDomain a b) {x | x 0 = a} (fun _ => 1) 0 0 k <
      dirichletEigenvalue volume (intervalDomain a b) (fun _ => 1) 0 0 k := by
  have := sub_pos.2 hab
  rw [mixedEigenvalue_laplacian_intervalDomain_left hab,
    dirichletEigenvalue_laplacian_intervalDomain hab,
    show ((k : ℝ) + 1) * π / (b - a) = (2 * k + 2) * π / (2 * (b - a)) by field_simp]
  gcongr
  linarith

end PDE

end TauCeti
