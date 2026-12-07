/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.AssociatedGraded
public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.Basic
public import TauCeti.Algebra.Algebra.DividedCommutator

/-!
# The divided commutator of the PBW Rees algebra

Let `L` be a Lie algebra over a commutative ring `R`, with no freeness, finite-rank, or
characteristic-zero hypothesis. Because commutators in `UniversalEnvelopingAlgebra R L` drop PBW
filtration degree by at least one (`mul_sub_mul_mem_pbwFiltrationPrevious`), the commutator
`a * b - b * a` of any two elements of `reesAlgebra R L` has vanishing constant term and `n + 1`-st
coefficient in `pbwFiltration R L n`. Dividing by the central parameter `reesParameter R L` inside
`U(L)[X]` therefore produces a unique `R[X]`-bilinear **divided commutator**
`reesDividedCommutator R L : reesAlgebra R L →ₗ[R[X]] reesAlgebra R L →ₗ[R[X]] reesAlgebra R L`
obeying

`reesParameter R L * reesDividedCommutator R L a b = a * b - b * a`.

Because multiplication by `reesParameter R L` is central and injective
(`coeffSubalgebra.commute_X`, `coeffSubalgebra.X_mul_injective`), the generator formula,
alternation, skew-symmetry, left and right Leibniz rules, `reesParameter`-linearity, commutation
criterion, and the **Jacobi identity** hold already in `reesAlgebra R L`: the Jacobi identity
cancels `reesParameter R L` twice from the associative Jacobi identity for commutators.

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.reesDividedCommutator`: the `R[X]`-bilinear divided
  commutator `(ab - ba)/t` on `reesAlgebra R L`, requiring no freeness hypothesis on `L`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.commutator_coeff_mem_pbwFiltrationPrevious`: coefficients of a
  Rees commutator drop PBW filtration degree by one.
* `TauCeti.UniversalEnvelopingAlgebra.reesParameter_mul_reesDividedCommutator`: defining equation of
  the divided commutator.
* `TauCeti.UniversalEnvelopingAlgebra.reesDividedCommutator_eq_zero_iff`: vanishing characterizes
  commutation in `reesAlgebra R L`.
* `TauCeti.UniversalEnvelopingAlgebra.reesDividedCommutator_jacobi`: exact Jacobi identity of the
  divided commutator.

## References

* J. Dixmier, *Enveloping Algebras*, Graduate Studies in Mathematics 11, AMS (1996), §2.3, for
  filtered enveloping algebras and their Rees algebras.
-/

public section

open Polynomial

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

section DividedCommutator

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- Every coefficient of a commutator in `reesAlgebra R L` lies one step lower in the PBW
filtration. -/
theorem commutator_coeff_mem_pbwFiltrationPrevious (a b : reesAlgebra R L) (n : ℕ) :
    ((a * b - b * a : reesAlgebra R L) : U[X]).coeff n ∈ pbwFiltrationPrevious R L n := by
  rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, coeff_sub, coeff_mul, coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun x ↦ (b : U[X]).coeff x.1 * (a : U[X]).coeff x.2),
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hx]
  exact mul_sub_mul_mem_pbwFiltrationPrevious R L
    (mem_coeffSubalgebra_iff.mp a.property x.1) (mem_coeffSubalgebra_iff.mp b.property x.2)

private theorem exists_reesParameter_mul_eq_commutator (a b : reesAlgebra R L) :
    ∃ q : reesAlgebra R L, reesParameter R L * q = a * b - b * a := by
  refine (coeffSubalgebra.exists_X_mul_eq_iff (pbwFiltration R L) (one_mem_pbwFiltration R L 1)
    (a * b - b * a)).mpr ⟨?_, fun n ↦ ?_⟩
  · have hmem := commutator_coeff_mem_pbwFiltrationPrevious R L a b 0
    rwa [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hmem
  · rw [← pbwFiltrationPrevious_succ]
    exact commutator_coeff_mem_pbwFiltrationPrevious R L a b (n + 1)

/-- The **divided commutator** on the PBW Rees algebra, sending `(a, b)` to the unique element `c`
satisfying `reesParameter R L * c = a * b - b * a`, bundled as an `R[X]`-bilinear map. Requires no
freeness hypothesis on `L`. -/
noncomputable def reesDividedCommutator :
    reesAlgebra R L →ₗ[R[X]] reesAlgebra R L →ₗ[R[X]] reesAlgebra R L :=
  TauCeti.Algebra.dividedCommutator R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L)

/-- **Defining relation of the divided commutator.** -/
@[simp]
theorem reesParameter_mul_reesDividedCommutator (a b : reesAlgebra R L) :
    reesParameter R L * reesDividedCommutator R L a b = a * b - b * a := by
  exact TauCeti.Algebra.mul_dividedCommutator R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) a b

@[simp]
theorem coe_reesDividedCommutator (a b : reesAlgebra R L) :
    (reesDividedCommutator R L a b : U[X]) =
      ((a * b - b * a : reesAlgebra R L) : U[X]).divX := by
  ext n
  have hc := congrArg (fun z : reesAlgebra R L ↦ (z : U[X]).coeff (n + 1))
    (reesParameter_mul_reesDividedCommutator R L a b)
  rw [Subalgebra.coe_mul, coeffSubalgebra.coe_X, Polynomial.coeff_X_mul] at hc
  simpa only [Polynomial.coeff_divX] using hc

@[simp]
theorem reesDividedCommutator_mul_reesParameter (a b : reesAlgebra R L) :
    reesDividedCommutator R L a b * reesParameter R L = a * b - b * a := by
  rw [← (commute_reesParameter R L _).eq, reesParameter_mul_reesDividedCommutator]

@[simp]
theorem evalOne_reesDividedCommutator (a b : reesAlgebra R L) :
    coeffSubalgebra.evalOne (pbwFiltration R L) (reesDividedCommutator R L a b) =
      coeffSubalgebra.evalOne (pbwFiltration R L) a *
          coeffSubalgebra.evalOne (pbwFiltration R L) b -
        coeffSubalgebra.evalOne (pbwFiltration R L) b *
          coeffSubalgebra.evalOne (pbwFiltration R L) a := by
  have h := congrArg (coeffSubalgebra.evalOne (pbwFiltration R L))
    (reesParameter_mul_reesDividedCommutator R L a b)
  simpa only [map_mul, coeffSubalgebra.evalOne_X, one_mul, map_sub] using h

/-- `reesDividedCommutator R L a b` is the unique solution `c` to `a * b - b * a = t * c`. -/
theorem reesDividedCommutator_eq_iff {a b c : reesAlgebra R L} :
    reesDividedCommutator R L a b = c ↔ a * b - b * a = reesParameter R L * c := by
  rw [reesDividedCommutator, TauCeti.Algebra.dividedCommutator_eq_iff]
  exact eq_comm

/-- The divided commutator of two Rees elements vanishes if and only if they commute. -/
theorem reesDividedCommutator_eq_zero_iff {a b : reesAlgebra R L} :
    reesDividedCommutator R L a b = 0 ↔ Commute a b := by
  rw [reesDividedCommutator_eq_iff, mul_zero, sub_eq_zero, Commute, SemiconjBy]

@[simp]
theorem reesDividedCommutator_reesGenerator (x y : L) :
    reesDividedCommutator R L (reesGenerator R L x) (reesGenerator R L y) =
      reesGenerator R L ⁅x, y⁆ :=
  reesDividedCommutator_eq_iff R L |>.mpr (reesGenerator_mul_sub_mul R L x y)

@[simp]
theorem reesDividedCommutator_self (a : reesAlgebra R L) :
    reesDividedCommutator R L a a = 0 :=
  TauCeti.Algebra.dividedCommutator_self R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) a

theorem reesDividedCommutator_swap (a b : reesAlgebra R L) :
    reesDividedCommutator R L a b = -(reesDividedCommutator R L b a) :=
  TauCeti.Algebra.dividedCommutator_swap R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) a b

theorem reesDividedCommutator_eq_zero_of_commute {a b : reesAlgebra R L} (h : Commute a b) :
    reesDividedCommutator R L a b = 0 :=
  (reesDividedCommutator_eq_zero_iff R L).mpr h

@[simp]
theorem reesDividedCommutator_reesParameter_left (a : reesAlgebra R L) :
    reesDividedCommutator R L (reesParameter R L) a = 0 :=
  reesDividedCommutator_eq_zero_of_commute R L (commute_reesParameter R L a)

@[simp]
theorem reesDividedCommutator_reesParameter_right (a : reesAlgebra R L) :
    reesDividedCommutator R L a (reesParameter R L) = 0 :=
  reesDividedCommutator_eq_zero_of_commute R L (commute_reesParameter R L a).symm

@[simp]
theorem reesDividedCommutator_algebraMap_left (r : R) (a : reesAlgebra R L) :
    reesDividedCommutator R L (algebraMap R (reesAlgebra R L) r) a = 0 :=
  reesDividedCommutator_eq_zero_of_commute R L (Algebra.commutes r a)

@[simp]
theorem reesDividedCommutator_algebraMap_right (a : reesAlgebra R L) (r : R) :
    reesDividedCommutator R L a (algebraMap R (reesAlgebra R L) r) = 0 :=
  reesDividedCommutator_eq_zero_of_commute R L (Algebra.commutes r a).symm

@[simp]
theorem reesDividedCommutator_algebraMap_polynomial_left (q : R[X]) (a : reesAlgebra R L) :
    reesDividedCommutator R L (algebraMap R[X] (reesAlgebra R L) q) a = 0 :=
  TauCeti.Algebra.dividedCommutator_algebraMap_left R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) q a

@[simp]
theorem reesDividedCommutator_algebraMap_polynomial_right (a : reesAlgebra R L) (q : R[X]) :
    reesDividedCommutator R L a (algebraMap R[X] (reesAlgebra R L) q) = 0 :=
  TauCeti.Algebra.dividedCommutator_algebraMap_right R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) a q

@[simp]
theorem reesDividedCommutator_one_left (a : reesAlgebra R L) :
    reesDividedCommutator R L 1 a = 0 :=
  TauCeti.Algebra.dividedCommutator_one_left R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) a

@[simp]
theorem reesDividedCommutator_one_right (a : reesAlgebra R L) :
    reesDividedCommutator R L a 1 = 0 :=
  TauCeti.Algebra.dividedCommutator_one_right R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) a

@[simp]
theorem reesDividedCommutator_natCast_left (n : ℕ) (a : reesAlgebra R L) :
    reesDividedCommutator R L (n : reesAlgebra R L) a = 0 :=
  TauCeti.Algebra.dividedCommutator_natCast_left R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) n a

@[simp]
theorem reesDividedCommutator_natCast_right (a : reesAlgebra R L) (n : ℕ) :
    reesDividedCommutator R L a (n : reesAlgebra R L) = 0 :=
  TauCeti.Algebra.dividedCommutator_natCast_right R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) a n

@[simp]
theorem reesDividedCommutator_ofNat_left (n : ℕ) [n.AtLeastTwo] (a : reesAlgebra R L) :
    reesDividedCommutator R L (ofNat(n) : reesAlgebra R L) a = 0 :=
  TauCeti.Algebra.dividedCommutator_ofNat_left R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) n a

@[simp]
theorem reesDividedCommutator_ofNat_right (a : reesAlgebra R L) (n : ℕ) [n.AtLeastTwo] :
    reesDividedCommutator R L a (ofNat(n) : reesAlgebra R L) = 0 :=
  TauCeti.Algebra.dividedCommutator_ofNat_right R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L) a n

/-- Right Leibniz for the PBW Rees divided commutator. -/
theorem reesDividedCommutator_mul_right (a b c : reesAlgebra R L) :
    reesDividedCommutator R L a (b * c) =
      b * reesDividedCommutator R L a c + reesDividedCommutator R L a b * c :=
  TauCeti.Algebra.dividedCommutator_mul_right R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L)
    a b c (commute_reesParameter R L b)

/-- Left Leibniz for the PBW Rees divided commutator. -/
theorem reesDividedCommutator_mul_left (a b c : reesAlgebra R L) :
    reesDividedCommutator R L (a * b) c =
      a * reesDividedCommutator R L b c + reesDividedCommutator R L a c * b :=
  TauCeti.Algebra.dividedCommutator_mul_left R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L)
    a b c (commute_reesParameter R L a)

@[simp]
theorem reesDividedCommutator_reesParameter_mul_left (a b : reesAlgebra R L) :
    reesDividedCommutator R L (reesParameter R L * a) b =
      reesParameter R L * reesDividedCommutator R L a b :=
  TauCeti.Algebra.dividedCommutator_mul_left_of_commute R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L)
    a b (commute_reesParameter R L b)

@[simp]
theorem reesDividedCommutator_reesParameter_mul_right (a b : reesAlgebra R L) :
    reesDividedCommutator R L a (reesParameter R L * b) =
      reesParameter R L * reesDividedCommutator R L a b :=
  TauCeti.Algebra.dividedCommutator_mul_right_of_commute R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L)
    a b (commute_reesParameter R L a)

/-- **Exact Jacobi identity** for `reesDividedCommutator` in `reesAlgebra R L`. -/
theorem reesDividedCommutator_jacobi (a b c : reesAlgebra R L) :
    reesDividedCommutator R L (reesDividedCommutator R L a b) c +
      reesDividedCommutator R L (reesDividedCommutator R L b c) a +
      reesDividedCommutator R L (reesDividedCommutator R L c a) b = 0 := by
  exact TauCeti.Algebra.dividedCommutator_jacobi R[X] (reesAlgebra R L) (reesParameter R L)
    (reesParameter_mul_injective R L) (exists_reesParameter_mul_eq_commutator R L)
    a b c (commute_reesParameter R L a) (commute_reesParameter R L b)
    (commute_reesParameter R L c)

end DividedCommutator

end TauCeti.UniversalEnvelopingAlgebra
