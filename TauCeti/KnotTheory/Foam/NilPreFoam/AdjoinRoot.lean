/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.DualBasis
public import TauCeti.KnotTheory.Foam.NilPreFoam.Evaluation
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.QuadraticAlgebra.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.Trace

/-!
# Closed surfaces in monic polynomial quotients

Let `P` be a monic polynomial over a commutative ring `R`. The quotient `R[x]/(P)` is a Frobenius
algebra whose counit `ε` reads off the coefficient of `x^(deg P - 1)`
(`AdjoinRoot.lastCoeffCoalgebra`); it is the algebra of a circle in the theory with coefficient
system `P`, and is called a circle algebra below. A closed connected surface of genus `g` decorated
by `a` evaluates to `ε (h^g a)`, where `h` is the handle operator. This file computes these values
for every `P`.

The handle element is the class of `P'`, and `ε (a * P') = Tr a` is the trace of multiplication by
`a` (`AdjoinRoot.lastCoeff_mul_mk_derivative`). So a surface of genus `g + 1` evaluates to
`Tr (a * P'^g)`, an expression without `ε`:

* the undecorated sphere evaluates to `0` unless `deg P = 1`, and the undecorated torus to `deg P`;
* if `P = ∏ᵢ (x - rᵢ)`, a surface of genus `g + 1` decorated by `p(x)` evaluates to
  `∑ᵢ p(rᵢ) (∏_{j ≠ i} (rᵢ - rⱼ))^g`. No division by the differences of the roots occurs, and
  repeated roots are allowed;
* if `P = x² + bx + d`, the undecorated surface of genus `g` evaluates to
  `2 (b² - 4d)^((g-1)/2)` for odd `g` and to `0` for even `g`.

For `P = x² - t` with `t : R`, the undecorated surface of genus `g` evaluates to `2^g t^((g-1)/2)`
for odd `g` and to `0` for even `g`. For `t = 0` these are the values of Khovanov's theory `x²`, and
for `t = 1` those of Lee's deformation `x² - 1`.

These are values of the algebraic evaluation `TauCeti.SurfaceType.barNatanEval` on abstract surface
types; no statement about embedded surfaces or about link cobordisms is made here.

## Main definitions

* `TauCeti.SurfaceType.adjoinRootEval`: the evaluation of a closed connected surface in the circle
  algebra `R[x]/(P)`.

## Main statements

* `TauCeti.SurfaceType.adjoinRootEval_orientable_succ`: genus `g + 1` is the trace of `a * P'^g`.
* `TauCeti.SurfaceType.adjoinRootEval_map`: the evaluation commutes with coefficient change.
* `TauCeti.SurfaceType.adjoinRootEval_orientable_succ_mk_of_eq_prod`: the formula at the roots.
* `TauCeti.SurfaceType.adjoinRootEval_quadratic_one_of_odd`,
  `TauCeti.SurfaceType.adjoinRootEval_X_sq_sub_C_one_of_odd`: the values in degree two.

## References

* E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), 554-586, for the
  deformation `x² - 1`.
* J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Chapter 2, for the
  handle operator.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R] {g : R[X]}

namespace SurfaceType

/-- The evaluation of a closed connected surface of type `s` in the circle algebra `R[x]/(g)`, as a
function of its decoration: the Bar-Natan evaluation for the Frobenius structure whose counit is
the last coefficient modulo `g`. -/
def adjoinRootEval (s : SurfaceType) (hg : g.Monic) : AdjoinRoot g →ₗ[R] R :=
  letI := AdjoinRoot.lastCoeffCoalgebra hg
  s.barNatanEval R (AdjoinRoot g)

theorem adjoinRootEval_def (s : SurfaceType) (hg : g.Monic) :
    s.adjoinRootEval hg =
      letI := AdjoinRoot.lastCoeffCoalgebra hg
      s.barNatanEval R (AdjoinRoot g) := (rfl)

/-- A surface with `n` handles decorated by `a` evaluates to the last coefficient of `a * g'^n`. -/
theorem adjoinRootEval_apply (s : SurfaceType) (hg : g.Monic) (a : AdjoinRoot g) :
    s.adjoinRootEval hg a =
      AdjoinRoot.lastCoeff hg (a * AdjoinRoot.mk g g.derivative ^ s.handles) := by
  let := AdjoinRoot.lastCoeffCoalgebra hg
  have := AdjoinRoot.lastCoeffCoalgebra_isFrobenius hg
  rw [adjoinRootEval_def, barNatanEval_apply, AdjoinRoot.lastCoeffCoalgebra_handleElem hg,
    AdjoinRoot.lastCoeffCoalgebra_counit]

/-- The sphere evaluates its decoration by the last coefficient. -/
@[simp] theorem adjoinRootEval_orientable_zero (hg : g.Monic) :
    (orientable 0).adjoinRootEval hg = AdjoinRoot.lastCoeff hg := by
  ext a
  simp [adjoinRootEval_apply]

/-- The undecorated sphere evaluates to zero unless `g` has degree one. -/
theorem adjoinRootEval_orientable_zero_one (hg : g.Monic) (hd : g.natDegree ≠ 1) :
    (orientable 0).adjoinRootEval hg 1 = 0 := by
  rw [adjoinRootEval_orientable_zero]
  rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
  · obtain rfl := hg.natDegree_eq_zero.mp h0
    rw [← map_one (AdjoinRoot.mk (1 : R[X])), AdjoinRoot.lastCoeff_mk, modByMonic_one, coeff_zero]
  · simpa [hd.symm] using AdjoinRoot.lastCoeff_root_pow hg h0

/-- **Surfaces of positive genus evaluate to traces**: genus `n + 1` decorated by `a` evaluates to
the trace of `a * g'^n`. -/
theorem adjoinRootEval_orientable_succ (n : ℕ) (hg : g.Monic) (a : AdjoinRoot g) :
    (orientable (n + 1)).adjoinRootEval hg a =
      Algebra.trace R (AdjoinRoot g) (a * AdjoinRoot.mk g g.derivative ^ n) := by
  rw [adjoinRootEval_apply, handles_orientable, pow_succ, ← mul_assoc,
    AdjoinRoot.lastCoeff_mul_mk_derivative]

/-- The torus evaluates its decoration by the algebra trace. -/
@[simp] theorem adjoinRootEval_orientable_one (hg : g.Monic) :
    (orientable 1).adjoinRootEval hg = Algebra.trace R (AdjoinRoot g) := by
  ext a
  simpa using adjoinRootEval_orientable_succ 0 hg a

/-- The undecorated torus evaluates to the degree of `g`. -/
theorem adjoinRootEval_orientable_one_one (hg : g.Monic) :
    (orientable 1).adjoinRootEval hg 1 = g.natDegree := by
  rw [adjoinRootEval_orientable_one, ← map_one (algebraMap R (AdjoinRoot g)),
    AdjoinRoot.trace_algebraMap hg, nsmul_one]

/-- **Coefficient change.** Evaluating a surface commutes with every homomorphism of coefficient
rings. No injectivity or flatness is needed. -/
theorem adjoinRootEval_map {S : Type*} [CommRing S] (s : SurfaceType) (f : R →+* S) (hg : g.Monic)
    (a : AdjoinRoot g) :
    s.adjoinRootEval (hg.map f) (AdjoinRoot.map f g (g.map f) dvd_rfl a) =
      f (s.adjoinRootEval hg a) := by
  rw [adjoinRootEval_apply, adjoinRootEval_apply, ← AdjoinRoot.lastCoeff_map f hg,
    map_mul (AdjoinRoot.map f g (g.map f) dvd_rfl), map_pow (AdjoinRoot.map f g (g.map f) dvd_rfl),
    AdjoinRoot.map_mk, derivative_map]

/-- **Evaluation at the roots.** If `g = ∏ᵢ (x - rᵢ)`, a surface of genus `n + 1` decorated by
`p(x)` evaluates to `∑ᵢ p(rᵢ) (∏_{j ≠ i} (rᵢ - rⱼ))^n`. The roots may coincide. -/
theorem adjoinRootEval_orientable_succ_mk_of_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hg : g.Monic) {r : ι → R} (h : g = ∏ i, (X - C (r i))) (p : R[X]) :
    (orientable (n + 1)).adjoinRootEval hg (AdjoinRoot.mk g p) =
      ∑ i, p.eval (r i) * (∏ j ∈ Finset.univ.erase i, (r i - r j)) ^ n := by
  have hr (i : ι) : g.derivative.eval (r i) = ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    rw [h, ← Lagrange.nodal_eq, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i),
      Lagrange.eval_nodal]
  have hm : g = ((Finset.univ.val.map r).map fun a ↦ X - C a).prod := by
    simp [h, Multiset.map_map]
  simp_rw [← hr]
  rw [adjoinRootEval_orientable_succ, ← map_pow, ← map_mul]
  clear hr h
  subst hm
  rw [AdjoinRoot.trace_mk_multiset_prod_X_sub_C, Multiset.map_map, Finset.sum_eq_multiset_sum]
  simp

/-! ### Quadratic circle algebras -/

/-- In a quadratic circle algebra `x² + bx + d`, adding `2k` handles multiplies the
evaluation by the `k`-th power of the discriminant `b² - 4d`. -/
theorem adjoinRootEval_quadratic_add_two_mul (n k : ℕ) (hg : g.Monic) {b d : R}
    (h : g = X ^ 2 + C b * X + C d) (a : AdjoinRoot g) :
    (orientable (n + 2 * k)).adjoinRootEval hg a =
      (b ^ 2 - 4 * d) ^ k * (orientable n).adjoinRootEval hg a := by
  subst h
  simp only [adjoinRootEval_apply, handles_orientable, pow_add, pow_mul,
    QuadraticAlgebra.adjoinRoot_mk_derivative_sq, ← map_pow (algebraMap R _)]
  refine (congrArg _ ?_).trans (map_smul (AdjoinRoot.lastCoeff hg) _ _)
  rw [Algebra.smul_def]
  ring

/-- In a quadratic circle algebra the undecorated surfaces of even genus evaluate to zero. -/
theorem adjoinRootEval_quadratic_one_of_even {n : ℕ} (hn : Even n) (hg : g.Monic) {b d : R}
    (h : g = X ^ 2 + C b * X + C d) : (orientable n).adjoinRootEval hg 1 = 0 := by
  nontriviality R
  have hd : g.natDegree = 2 := by rw [h]; compute_degree!
  obtain ⟨k, rfl⟩ := hn.two_dvd
  rw [← zero_add (2 * k), adjoinRootEval_quadratic_add_two_mul 0 k hg h,
    adjoinRootEval_orientable_zero_one hg (by omega), mul_zero]

/-- In a quadratic circle algebra `x² + bx + d` the undecorated surface of odd genus `n` evaluates
to `2 (b² - 4d)^((n-1)/2)`. For odd `n` the exponent is the natural-number quotient `n / 2`. -/
theorem adjoinRootEval_quadratic_one_of_odd {n : ℕ} (hn : Odd n) (hg : g.Monic) {b d : R}
    (h : g = X ^ 2 + C b * X + C d) :
    (orientable n).adjoinRootEval hg 1 = 2 * (b ^ 2 - 4 * d) ^ (n / 2) := by
  nontriviality R
  have hd : g.natDegree = 2 := by rw [h]; compute_degree!
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1) / 2 = k by omega, add_comm (2 * k),
    adjoinRootEval_quadratic_add_two_mul 1 k hg h, adjoinRootEval_orientable_one_one, hd,
    Nat.cast_ofNat, mul_comm]

/-- In the circle algebra `x² - t` the undecorated surfaces of even genus evaluate to zero. -/
theorem adjoinRootEval_X_sq_sub_C_one_of_even {n : ℕ} (hn : Even n) (t : R) :
    (orientable n).adjoinRootEval (monic_X_pow_sub_C t two_ne_zero) 1 = 0 :=
  adjoinRootEval_quadratic_one_of_even hn _ (b := 0) (d := -t) (by simp [sub_eq_add_neg])

/-- **The genus values of `x² - t`**: the undecorated surface of odd genus `n` evaluates to
`2^n t^((n-1)/2)`. In the `T`-family, where `t` is the variable `T` of `R[T]`, the torus evaluates
to `2` and the surface of genus three to `8T`; at `t = 0` every surface of odd genus at least three
evaluates to zero. -/
theorem adjoinRootEval_X_sq_sub_C_one_of_odd {n : ℕ} (hn : Odd n) (t : R) :
    (orientable n).adjoinRootEval (monic_X_pow_sub_C t two_ne_zero) 1 = 2 ^ n * t ^ (n / 2) := by
  rw [adjoinRootEval_quadratic_one_of_odd hn _ (b := 0) (d := -t) (by simp [sub_eq_add_neg])]
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1) / 2 = k by omega, show (0 : R) ^ 2 - 4 * -t = 2 ^ 2 * t by ring,
    mul_pow, ← pow_mul]
  ring

end SurfaceType

end TauCeti
