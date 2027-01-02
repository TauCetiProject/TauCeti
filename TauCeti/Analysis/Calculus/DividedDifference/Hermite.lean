/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DividedDifference.MeanValue
import TauCeti.Analysis.Calculus.DividedDifference.Leibniz
public import TauCeti.Analysis.Calculus.Deriv.Polynomial
public import TauCeti.Analysis.Calculus.HermiteInterpolation
public import Mathlib.Data.Fin.Tuple.Take
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Topology.Instances.Matrix

/-!
# Hermite coefficients at moving nodes

The coefficients of the polynomial of degree less than `n` interpolating a real function
at `n` sorted nodes depend continuously on those nodes, even as nodes coalesce. A node of
multiplicity `m` prescribes the derivatives of orders `0, …, m - 1`. The function only needs
to be of class `C^(n - 1)` on an open set containing the nodes.

The ordinary interpolation matrix becomes singular when two simple nodes coincide.
Instead use the divided differences on successive prefixes. On monomials this gives
a unit upper triangular matrix at every sorted tuple, with or without ties.
-/

public section

open Polynomial Finset Matrix

namespace TauCeti

variable {n : ℕ}

private noncomputable def prefixDiff (f : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  dividedDifference f i (Fin.take (i.val + 1) i.isLt x)

private noncomputable def prefixMatrix (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => prefixDiff (fun t => t ^ j.val) x i

private theorem prefixMatrix_apply (x : Fin n → ℝ) (i j : Fin n) :
    prefixMatrix x i j = prefixDiff (fun t => t ^ j.val) x i := by
  simp [prefixMatrix]

private theorem det_prefixMatrix {x : Fin n → ℝ} (hx : Monotone x) :
    (prefixMatrix x).det = 1 := by
  refine Matrix.BlockUnitriangular.det_eq_one (b := id)
    (Matrix.blockUnitriangular_iff_forall_le.mpr ?_)
  intro i j hji
  have e := dividedDifference_polynomial (X ^ j.val) i.val
    (by simpa using (Fin.le_iff_val_le_val.mp hji)) (x := Fin.take (i.val + 1) i.isLt x)
    (hx.comp (Fin.strictMono_castLE i.isLt).monotone)
  simpa [prefixMatrix_apply, prefixDiff, Matrix.one_apply, coeff_X_pow, Fin.val_inj, eq_comm]
    using e

/-- Monomial coefficients of the Hermite interpolant on a nondecreasing tuple of nodes,
computed by solving the triangular system of prefix divided differences. -/
noncomputable def hermiteCoeffs (f : ℝ → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (prefixMatrix x)⁻¹ *ᵥ prefixDiff f x

/-- The prefix divided differences give the right-hand side and, on monomials,
the columns of the coefficient system. -/
theorem hermiteCoeffs_def (f : ℝ → ℝ) (x : Fin n → ℝ) :
    hermiteCoeffs f x =
      (Matrix.of fun i j : Fin n ↦ dividedDifference (fun t ↦ t ^ j.val) i
        (Fin.take (i.val + 1) i.isLt x))⁻¹ *ᵥ
        (fun i : Fin n ↦ dividedDifference f i (Fin.take (i.val + 1) i.isLt x)) := (rfl)

private theorem continuousOn_prefixDiff {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f U) (i : Fin n) :
    ContinuousOn (fun x => prefixDiff f x i) {x | Monotone x ∧ ∀ j, x j ∈ U} := by
  have hi : i.val ≤ n - 1 := by omega
  refine (continuousOn_dividedDifference f i hU (hf.of_le (by exact_mod_cast hi))).comp
    (f := fun x : Fin n → ℝ => Fin.take (i.val + 1) i.isLt x) ?_ ?_
  · unfold Fin.take
    fun_prop
  · intro x hx
    exact ⟨hx.1.comp (Fin.strictMono_castLE i.isLt).monotone, fun j => hx.2 (j.castLE i.isLt)⟩

/-- The coefficients of the Hermite interpolant vary continuously when sorted nodes move
in an open set, even when their multiplicities change. -/
theorem continuousOn_hermiteCoeffs {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f U) :
    ContinuousOn (hermiteCoeffs (n := n) f) {x | Monotone x ∧ ∀ i, x i ∈ U} := by
  let s := {x : Fin n → ℝ | Monotone x ∧ ∀ i, x i ∈ U}
  have hm : ContinuousOn (prefixMatrix (n := n)) s :=
    continuousOn_matrix fun i j => by
      simpa only [prefixMatrix_apply] using
        continuousOn_prefixDiff hU (f := fun t => t ^ j.val) (by fun_prop) i
  have hi : ContinuousOn (fun x => (prefixMatrix x)⁻¹) s := by
    intro x hx
    have hdet : (prefixMatrix x).det ≠ 0 := by rw [det_prefixMatrix hx.1]; exact one_ne_zero
    exact (continuousAt_id.matrix_inv hdet).comp_continuousWithinAt
      (f := prefixMatrix) (x := x) (hm x hx)
  exact hi.matrix_mulVec (continuousOn_pi.mpr (continuousOn_prefixDiff hU hf))

private theorem prefixDiff_eq_mulVec (f : ℝ → ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    {p : ℝ[X]} (hp : p.degree < (n : WithBot ℕ))
    (he : ∀ a : ℝ, ∀ k < #{i | x i = a}, (derivative^[k] p).eval a = iteratedDeriv k f a) :
    prefixDiff f x = prefixMatrix x *ᵥ (fun i => p.coeff i) := by
  funext i
  have heval : (fun t => p.eval t) = fun t => ∑ j : Fin n, p.coeff j * t ^ j.val := by
    exact funext (Polynomial.eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr hp))
  have hm : Monotone (Fin.take (i.val + 1) i.isLt x) :=
    hx.comp (Fin.strictMono_castLE i.isLt).monotone
  unfold prefixDiff
  rw [hm.dividedDifference_congr (g := fun t => p.eval t) ?_,
    heval, dividedDifference_sum univ (fun j : Fin n ↦ fun t ↦ p.coeff j * t ^ j.val)
      (x := Fin.take (i.val + 1) i.isLt x) (fun _ _ _ ↦ by fun_prop)]
  · rw [Matrix.mulVec_apply_eq_sum]
    simp only [prefixMatrix_apply, prefixDiff, dividedDifference_const_mul]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  intro j k hk
  rw [Polynomial.iteratedDeriv]
  refine (he _ _ (hk.trans_le ?_)).symm
  exact card_le_card_of_injOn (Fin.castLE i.isLt) (fun l hl =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2⟩)
    (Fin.castLE_injective _).injOn

/-- A polynomial of degree less than the number of sorted nodes has the computed
Hermite coefficients if it interpolates all the prescribed jets. -/
theorem hermiteCoeffs_eq_coeff (f : ℝ → ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    {p : ℝ[X]} (hp : p.degree < (n : WithBot ℕ))
    (he : ∀ a : ℝ, ∀ k < #{i | x i = a}, (derivative^[k] p).eval a = iteratedDeriv k f a) :
    hermiteCoeffs f x = fun i : Fin n => p.coeff i := by
  rw [hermiteCoeffs, prefixDiff_eq_mulVec f hx hp he]
  exact nonsing_inv_mulVec_mulVec (by rw [det_prefixMatrix hx]; exact isUnit_one) _

/-- Evaluating the polynomial with these coefficients and its formal derivatives recovers
the full prescribed jet at each node, including a node occurring several times. -/
theorem eval_iterate_derivative_hermiteCoeffs (f : ℝ → ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    (a : ℝ) {k : ℕ} (hk : k < #{i | x i = a}) :
    (derivative^[k] (∑ j : Fin n, C (hermiteCoeffs f x j) * X ^ j.val)).eval a =
      iteratedDeriv k f a := by
  obtain ⟨p, hp, he⟩ := exists_polynomial_degree_lt_eval_iterate_derivative_eq f x
  have hsum : ∑ j : Fin n, C (p.coeff j) * X ^ j.val = p := by
    simpa only [ofFn_eq_sum_monomial, toFn_apply, C_mul_X_pow_eq_monomial] using
      ofFn_comp_toFn_eq_id_of_degree_lt hp
  rw [hermiteCoeffs_eq_coeff f hx hp he, hsum]
  exact he a k hk

end TauCeti
