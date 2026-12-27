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
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Topology.Instances.Matrix
import Mathlib.RingTheory.Polynomial.Basic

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

private def initialNodes (x : Fin n → ℝ) (i : Fin n) : Fin (i.val + 1) → ℝ :=
  fun j => x (Fin.castLE i.isLt j)

private theorem initialNodes_mono {x : Fin n → ℝ} (hx : Monotone x) (i : Fin n) :
    Monotone (initialNodes x i) :=
  fun _ _ h => hx ((Fin.castLE_le_castLE_iff i.isLt).mpr h)

private noncomputable def prefixDiff (f : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  dividedDifference f i (initialNodes x i)

private noncomputable def prefixMatrix (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => prefixDiff (fun t => t ^ j.val) x i

private theorem det_prefixMatrix {x : Fin n → ℝ} (hx : Monotone x) :
    (prefixMatrix x).det = 1 := by
  have h (i j : Fin n) (hji : j ≤ i) :
      prefixMatrix x i j = if j = i then 1 else 0 := by
    have e := dividedDifference_polynomial (X ^ j.val) i.val
      (by simpa using (Fin.le_iff_val_le_val.mp hji)) (initialNodes_mono hx i)
    simpa [prefixMatrix, prefixDiff, coeff_X_pow, Fin.val_inj, eq_comm] using e
  have hu : (prefixMatrix x).IsUpperTriangular := by
    intro i j hji
    simp only [id_eq] at hji
    rw [h i j hji.le, ite_eq_right hji.ne]
  rw [det_of_isUpperTriangular hu]
  exact prod_eq_one fun i _ => by rw [h i i le_rfl, ite_eq_left rfl]

/-- Monomial coefficients of the Hermite interpolant on a nondecreasing tuple of nodes,
computed by solving the triangular system of prefix divided differences. -/
noncomputable def hermiteCoeffs (f : ℝ → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (prefixMatrix x)⁻¹ *ᵥ prefixDiff f x

private theorem continuousOn_prefixDiff {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f U) (i : Fin n) :
    ContinuousOn (fun x => prefixDiff f x i) {x | Monotone x ∧ ∀ j, x j ∈ U} := by
  have hi : i.val ≤ n - 1 := by omega
  exact (continuousOn_dividedDifference f i hU (hf.of_le (by exact_mod_cast hi))).comp
    (f := fun x => initialNodes x i) (by unfold initialNodes; fun_prop)
    fun _ hx => ⟨initialNodes_mono hx.1 i, fun _ => hx.2 _⟩

/-- The coefficients of the Hermite interpolant vary continuously when sorted nodes move
in an open set, even when their multiplicities change. -/
theorem continuousOn_hermiteCoeffs {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f U) :
    ContinuousOn (hermiteCoeffs (n := n) f) {x | Monotone x ∧ ∀ i, x i ∈ U} := by
  let s := {x : Fin n → ℝ | Monotone x ∧ ∀ i, x i ∈ U}
  have hm : ContinuousOn (prefixMatrix (n := n)) s :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      continuousOn_prefixDiff hU (f := fun t => t ^ (j : Fin n).val) (by fun_prop) i
  have hi : ContinuousOn (fun x => (prefixMatrix x)⁻¹) s := by
    intro x hx
    refine (continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (hm x hx)
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv,
      det_prefixMatrix hx.1]
    exact continuousAt_inv₀ one_ne_zero
  exact hi.matrix_mulVec (continuousOn_pi.mpr (continuousOn_prefixDiff hU hf))

private theorem sum_monomials {p : ℝ[X]} (hp : p.degree < (n : WithBot ℕ)) :
    ∑ j : Fin n, C (p.coeff j) * X ^ j.val = p :=
  (Polynomial.sum_fin (fun i a => C a * X ^ i) (by simp) hp).trans p.sum_C_mul_X_pow_eq

private theorem dividedDifference_monomial_sum (c : Fin n → ℝ) (s : Finset (Fin n))
    (r : ℕ) (z : Fin (r + 1) → ℝ) :
    dividedDifference (fun t => ∑ j ∈ s, c j * t ^ j.val) r z =
      ∑ j ∈ s, c j * dividedDifference (fun t => t ^ j.val) r z := by
  induction s using Finset.induction_on with
  | empty => simp [dividedDifference_const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [dividedDifference_add _ (by intro; fun_prop)
      (by intro; exact (ContDiff.sum fun _ _ => by fun_prop).contDiffAt),
      dividedDifference_const_mul, ih]

private theorem prefixDiff_eq_mulVec (f : ℝ → ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    {p : ℝ[X]} (hp : p.degree < (n : WithBot ℕ))
    (he : ∀ a : ℝ, ∀ k < #{i | x i = a}, (derivative^[k] p).eval a = iteratedDeriv k f a) :
    prefixDiff f x = prefixMatrix x *ᵥ (fun i => p.coeff i) := by
  funext i
  have heval : (fun t => p.eval t) = fun t => ∑ j : Fin n, p.coeff j * t ^ j.val := by
    exact funext (Polynomial.eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr hp))
  unfold prefixDiff
  rw [(initialNodes_mono hx i).dividedDifference_congr (g := fun t => p.eval t) ?_,
    heval, dividedDifference_monomial_sum]
  · exact sum_congr rfl fun _ _ => mul_comm _ _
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
  rw [hermiteCoeffs_eq_coeff f hx hp he, sum_monomials hp]
  exact he a k hk

end TauCeti
