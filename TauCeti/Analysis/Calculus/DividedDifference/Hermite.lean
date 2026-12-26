/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DividedDifference.MeanValue
import TauCeti.Analysis.Calculus.DividedDifference.Leibniz
public import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.LinearAlgebra.HermiteInterpolation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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
  fun _ _ h => hx (show Fin.castLE i.isLt _ ≤ Fin.castLE i.isLt _ from h)

private noncomputable def prefixDiff (f : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  dividedDifference f i (initialNodes x i)

private noncomputable def prefixMatrix (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => prefixDiff (fun t => t ^ j.val) x i

private theorem det_prefixMatrix {x : Fin n → ℝ} (hx : Monotone x) :
    (prefixMatrix x).det = 1 := by
  have h (i j : Fin n) (hji : j ≤ i) :
      prefixMatrix x i j = if j = i then 1 else 0 := by
    have e := dividedDifference_polynomial (X ^ j.val) i.val
      (by simpa using (show j.val ≤ i.val from hji)) (initialNodes_mono hx i)
    simpa [prefixMatrix, prefixDiff, coeff_X_pow, Fin.val_inj, eq_comm] using e
  have hu : (prefixMatrix x).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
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
  refine continuousOn_pi.mpr fun i => ?_
  simp only [hermiteCoeffs, mulVec, dotProduct]
  exact continuousOn_finsetSum _ fun j _ =>
    ((continuousOn_pi.mp (continuousOn_pi.mp hi i) j).mul (continuousOn_prefixDiff hU hf j))

private theorem exists_interpolant (f : ℝ → ℝ) (x : Fin n → ℝ) :
    ∃ p : ℝ[X], p.degree < (n : WithBot ℕ) ∧
      ∀ a : ℝ, ∀ k < #{i | x i = a}, (derivative^[k] p).eval a = iteratedDeriv k f a := by
  let t := univ.image x
  let m (a : ℝ) := #{i | x i = a}
  have hm : ∑ a : t, m a = n := by
    rw [sum_coe_sort]
    simpa [t, m] using (card_eq_sum_card_image x univ).symm
  obtain ⟨p, hp⟩ := (ordinaryHermiteJet_bijective (a := ((↑) : t → ℝ))
    Subtype.val_injective (fun a => m a) (fun _ _ _ =>
      isUnit_iff_ne_zero.mpr (by positivity))).surjective
      (fun a k => iteratedDeriv k f a)
  refine ⟨p, ?_, fun a k hk => ?_⟩
  · have h := mem_degreeLT.mp p.property
    exact h.trans_eq (congrArg (Nat.cast : ℕ → WithBot ℕ) hm)
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
  have ha : a ∈ t := mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩
  simpa only [ordinaryHermiteJet_apply] using congrFun (congrFun hp ⟨a, ha⟩) ⟨k, hk⟩

private theorem sum_monomials {p : ℝ[X]} (hp : p.degree < (n : WithBot ℕ)) :
    ∑ j : Fin n, C (p.coeff j) * X ^ j.val = p := by
  by_cases h : p = 0
  · simp [h]
  have hn : p.natDegree < n := by rwa [degree_eq_natDegree h, Nat.cast_lt] at hp
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j)]
  exact (p.as_sum_range_C_mul_X_pow' hn).symm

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
    funext t
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using
      congrArg (eval t) (sum_monomials hp).symm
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

/-- Evaluating the polynomial with these coefficients and its formal derivatives recovers
the full prescribed jet at each node, including a node occurring several times. -/
theorem eval_iterate_derivative_hermiteCoeffs (f : ℝ → ℝ) {x : Fin n → ℝ} (hx : Monotone x)
    (a : ℝ) {k : ℕ} (hk : k < #{i | x i = a}) :
    (derivative^[k] (∑ j : Fin n, C (hermiteCoeffs f x j) * X ^ j.val)).eval a =
      iteratedDeriv k f a := by
  obtain ⟨p, hp, he⟩ := exists_interpolant f x
  have h : hermiteCoeffs f x = fun i : Fin n => p.coeff i := by
    rw [hermiteCoeffs, prefixDiff_eq_mulVec f hx hp he, mulVec_mulVec,
      nonsing_inv_mul _ (by rw [det_prefixMatrix hx]; exact isUnit_one), one_mulVec]
  rw [h, sum_monomials hp]
  exact he a k hk

end TauCeti
