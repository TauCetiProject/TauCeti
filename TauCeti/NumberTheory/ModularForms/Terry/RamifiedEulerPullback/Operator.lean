/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Guujincheng
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Analysis.ODE.Complex.LinearEquation

/-!
# Ramified pullback of Euler equations

This file is a derived extension of the analytic differential-equation work in
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in
TauCetiRoadmap PR #5007.  It records the actual Euler jets of functions and the
coefficient scaling for the ramified map `q = z ^ e`.
-/

@[expose] public section

open scoped BigOperators

namespace TauCeti
namespace RamifiedEulerPullback

/-- The ramified coordinate map `z ↦ z ^ e`. -/
def powerMap (e : ℕ) (z : ℂ) : ℂ := z ^ e

@[simp]
theorem powerMap_one (z : ℂ) : powerMap 1 z = z := by
  simp [powerMap]

theorem powerMap_comp (d e : ℕ) (z : ℂ) :
    powerMap e (powerMap d z) = powerMap (d * e) z := by
  simp [powerMap, pow_mul]

/-- The Euler derivative `θ f(z) = z f'(z)`. -/
noncomputable def theta (f : ℂ → ℂ) (z : ℂ) : ℂ := z * fderiv ℂ f z 1

theorem differentiableAt_powerMap (e : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (powerMap e) z := by
  change DifferentiableAt ℂ (fun w : ℂ ↦ w ^ e) z
  fun_prop

theorem fderiv_powerMap_apply_one (e : ℕ) (z : ℂ) :
    fderiv ℂ (powerMap e) z 1 = (e : ℂ) * z ^ (e - 1) := by
  change fderiv ℂ (fun w : ℂ ↦ w ^ e) z 1 = (e : ℂ) * z ^ (e - 1)
  rw [fderiv_pow_ring]
  simp [nsmul_eq_mul, smul_eq_mul]

/-- The first-order analytic chain rule for the ramified coordinate. -/
theorem theta_comp_powerMap (e : ℕ) (f : ℂ → ℂ) (z : ℂ)
    (hf : DifferentiableAt ℂ f (powerMap e z)) :
    theta (f ∘ powerMap e) z = (e : ℂ) * theta f (powerMap e z) := by
  unfold theta
  have hcomp := fderiv_comp (x := z) (f := powerMap e) (g := f) hf
    (differentiableAt_powerMap e z)
  rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_powerMap_apply_one]
  have hlin :
      fderiv ℂ f (powerMap e z) ((e : ℂ) * z ^ (e - 1)) =
        ((e : ℂ) * z ^ (e - 1)) * fderiv ℂ f (powerMap e z) 1 := by
    simpa only [smul_eq_mul, mul_one] using
      (fderiv ℂ f (powerMap e z)).map_smul ((e : ℂ) * z ^ (e - 1)) (1 : ℂ)
  rw [hlin]
  by_cases he : e = 0
  · simp [he]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    simp only [powerMap, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ,
      Nat.cast_add, Nat.cast_one]
    ring_nf

/-- The Euler derivative commutes with multiplication by a constant. -/
theorem theta_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℂ f z) :
    theta (fun w ↦ c * f w) z = c * theta f z := by
  unfold theta
  rw [fderiv_const_mul hf c]
  change z * (c * fderiv ℂ f z 1) = c * (z * fderiv ℂ f z 1)
  ring_nf

/-- The Euler derivative distributes over a finite sum of differentiable
functions. -/
theorem theta_finset_sum {ι : Type*} (u : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ u, DifferentiableAt ℂ (f i) z) :
    theta (fun w ↦ ∑ i ∈ u, f i w) z = ∑ i ∈ u, theta (f i) z := by
  unfold theta
  rw [fderiv_apply_one_eq_deriv, deriv_fun_sum hf]
  simp only [fderiv_apply_one_eq_deriv, Finset.mul_sum]

/-- The ordinary-derivative expression for the `n`-th Euler derivative. -/
noncomputable def ordinaryExpansion (n : ℕ) (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.stirlingSecond j : ℂ) * (z ^ j * iteratedDeriv j y z)

/-- An ordinary expansion may be padded to any larger derivative order;
the added Stirling coefficients vanish. -/
theorem ordinaryExpansion_eq_sum_range_of_le {n m : ℕ} (h : n ≤ m)
    (y : ℂ → ℂ) (z : ℂ) :
    ordinaryExpansion n y z =
      ∑ j ∈ Finset.range (m + 1),
        (n.stirlingSecond j : ℂ) * (z ^ j * iteratedDeriv j y z) := by
  unfold ordinaryExpansion
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1))
  intro j _hjm hjn
  have hjn' : ¬j < n + 1 := by simpa using hjn
  have hnj : n < j := by omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hnj, Nat.cast_zero, zero_mul]

/-- Differentiating one ordinary term gives the two adjacent terms in the
Stirling recurrence. -/
theorem theta_ordinaryTerm (j : ℕ) (y : ℂ → ℂ) (z : ℂ)
    (hy : ContDiff ℂ (j + 1) y) :
    theta (fun w ↦ w ^ j * iteratedDeriv j y w) z =
      (j : ℂ) * z ^ j * iteratedDeriv j y z +
        z ^ (j + 1) * iteratedDeriv (j + 1) y z := by
  rw [theta, fderiv_apply_one_eq_deriv]
  rw [deriv_fun_mul (by fun_prop)
    ((ContDiff.differentiable_iteratedDeriv' j hy) z)]
  rw [deriv_pow_field, ← congrFun (iteratedDeriv_succ (n := j) (f := y)) z]
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, pow_succ,
      Nat.cast_add, Nat.cast_one]
    ring_nf

/-- Pointwise form of `theta_ordinaryTerm`; only smoothness near the evaluation
point is needed. -/
theorem theta_ordinaryTerm_of_contDiffAt (j : ℕ) (y : ℂ → ℂ) (z : ℂ)
    (hy : ContDiffAt ℂ (j + 1) y z) :
    theta (fun w ↦ w ^ j * iteratedDeriv j y w) z =
      (j : ℂ) * z ^ j * iteratedDeriv j y z +
        z ^ (j + 1) * iteratedDeriv (j + 1) y z := by
  have hiter : DifferentiableAt ℂ (iteratedDeriv j y) z := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin j) ℂ).symm.differentiableAt.comp z
      (hy.differentiableAt_iteratedFDeriv (by exact_mod_cast j.lt_succ_self))
  rw [theta, fderiv_apply_one_eq_deriv]
  rw [deriv_fun_mul (by fun_prop) hiter]
  rw [deriv_pow_field, ← congrFun (iteratedDeriv_succ (n := j) (f := y)) z]
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    ring_nf

private theorem stirlingSecond_step (n : ℕ) (a : ℕ → ℂ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.stirlingSecond j : ℂ) * ((j : ℂ) * a j + a (j + 1)) =
      ∑ j ∈ Finset.range (n + 2), ((n + 1).stirlingSecond j : ℂ) * a j := by
  have hshift :
      ∑ j ∈ Finset.range (n + 1),
          (n.stirlingSecond j : ℂ) * ((j : ℂ) * a j) =
        ∑ j ∈ Finset.range (n + 1),
          (((j + 1 : ℕ) : ℂ) * (n.stirlingSecond (j + 1) : ℂ)) * a (j + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.cast_zero, zero_mul, mul_zero,
      Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero]
    simp only [add_zero]
    apply Finset.sum_congr rfl
    intro j _
    ring_nf
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, hshift]
  conv_rhs =>
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [show n + 1 = Nat.succ n by omega, Nat.stirlingSecond_succ_zero,
    Nat.cast_zero, zero_mul]
  simp_rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul]
  simp only [add_zero]
  simp_rw [Finset.sum_add_distrib]
  simp only [Nat.cast_add, Nat.cast_one, one_mul]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring_nf

/-- One actual Euler differentiation advances the ordinary-derivative
Stirling expansion. -/
theorem theta_ordinaryExpansion (n : ℕ) (y : ℂ → ℂ) (z : ℂ)
    (hy : ContDiff ℂ (n + 1) y) :
    theta (ordinaryExpansion n y) z = ordinaryExpansion (n + 1) y z := by
  have hyj (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : ContDiff ℂ (j + 1) y := by
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    apply hy.of_le
    exact_mod_cast (show j + 1 ≤ n + 1 by omega)
  have hdiff (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      DifferentiableAt ℂ (fun w ↦ w ^ j * iteratedDeriv j y w) z :=
    (differentiableAt_id.pow j).mul
      ((ContDiff.differentiable_iteratedDeriv' j (hyj j hj)) z)
  calc
    theta (ordinaryExpansion n y) z =
        ∑ j ∈ Finset.range (n + 1),
          (n.stirlingSecond j : ℂ) *
            theta (fun w ↦ w ^ j * iteratedDeriv j y w) z := by
      change theta (fun w ↦ ∑ j ∈ Finset.range (n + 1),
        (n.stirlingSecond j : ℂ) * (w ^ j * iteratedDeriv j y w)) z = _
      rw [theta_finset_sum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [theta_const_mul]
        exact hdiff j hj
      · intro j hj
        exact (hdiff j hj).const_mul (n.stirlingSecond j : ℂ)
    _ = ∑ j ∈ Finset.range (n + 1),
        (n.stirlingSecond j : ℂ) *
          ((j : ℂ) * (z ^ j * iteratedDeriv j y z) +
            z ^ (j + 1) * iteratedDeriv (j + 1) y z) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [theta_ordinaryTerm j y z (hyj j hj)]
      ring_nf
    _ = ordinaryExpansion (n + 1) y z := by
      simpa [ordinaryExpansion, Nat.add_assoc] using
        (stirlingSecond_step n (fun j ↦ z ^ j * iteratedDeriv j y z))

/-- The Stirling recurrence is local at the evaluation point. -/
theorem theta_ordinaryExpansion_of_contDiffAt (n : ℕ) (y : ℂ → ℂ) (z : ℂ)
    (hy : ContDiffAt ℂ (n + 1) y z) :
    theta (ordinaryExpansion n y) z = ordinaryExpansion (n + 1) y z := by
  have hyj (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : ContDiffAt ℂ (j + 1) y z := by
    apply hy.of_le
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    exact_mod_cast (show j + 1 ≤ n + 1 by omega)
  have hdiff (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      DifferentiableAt ℂ (fun w ↦ w ^ j * iteratedDeriv j y w) z :=
    (differentiableAt_id.pow j).mul
      (by
        rw [iteratedDeriv_eq_equiv_comp]
        exact (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin j) ℂ).symm.differentiableAt.comp z
          ((hyj j hj).differentiableAt_iteratedFDeriv
            (by exact_mod_cast j.lt_succ_self)))
  calc
    theta (ordinaryExpansion n y) z =
        ∑ j ∈ Finset.range (n + 1),
          (n.stirlingSecond j : ℂ) *
            theta (fun w ↦ w ^ j * iteratedDeriv j y w) z := by
      change theta (fun w ↦ ∑ j ∈ Finset.range (n + 1),
        (n.stirlingSecond j : ℂ) * (w ^ j * iteratedDeriv j y w)) z = _
      rw [theta_finset_sum]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [theta_const_mul]
        exact hdiff j hj
      · intro j hj
        exact (hdiff j hj).const_mul (n.stirlingSecond j : ℂ)
    _ = ∑ j ∈ Finset.range (n + 1),
        (n.stirlingSecond j : ℂ) *
          ((j : ℂ) * (z ^ j * iteratedDeriv j y z) +
            z ^ (j + 1) * iteratedDeriv (j + 1) y z) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [theta_ordinaryTerm_of_contDiffAt j y z (hyj j hj)]
      ring_nf
    _ = ordinaryExpansion (n + 1) y z := by
      simpa [ordinaryExpansion, Nat.add_assoc] using
        (stirlingSecond_step n (fun j ↦ z ^ j * iteratedDeriv j y z))

/-- On an open domain, actual iterated Euler derivatives agree pointwise with
their ordinary-derivative Stirling expansions under local smoothness. -/
theorem theta_iterate_eq_ordinaryExpansion_on (n : ℕ) (y : ℂ → ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hy : ContDiffOn ℂ n y U) :
    Set.EqOn ((theta^[n]) y) (ordinaryExpansion n y) U := by
  induction n with
  | zero =>
      intro z _
      simp [ordinaryExpansion]
  | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      have hyn : ContDiffOn ℂ n y U := hy.of_le (by exact_mod_cast Nat.le_succ n)
      have heq : (theta^[n]) y =ᶠ[nhds z] ordinaryExpansion n y := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact ih hyn hw
      unfold theta
      change z * fderiv ℂ ((theta^[n]) y) z 1 =
        ordinaryExpansion (n + 1) y z
      rw [heq.fderiv_eq]
      exact theta_ordinaryExpansion_of_contDiffAt n y z
        ((hy z hz).contDiffAt (hU.mem_nhds hz))

/-- The finite Stirling expansion is differentiable at a point whenever the
underlying function has one additional derivative there. -/
theorem differentiableAt_ordinaryExpansion (n : ℕ) (y : ℂ → ℂ)
    (z : ℂ) (hy : ContDiffAt ℂ (n + 1) y z) :
    DifferentiableAt ℂ (ordinaryExpansion n y) z := by
  unfold ordinaryExpansion
  have hsum : DifferentiableAt ℂ
      (∑ j ∈ Finset.range (n + 1), fun w ↦
        (n.stirlingSecond j : ℂ) * (w ^ j * iteratedDeriv j y w)) z := by
    apply DifferentiableAt.sum
    intro j hj
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.mul
    · exact differentiableAt_id.pow j
    · rw [iteratedDeriv_eq_equiv_comp]
      apply (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin j) ℂ).symm.differentiableAt.comp z
      apply hy.differentiableAt_iteratedFDeriv
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      exact_mod_cast hj'
  rw [show (fun w ↦ ∑ j ∈ Finset.range (n + 1),
      (n.stirlingSecond j : ℂ) * (w ^ j * iteratedDeriv j y w)) =
      (∑ j ∈ Finset.range (n + 1), fun w ↦
        (n.stirlingSecond j : ℂ) * (w ^ j * iteratedDeriv j y w)) by
    funext w
    simp only [Finset.sum_apply]]
  exact hsum

/-- The actual `n`-fold Euler derivative is the Stirling-number combination
of the ordinary derivatives of orders at most `n`. -/
theorem theta_iterate_eq_ordinaryExpansion (n : ℕ) (y : ℂ → ℂ) (z : ℂ)
    (hy : ContDiff ℂ n y) :
    (theta^[n]) y z = ordinaryExpansion n y z := by
  induction n generalizing y z with
  | zero => simp [ordinaryExpansion]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hyn : ContDiff ℂ n y := hy.of_le (by exact_mod_cast Nat.le_succ n)
    have hfun : (theta^[n]) y = ordinaryExpansion n y := by
      funext w
      exact ih y w hyn
    rw [hfun]
    exact theta_ordinaryExpansion n y z (by simpa [Nat.succ_eq_add_one] using hy)

/-- Actual iterated Euler derivatives of a function on a domain.

The recurrence is part of the data, so later equation statements concern
actual derivatives rather than an unrelated formal coefficient sequence. -/
structure EulerJet (U : Set ℂ) (y : ℂ → ℂ) where
  /-- The value of the `n`-th Euler derivative. -/
  value : ℕ → ℂ → ℂ
  value_zero : ∀ z ∈ U, value 0 z = y z
  value_succ : ∀ n z, z ∈ U → value (n + 1) z = theta (value n) z

namespace EulerJet

/-- On an open domain, the recursively supplied Euler jet is forced to be the
actual iterated Euler derivative of its underlying function. -/
theorem value_eq_iterate {U : Set ℂ} {y : ℂ → ℂ} (J : EulerJet U y)
    (hU : IsOpen U) :
    ∀ n, Set.EqOn (J.value n) ((theta^[n]) y) U := by
  intro n
  induction n with
  | zero =>
      intro z hz
      simpa using J.value_zero z hz
  | succ n ih =>
      intro z hz
      rw [J.value_succ n z hz, Function.iterate_succ_apply']
      unfold theta
      change z * fderiv ℂ (J.value n) z 1 =
        z * fderiv ℂ ((theta^[n]) y) z 1
      have heq : J.value n =ᶠ[nhds z] (theta^[n]) y := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact ih hw
      rw [heq.fderiv_eq]

/-- The ramified jet. Its `n`-th entry has the exact factor `e ^ n`. -/
def pullback {U : Set ℂ} {y : ℂ → ℂ} (e : ℕ) (J : EulerJet U y) :
    ℕ → ℂ → ℂ :=
  fun n z ↦ (e : ℂ) ^ n * J.value n (powerMap e z)

@[simp]
theorem pullback_zero {U : Set ℂ} {y : ℂ → ℂ} (e : ℕ) (J : EulerJet U y)
    (z : ℂ) (hz : powerMap e z ∈ U) : J.pullback e 0 z = y (powerMap e z) := by
  simp [pullback, J.value_zero _ hz]

/-- The scaled pullback sequence is an actual Euler jet whenever the original
jet entries are differentiable and the ramified domain maps to the original
domain. This is the complete all-order chain rule in recursive form. -/
noncomputable def pullbackJet {U V : Set ℂ} {y : ℂ → ℂ} (e : ℕ) (J : EulerJet U y)
    (hmap : ∀ z ∈ V, powerMap e z ∈ U)
    (hdiff : ∀ n z, z ∈ U → DifferentiableAt ℂ (J.value n) z) :
    EulerJet V (y ∘ powerMap e) where
  value := J.pullback e
  value_zero z hz := by
    simpa [Function.comp_apply] using J.pullback_zero e z (hmap z hz)
  value_succ n z hz := by
    change (e : ℂ) ^ (n + 1) * J.value (n + 1) (powerMap e z) =
      theta (fun w ↦ (e : ℂ) ^ n * J.value n (powerMap e w)) z
    rw [J.value_succ n (powerMap e z) (hmap z hz)]
    rw [theta_const_mul]
    · change (e : ℂ) ^ (n + 1) * theta (J.value n) (powerMap e z) =
        (e : ℂ) ^ n * theta (J.value n ∘ powerMap e) z
      rw [theta_comp_powerMap]
      · simp only [pow_succ]
        ring_nf
      · exact hdiff n (powerMap e z) (hmap z hz)
    · have houter : DifferentiableAt ℂ (J.value n) (powerMap e z) :=
        hdiff n (powerMap e z) (hmap z hz)
      have hinner : DifferentiableAt ℂ (powerMap e) z := differentiableAt_powerMap e z
      exact houter.comp z hinner

end EulerJet

/-- A monic Euler equation of order `s` with actual coefficient functions. -/
structure Equation (s : ℕ) where
  /-- The coefficient of the `j`-th Euler derivative, for `j < s`. -/
  coefficient : Fin s → ℂ → ℂ

namespace Equation

@[ext]
theorem ext {s : ℕ} {E F : Equation s}
    (h : ∀ j z, E.coefficient j z = F.coefficient j z) : E = F := by
  cases E with
  | mk ec =>
    cases F with
    | mk fc =>
      congr
      funext j z
      exact h j z

/-- The indicial polynomial of an actual Euler equation, obtained from the
values at the singular point of its actual coefficient functions. -/
noncomputable def indicial {s : ℕ} (E : Equation s) : Polynomial ℂ :=
  Polynomial.X ^ s +
    ∑ j : Fin s, Polynomial.C (E.coefficient j 0) * Polynomial.X ^ (j : ℕ)

@[simp]
theorem eval_indicial {s : ℕ} (E : Equation s) (x : ℂ) :
    E.indicial.eval x = x ^ s + ∑ j : Fin s, E.coefficient j 0 * x ^ (j : ℕ) := by
  rw [indicial, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  change (Polynomial.evalRingHom x)
    (∑ j : Fin s, Polynomial.C (E.coefficient j 0) * Polynomial.X ^ (j : ℕ)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp

/-- Evaluation of a monic Euler equation on a supplied actual Euler jet. -/
def apply {s : ℕ} (E : Equation s) (J : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  J s z + ∑ j : Fin s, E.coefficient j z * J j z

/-- The same Euler equation written using actual ordinary derivatives through
the native finite Stirling expansion. -/
noncomputable def ordinaryApply {s : ℕ} (E : Equation s) (y : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  ordinaryExpansion s y z +
    ∑ j : Fin s, E.coefficient j z * ordinaryExpansion j y z

/-- The coefficient left after extracting the exact `z ^ k` factor from the
`k`-th ordinary derivative in an Euler equation. -/
noncomputable def ordinaryCoefficient {s : ℕ} (E : Equation s) (k : ℕ)
    (z : ℂ) : ℂ :=
  (s.stirlingSecond k : ℂ) +
    ∑ j : Fin s, E.coefficient j z * ((j : ℕ).stirlingSecond k : ℂ)

/-- The ordinary form of an Euler equation has an explicit `z ^ k` factor
in every coefficient, which is the regular-singular divisibility property. -/
theorem ordinaryApply_eq_sum_ordinaryCoefficient {s : ℕ} (E : Equation s)
    (y : ℂ → ℂ) (z : ℂ) :
    E.ordinaryApply y z =
      ∑ k ∈ Finset.range (s + 1),
        E.ordinaryCoefficient k z * (z ^ k * iteratedDeriv k y z) := by
  calc
    E.ordinaryApply y z = ordinaryExpansion s y z +
        ∑ j : Fin s, E.coefficient j z *
          (∑ k ∈ Finset.range (s + 1),
            ((j : ℕ).stirlingSecond k : ℂ) *
              (z ^ k * iteratedDeriv k y z)) := by
      unfold ordinaryApply
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [ordinaryExpansion_eq_sum_range_of_le
        (Nat.le_of_lt j.isLt) y z]
    _ = ∑ k ∈ Finset.range (s + 1),
        E.ordinaryCoefficient k z * (z ^ k * iteratedDeriv k y z) := by
      unfold ordinaryExpansion ordinaryCoefficient
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [add_mul, Finset.sum_mul]
      simp only [mul_assoc]

/-- The extracted highest-order ordinary coefficient is exactly one. -/
@[simp]
theorem ordinaryCoefficient_top {s : ℕ} (E : Equation s) (z : ℂ) :
    E.ordinaryCoefficient s z = 1 := by
  unfold ordinaryCoefficient
  rw [Nat.stirlingSecond_self]
  simp only [Nat.cast_one]
  rw [Finset.sum_eq_zero]
  · exact add_zero 1
  · intro j _
    rw [Nat.stirlingSecond_eq_zero_of_lt j.isLt, Nat.cast_zero, mul_zero]

private theorem X_pow_eq_sum_stirling_descPochhammer (m : ℕ) :
    (Polynomial.X ^ m : Polynomial ℂ) =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (m.stirlingSecond k : ℂ) *
          descPochhammer ℂ k := by
  have hP : (Polynomial.X ^ m : Polynomial ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (m.stirlingSecond k : Polynomial ℤ) *
          descPochhammer ℤ k := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.infinite_of_injective_forall_mem
        (f := (Nat.cast : ℕ → ℤ)) Nat.cast_injective fun n ↦ ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_natCast,
      descPochhammer_eval_eq_descFactorial]
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n m
  apply Polynomial.funext
  intro x
  have hD (k : ℕ) :
      Polynomial.aeval x (descPochhammer ℤ k) =
        (descPochhammer ℂ k).eval x := by
    rw [Polynomial.aeval_def, algebraMap_int_eq, Polynomial.eval₂_eq_eval_map,
      descPochhammer_map]
  simpa [hD, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] using congrArg (Polynomial.aeval x) hP

private theorem X_pow_eq_sum_stirling_descPochhammer_of_le {m s : ℕ}
    (h : m ≤ s) :
    (Polynomial.X ^ m : Polynomial ℂ) =
      ∑ k ∈ Finset.range (s + 1),
        Polynomial.C (m.stirlingSecond k : ℂ) *
          descPochhammer ℂ k := by
  rw [X_pow_eq_sum_stirling_descPochhammer]
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1))
  intro k hks hkm
  rw [Finset.mem_range] at hks hkm
  rw [Nat.stirlingSecond_eq_zero_of_lt
      (Nat.lt_of_succ_le (Nat.le_of_not_gt hkm)),
    Nat.cast_zero, Polynomial.C_0, zero_mul]

/-- The indicial polynomial written in the actual ordinary-coordinate
falling-factorial basis. -/
theorem indicial_eq_sum_ordinaryCoefficient_descPochhammer {s : ℕ}
    (E : Equation s) :
    E.indicial = ∑ k ∈ Finset.range (s + 1),
      Polynomial.C (E.ordinaryCoefficient k 0) *
        descPochhammer ℂ k := by
  calc
    E.indicial = Polynomial.X ^ s +
        ∑ j : Fin s, Polynomial.C (E.coefficient j 0) *
          (∑ k ∈ Finset.range (s + 1),
            Polynomial.C ((j : ℕ).stirlingSecond k : ℂ) *
              descPochhammer ℂ k) := by
      unfold indicial
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [X_pow_eq_sum_stirling_descPochhammer_of_le (Nat.le_of_lt j.isLt)]
    _ = ∑ k ∈ Finset.range (s + 1),
        Polynomial.C (E.ordinaryCoefficient k 0) *
          descPochhammer ℂ k := by
      rw [X_pow_eq_sum_stirling_descPochhammer]
      unfold ordinaryCoefficient
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_add, map_sum, map_mul]
      rw [add_mul, Finset.sum_mul]
      simp only [mul_assoc]

/-- Analytic ordinary-coordinate coefficients after the common factor `z^s`
has been removed.  The factorization is the essential analytic datum: mere
vanishing of the lower Euler-to-ordinary coefficients at zero would not
exclude hidden poles or logarithmic local solutions. -/
structure OrdinaryModel {s : ℕ} (E : Equation s) (U : Set ℂ) where
  /-- The monic ordinary-equation coefficient of the `k`-th derivative. -/
  coefficient : Fin s → ℂ → ℂ
  /-- The divided coefficients are analytic on the ordinary neighborhood. -/
  coefficient_analyticOnNhd : ∀ k, AnalyticOnNhd ℂ (coefficient k) U
  /-- Exact analytic divisibility by the power forced by Euler conversion. -/
  ordinaryCoefficient_eq : ∀ (k : Fin s) z, z ∈ U →
    E.ordinaryCoefficient k z = z ^ (s - (k : ℕ)) * coefficient k z

/-- The origin is an actual ordinary point after ordinary-coordinate
conversion when the exact analytic divisibility holds on a neighborhood of
zero. -/
def IsOrdinaryAtOrigin {s : ℕ} (E : Equation s) : Prop :=
  ∃ U : Set ℂ, U ∈ nhds (0 : ℂ) ∧ Nonempty (E.OrdinaryModel U)

/-- An ordinary model on an actual open neighborhood of the origin.  This is
the domain shape consumed by the native analytic ODE interfaces. -/
structure OrdinaryNeighborhood {s : ℕ} (E : Equation s) where
  /-- The open neighborhood on which the ordinary-coordinate model is valid. -/
  domain : TopologicalSpace.Opens ℂ
  zero_mem : (0 : ℂ) ∈ domain
  /-- The analytic ordinary-coordinate model on `domain`. -/
  model : E.OrdinaryModel domain

/-- Neighborhood-form ordinary data can always be restricted to a genuine
open neighborhood, retaining both analyticity and the exact factorization. -/
theorem exists_ordinaryNeighborhood {s : ℕ} (E : Equation s)
    (hE : E.IsOrdinaryAtOrigin) : Nonempty E.OrdinaryNeighborhood := by
  rcases hE with ⟨U, hU, ⟨O⟩⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, h0V⟩
  exact ⟨{
    domain := ⟨V, hVopen⟩
    zero_mem := h0V
    model := {
      coefficient := O.coefficient
      coefficient_analyticOnNhd := fun k ↦ (O.coefficient_analyticOnNhd k).mono hVU
      ordinaryCoefficient_eq := fun k z hz ↦ O.ordinaryCoefficient_eq k z (hVU hz) } }⟩

/-- An ordinary model restricted to an actual positive-radius disc about the
origin.  This is the precise domain required by the native initial-jet
equivalence for analytic linear equations. -/
structure OrdinaryBall {s : ℕ} (E : Equation s) where
  /-- The positive radius of the ordinary disc. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The analytic ordinary-coordinate model on the disc of radius `radius`. -/
  model : E.OrdinaryModel (Metric.ball 0 radius)

/-- Every genuine ordinary neighborhood contains a positive-radius disc on
which the same divided coefficients remain analytic and retain their exact
Euler-to-ordinary factorization. -/
theorem exists_ordinaryBall {s : ℕ} (E : Equation s)
    (hE : E.IsOrdinaryAtOrigin) : Nonempty E.OrdinaryBall := by
  rcases hE with ⟨U, hU, ⟨O⟩⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hrU⟩
  exact ⟨{
    radius := r
    radius_pos := hr
    model := {
      coefficient := O.coefficient
      coefficient_analyticOnNhd := fun k ↦
        (O.coefficient_analyticOnNhd k).mono hrU
      ordinaryCoefficient_eq := fun k z hz ↦
        O.ordinaryCoefficient_eq k z (hrU hz) } }⟩

namespace OrdinaryBall

/-- The native monic analytic equation obtained after dividing the Euler
equation by its exact common factor on an ordinary disc. -/
noncomputable def linearEquation {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) :
    TauCeti.LinearEquation
      ⟨Metric.ball (0 : ℂ) B.radius, Metric.isOpen_ball⟩ s where
  order_pos := hs
  coeff k := HolomorphicFunctions.of _ (B.model.coefficient k)
    (B.model.coefficient_analyticOnNhd k).differentiableOn

/-- On the ordinary disc, the coefficients of the native monic equation are
exactly the divided Euler coefficients, rather than unrelated supplied
functions. -/
@[simp]
theorem extend_linearEquation_coeff {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) (k : Fin s) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) B.radius) :
    HolomorphicFunctions.extend ((B.linearEquation hs).coeff k) z =
      B.model.coefficient k z := by
  exact HolomorphicFunctions.extend_of
    (B.model.coefficient_analyticOnNhd k).differentiableOn hz

/-- Native analytic solutions on an ordinary disc are classified by their
complete unscaled initial jet at the origin. -/
noncomputable def initialJetEquiv {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) :
    (B.linearEquation hs).solutionSpace ≃ₗ[ℂ] (Fin s → ℂ) :=
  TauCeti.LinearEquation.initialJetEquivBall B.radius_pos (B.linearEquation hs)

/-- On the ordinary disc, evaluation of the full jet at any point is a linear
isomorphism.  Injectivity is analytic uniqueness on the connected disc;
surjectivity follows by transporting to the centre-jet coordinates and using
finite dimensionality. -/
noncomputable def initialJetEquivAt {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) B.radius) :
    (B.linearEquation hs).solutionSpace ≃ₗ[ℂ] (Fin s → ℂ) := by
  let J := (B.linearEquation hs).initialJet hz₀
  let e₀ := B.initialJetEquiv hs
  have hJ : Function.Injective J :=
    (B.linearEquation hs).initialJet_injective_of_isPreconnected
      (convex_ball (0 : ℂ) B.radius).isPreconnected hz₀
  let F : (Fin s → ℂ) →ₗ[ℂ] (Fin s → ℂ) := J.comp e₀.symm.toLinearMap
  have hF : Function.Injective F := hJ.comp e₀.symm.injective
  have hFsurj : Function.Surjective F := F.surjective_of_injective hF
  refine LinearEquiv.ofBijective J ⟨hJ, ?_⟩
  intro c
  obtain ⟨x, hx⟩ := hFsurj c
  exact ⟨e₀.symm x, hx⟩

@[simp]
theorem initialJetEquivAt_apply {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) B.radius)
    (f : (B.linearEquation hs).solutionSpace) :
    B.initialJetEquivAt hs hz₀ f = (B.linearEquation hs).initialJet hz₀ f := rfl

/-- The canonical native ordinary-point basis, obtained by prescribing the
standard unscaled initial jets at the origin. -/
noncomputable def solutionBasis {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) :
    Module.Basis (Fin s) ℂ (B.linearEquation hs).solutionSpace :=
  (Pi.basisFun ℂ (Fin s)).map (B.initialJetEquiv hs).symm

/-- The ordinary-point basis is complete: every native analytic solution is
its finite coordinate expansion.  Consequently there is no further
holomorphic logarithmic mode outside this family. -/
theorem solution_eq_sum_basis_repr {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s)
    (f : (B.linearEquation hs).solutionSpace) :
    ∑ i, ((B.solutionBasis hs).repr f) i • B.solutionBasis hs i = f := by
  exact (B.solutionBasis hs).sum_repr f

end OrdinaryBall

namespace OrdinaryModel

/-- After division by the common factor `z^s`, the Euler equation is exactly
the displayed monic analytic ordinary equation. -/
theorem ordinaryApply_eq {s : ℕ} {E : Equation s} {U : Set ℂ}
    (O : E.OrdinaryModel U) (y : ℂ → ℂ) {z : ℂ} (hz : z ∈ U) :
    E.ordinaryApply y z = z ^ s *
      (iteratedDeriv s y z +
        ∑ k : Fin s, O.coefficient k z * iteratedDeriv (k : ℕ) y z) := by
  rw [E.ordinaryApply_eq_sum_ordinaryCoefficient]
  rw [Finset.sum_range_succ, E.ordinaryCoefficient_top]
  rw [← Fin.sum_univ_eq_sum_range, mul_add, Finset.mul_sum]
  simp only [one_mul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [O.ordinaryCoefficient_eq k z hz]
  have hpow : z ^ (s - (k : ℕ)) * z ^ (k : ℕ) = z ^ s := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt k.isLt)]
  calc
    _ = (z ^ (s - (k : ℕ)) * z ^ (k : ℕ)) *
        (O.coefficient k z * iteratedDeriv (k : ℕ) y z) := by ring
    _ = z ^ s * (O.coefficient k z * iteratedDeriv (k : ℕ) y z) := by rw [hpow]

end OrdinaryModel

namespace OrdinaryBall

/-- A solution of the native monic equation satisfies the exact ordinary
derivative expression attached to the original Euler equation. -/
theorem euler_ordinaryApply_eq_zero {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {y : ℂ → ℂ}
    (hy : (B.linearEquation hs).IsSolution y) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) B.radius) : E.ordinaryApply y z = 0 := by
  rw [B.model.ordinaryApply_eq y hz]
  have hsum : (∑ k, B.model.coefficient k z * iteratedDeriv (k : ℕ) y z) =
      ∑ k, HolomorphicFunctions.extend ((B.linearEquation hs).coeff k) z *
        iteratedDeriv (k : ℕ) y z := by
    apply Finset.sum_congr rfl
    intro k _
    rw [B.extend_linearEquation_coeff hs k hz]
  rw [hsum, hy.eq_zero z hz]
  simp only [mul_zero]

/-- The ordinary derivatives of a native analytic solution form its genuine
Euler jet on the ordinary disc. -/
noncomputable def IsSolution.eulerJet {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {y : ℂ → ℂ}
    (hy : (B.linearEquation hs).IsSolution y) :
    EulerJet (Metric.ball (0 : ℂ) B.radius) y where
  value n := ordinaryExpansion n y
  value_zero z _ := by simp [ordinaryExpansion]
  value_succ n z hz := (theta_ordinaryExpansion_of_contDiffAt n y z
    ((hy.analyticOnNhd z hz).contDiffAt)).symm

end OrdinaryBall

/-- Analytic divisibility implies the lower ordinary coefficients vanish at
the origin, with the correct positive order. -/
theorem ordinaryCoefficient_zero_of_isOrdinaryAtOrigin {s : ℕ}
    (E : Equation s) (hE : E.IsOrdinaryAtOrigin) (k : ℕ) (hk : k < s) :
    E.ordinaryCoefficient k 0 = 0 := by
  rcases hE with ⟨U, hU, ⟨O⟩⟩
  have h0 : 0 ∈ U := mem_of_mem_nhds hU
  rw [O.ordinaryCoefficient_eq ⟨k, hk⟩ 0 h0]
  rw [zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hk))]
  exact zero_mul _

/-- At an actual ordinary point, the indicial polynomial is the full falling
factorial, so all roots and their multiplicities are retained. -/
theorem indicial_eq_descPochhammer_of_isOrdinaryAtOrigin {s : ℕ}
    (E : Equation s) (hE : E.IsOrdinaryAtOrigin) :
    E.indicial = descPochhammer ℂ s := by
  rw [E.indicial_eq_sum_ordinaryCoefficient_descPochhammer]
  rw [Finset.sum_eq_single s]
  · simp
  · intro k hk hks
    rw [Finset.mem_range] at hk
    rw [E.ordinaryCoefficient_zero_of_isOrdinaryAtOrigin hE k
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hks),
      Polynomial.C_0, zero_mul]
  · simp

/-- Analytic Euler coefficients give analytic residual coefficients after
the exact powers of the ordinary coordinate have been extracted. -/
theorem ordinaryCoefficient_analyticOnNhd {s : ℕ} (E : Equation s)
    (U : Set ℂ) (hE : ∀ j, AnalyticOnNhd ℂ (E.coefficient j) U) (k : ℕ) :
    AnalyticOnNhd ℂ (E.ordinaryCoefficient k) U := by
  unfold ordinaryCoefficient
  apply analyticOnNhd_const.add
  apply Finset.analyticOnNhd_fun_sum
  intro j _
  exact (hE j).mul analyticOnNhd_const

/-- An ordinary differential equation is regular singular on `U` when its
`k`-th ordinary coefficient has an analytic residual after extracting
`z ^ k`, and the residual of the top derivative is one. -/
def IsRegularSingularOn {s : ℕ} (E : Equation s) (U : Set ℂ) : Prop :=
  ∃ b : ℕ → ℂ → ℂ,
    (∀ k, AnalyticOnNhd ℂ (b k) U) ∧
      (∀ y z, E.ordinaryApply y z =
        ∑ k ∈ Finset.range (s + 1),
          b k z * (z ^ k * iteratedDeriv k y z)) ∧
      ∀ z, b s z = 1

/-- Every Euler equation with analytic coefficients is regular singular after
the actual ordinary-derivative conversion. -/
theorem isRegularSingularOn {s : ℕ} (E : Equation s) (U : Set ℂ)
    (hE : ∀ j, AnalyticOnNhd ℂ (E.coefficient j) U) :
    E.IsRegularSingularOn U := by
  refine ⟨fun k ↦ E.ordinaryCoefficient k, ?_, ?_, ?_⟩
  · exact fun k ↦ E.ordinaryCoefficient_analyticOnNhd U hE k
  · exact E.ordinaryApply_eq_sum_ordinaryCoefficient
  · exact E.ordinaryCoefficient_top

/-- For a genuinely `s`-times differentiable function, evaluation of the
Euler equation agrees with its ordinary-derivative Stirling conversion. -/
theorem apply_thetaIterate_eq_ordinaryApply {s : ℕ} (E : Equation s)
    (y : ℂ → ℂ) (z : ℂ) (hy : ContDiff ℂ s y) :
    E.apply (fun n ↦ (theta^[n]) y) z = E.ordinaryApply y z := by
  unfold apply ordinaryApply
  change (theta^[s]) y z +
      ∑ j : Fin s, E.coefficient j z * (theta^[(j : ℕ)]) y z = _
  rw [theta_iterate_eq_ordinaryExpansion s y z hy]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [theta_iterate_eq_ordinaryExpansion]
  exact hy.of_le (by exact_mod_cast Nat.le_of_lt j.isLt)

/-- The normalized equation obtained from `q = z ^ e`.

The coefficient of the `j`-th Euler derivative is multiplied by `e ^ (s-j)`.
-/
def pullback {s : ℕ} (e : ℕ) (E : Equation s) : Equation s where
  coefficient j z :=
    (e : ℂ) ^ (s - j) * E.coefficient j (powerMap e z)

@[simp]
theorem pullback_coefficient {s : ℕ} (e : ℕ) (E : Equation s) (j : Fin s)
    (z : ℂ) :
    (E.pullback e).coefficient j z =
      (e : ℂ) ^ (s - j) * E.coefficient j (powerMap e z) :=
  rfl

/-- Analyticity of the actual coefficients is preserved on every ramified
domain mapped into the original analytic domain. -/
theorem pullback_coefficient_analyticOnNhd {s : ℕ} (e : ℕ) (E : Equation s)
    (U V : Set ℂ) (hE : ∀ j, AnalyticOnNhd ℂ (E.coefficient j) U)
    (hmap : Set.MapsTo (powerMap e) V U) (j : Fin s) :
    AnalyticOnNhd ℂ ((E.pullback e).coefficient j) V := by
  have hp : AnalyticOnNhd ℂ (powerMap e) V := by
    unfold powerMap
    fun_prop
  change AnalyticOnNhd ℂ
    (fun z ↦ (e : ℂ) ^ (s - j) * E.coefficient j (powerMap e z)) V
  exact analyticOnNhd_const.mul ((hE j).comp hp hmap)

/-- The normalized ramified equation is regular singular on its actual
pullback domain. -/
theorem pullback_isRegularSingularOn {s : ℕ} (e : ℕ) (E : Equation s)
    (U V : Set ℂ) (hE : ∀ j, AnalyticOnNhd ℂ (E.coefficient j) U)
    (hmap : Set.MapsTo (powerMap e) V U) :
    (E.pullback e).IsRegularSingularOn V := by
  apply isRegularSingularOn
  exact fun j ↦ pullback_coefficient_analyticOnNhd e E U V hE hmap j

@[simp]
theorem pullback_one {s : ℕ} (E : Equation s) : E.pullback 1 = E := by
  ext j z
  simp [pullback]

/-- Repeated ramified pullbacks compose by multiplying their ramification
indices, with no loss of coefficient exponents. -/
theorem pullback_comp {s : ℕ} (d e : ℕ) (E : Equation s) :
    (E.pullback e).pullback d = E.pullback (d * e) := by
  ext j z
  simp only [pullback_coefficient, powerMap_comp]
  rw [Nat.cast_mul, mul_pow]
  ring_nf

private theorem scale_term {s e : ℕ} (j : Fin s) (u a : ℂ) :
    (e : ℂ) ^ (s - j) * u * ((e : ℂ) ^ (j : ℕ) * a) =
      (e : ℂ) ^ s * (u * a) := by
  calc
    (e : ℂ) ^ (s - j) * u * ((e : ℂ) ^ (j : ℕ) * a) =
        ((e : ℂ) ^ (s - j) * (e : ℂ) ^ (j : ℕ)) * (u * a) := by ring
    _ = (e : ℂ) ^ ((s - j) + (j : ℕ)) * (u * a) := by rw [pow_add]
    _ = (e : ℂ) ^ s * (u * a) := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt j.isLt)]

/-- Exact operator transport under `q = z ^ e`.

Every lower coefficient and every Euler derivative is retained.  This is the
coefficient-level identity behind `L_e(y ∘ power_e) = e^s (L y) ∘ power_e`.
-/
theorem apply_pullback {s : ℕ} (e : ℕ) (E : Equation s) (J : ℕ → ℂ → ℂ)
    (z : ℂ) :
    (E.pullback e).apply (fun n w ↦ (e : ℂ) ^ n * J n (powerMap e w)) z =
      (e : ℂ) ^ s * E.apply J (powerMap e z) := by
  simp only [apply, pullback_coefficient]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact scale_term j _ _

/-- The indicial polynomial is scaled by the same ramified substitution as
the actual Euler equation: `Iₑ(X) = e^s I(X / e)`. -/
theorem indicial_pullback {s : ℕ} (e : ℕ) (E : Equation s) (he : e ≠ 0) :
    (E.pullback e).indicial =
      Polynomial.C ((e : ℂ) ^ s) *
        E.indicial.comp (Polynomial.C (e : ℂ)⁻¹ * Polynomial.X) := by
  have hec : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he
  apply Polynomial.funext
  intro x
  have hpow (n : ℕ) :
      (e : ℂ) ^ n * ((e : ℂ)⁻¹ * x) ^ n = x ^ n := by
    rw [← mul_pow]
    simp [hec]
  rw [eval_indicial]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  rw [eval_indicial]
  simp only [Polynomial.eval_X, pullback_coefficient, powerMap, zero_pow he]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact (hpow s).symm
  · apply Finset.sum_congr rfl
    intro j _
    rw [← hpow (j : ℕ)]
    exact scale_term j _ _

/-- When the ordinary-point conversion identifies the original indicial
polynomial with the falling-factorial product, ramification gives the exact
apparent roots `0, e, ..., (s - 1)e`, with multiplicity retained. -/
theorem indicial_pullback_eq_prod_apparent {s : ℕ} (e : ℕ) (E : Equation s)
    (he : e ≠ 0)
    (hordinary : E.indicial =
      ∏ j : Fin s, (Polynomial.X - Polynomial.C (j : ℂ))) :
    (E.pullback e).indicial =
      ∏ j : Fin s,
        (Polynomial.X - Polynomial.C ((e : ℂ) * (j : ℂ))) := by
  rw [indicial_pullback e E he, hordinary]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub]
  have hec : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he
  calc
    (e : ℂ) ^ s * ∏ j : Fin s, ((e : ℂ)⁻¹ * x - (j : ℂ)) =
        (∏ _j : Fin s, (e : ℂ)) *
          ∏ j : Fin s, ((e : ℂ)⁻¹ * x - (j : ℂ)) := by simp
    _ = ∏ j : Fin s, (e : ℂ) * ((e : ℂ)⁻¹ * x - (j : ℂ)) := by
      rw [Finset.prod_mul_distrib]
    _ = ∏ j : Fin s, (x - (e : ℂ) * (j : ℂ)) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hec, one_mul]

private theorem descPochhammer_eq_prod_fin (s : ℕ) :
    descPochhammer ℂ s =
      ∏ j : Fin s, (Polynomial.X - Polynomial.C (j : ℂ)) := by
  apply Polynomial.funext
  intro x
  rw [descPochhammer_eval_eq_prod_range]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  simpa using
    (Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ x - (j : ℂ)) s).symm

/-- An actual ordinary-coordinate equation acquires exactly the apparent
roots `0, e, ..., (s - 1)e` after ramification; no root distinctness or
squarefreeness assumption discards multiplicities. -/
theorem indicial_pullback_eq_prod_apparent_of_isOrdinaryAtOrigin {s : ℕ}
    (e : ℕ) (E : Equation s) (he : e ≠ 0) (hE : E.IsOrdinaryAtOrigin) :
    (E.pullback e).indicial =
      ∏ j : Fin s,
        (Polynomial.X - Polynomial.C ((e : ℂ) * (j : ℂ))) := by
  apply E.indicial_pullback_eq_prod_apparent e he
  rw [E.indicial_eq_descPochhammer_of_isOrdinaryAtOrigin hE,
    descPochhammer_eq_prod_fin]

/-- A function satisfying an Euler equation through an actual Euler jet. -/
def IsSolution {s : ℕ} (E : Equation s) (U : Set ℂ) (y : ℂ → ℂ) : Prop :=
  ∃ J : EulerJet U y,
    (∀ n z, z ∈ U → DifferentiableAt ℂ (J.value n) z) ∧
      ∀ z ∈ U, E.apply J.value z = 0

/-- An actual Euler solution on an open domain is holomorphic there; this is
derived from its zeroth genuine Euler jet, not imposed as extra solution data. -/
theorem IsSolution.analyticOnNhd {s : ℕ} {E : Equation s} {U : Set ℂ}
    {y : ℂ → ℂ} (hy : E.IsSolution U y) (hU : IsOpen U) :
    AnalyticOnNhd ℂ y U := by
  rcases hy with ⟨J, hdiff, -⟩
  apply (show DifferentiableOn ℂ y U from ?_).analyticOnNhd hU
  intro z hz
  have heq : J.value 0 =ᶠ[nhds z] y := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact J.value_zero w hw
  exact ((hdiff 0 z hz).congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- The equation carried by an actual Euler jet is the equation evaluated on
the genuine iterates of `θ`. -/
theorem IsSolution.apply_thetaIterate_eq_zero {s : ℕ} {E : Equation s}
    {U : Set ℂ} {y : ℂ → ℂ} (hy : E.IsSolution U y) (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) : E.apply (fun n ↦ (theta^[n]) y) z = 0 := by
  rcases hy with ⟨J, _hdiff, hsol⟩
  have hjet := J.value_eq_iterate hU
  unfold apply
  change (theta^[s]) y z +
    ∑ j : Fin s, E.coefficient j z * (theta^[(j : ℕ)]) y z = 0
  rw [← hjet s hz]
  have hsum : (∑ j : Fin s, E.coefficient j z * (theta^[(j : ℕ)]) y z) =
      ∑ j : Fin s, E.coefficient j z * J.value (j : ℕ) z := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hjet (j : ℕ) hz]
  rw [hsum]
  exact hsol z hz

/-- On an open domain, every actual Euler solution satisfies the genuine
ordinary-derivative equation obtained from its Euler jet.  The required
smoothness is derived from the zeroth jet rather than added as a hypothesis. -/
theorem IsSolution.ordinaryApply_eq_zero {s : ℕ} {E : Equation s}
    {U : Set ℂ} {y : ℂ → ℂ} (hy : E.IsSolution U y) (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) : E.ordinaryApply y z = 0 := by
  have hcont : ContDiffOn ℂ s y U :=
    (hy.analyticOnNhd hU).contDiffOn_of_completeSpace
  have htheta (n : ℕ) (hn : n ≤ s) :
      (theta^[n]) y z = ordinaryExpansion n y z :=
    theta_iterate_eq_ordinaryExpansion_on n y hU
      (hcont.of_le (by exact_mod_cast hn)) hz
  have hzero := hy.apply_thetaIterate_eq_zero hU hz
  unfold ordinaryApply
  unfold apply at hzero
  rw [← htheta s le_rfl]
  have hsum :
      (∑ j : Fin s, E.coefficient j z * ordinaryExpansion (j : ℕ) y z) =
        ∑ j : Fin s, E.coefficient j z * (theta^[(j : ℕ)]) y z := by
    apply Finset.sum_congr rfl
    intro j _
    rw [htheta (j : ℕ) (Nat.le_of_lt j.isLt)]
  rw [hsum]
  exact hzero

namespace OrdinaryBall

/-- Every native analytic solution of the divided monic equation is an
actual solution of the original Euler equation on the whole ordinary disc. -/
theorem nativeIsSolution_eulerIsSolution {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {y : ℂ → ℂ}
    (hy : (B.linearEquation hs).IsSolution y) :
    E.IsSolution (Metric.ball (0 : ℂ) B.radius) y := by
  refine ⟨_root_.TauCeti.RamifiedEulerPullback.Equation.OrdinaryBall.IsSolution.eulerJet
    B hs hy, ?_, ?_⟩
  · intro n z hz
    exact differentiableAt_ordinaryExpansion n y z
      ((hy.analyticOnNhd z hz).contDiffAt)
  · intro z hz
    change E.ordinaryApply y z = 0
    exact euler_ordinaryApply_eq_zero B hs hy hz

/-- Away from the puncture, an actual Euler solution is a solution of the
restricted native monic ordinary equation. -/
theorem eulerIsSolution_restrict_linearEquation {s : ℕ} {E : Equation s}
    (B : E.OrdinaryBall) (hs : 0 < s) {V : TopologicalSpace.Opens ℂ}
    (hVB : V ≤ ⟨Metric.ball (0 : ℂ) B.radius, Metric.isOpen_ball⟩)
    {y : ℂ → ℂ} (hy : E.IsSolution V y)
    (hzero : ∀ z ∈ V, z ≠ 0) :
    ((B.linearEquation hs).restrict hVB).IsSolution y := by
  rw [TauCeti.LinearEquation.isSolution_iff]
  refine ⟨hy.analyticOnNhd V.isOpen, ?_⟩
  intro z hz
  have hord := hy.ordinaryApply_eq_zero V.isOpen hz
  rw [B.model.ordinaryApply_eq y (hVB hz)] at hord
  have hmonic :
      iteratedDeriv s y z +
          ∑ k : Fin s, B.model.coefficient k z * iteratedDeriv (k : ℕ) y z = 0 :=
    (mul_eq_zero.mp hord).resolve_left (pow_ne_zero s (hzero z hz))
  convert hmonic using 1
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [(B.linearEquation hs).extend_restrict_coeff_of_mem hVB hz,
    B.extend_linearEquation_coeff hs k (hVB hz)]

/-- Every actual Euler solution on a connected punctured subdomain of an
ordinary disc is the restriction of a unique native analytic disc solution
with the same jet at a chosen point.  This is the full-space comparison that
rules out additional logarithmic modes on the punctured/slit domain. -/
theorem exists_nativeSolution_eqOn_of_isPreconnected {s : ℕ}
    {E : Equation s} (B : E.OrdinaryBall) (hs : 0 < s)
    {V : TopologicalSpace.Opens ℂ}
    (hVB : V ≤ ⟨Metric.ball (0 : ℂ) B.radius, Metric.isOpen_ball⟩)
    (hV : IsPreconnected (V : Set ℂ)) {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    {y : ℂ → ℂ} (hy : E.IsSolution V y)
    (hzero : ∀ z ∈ V, z ≠ 0) :
    ∃ f : (B.linearEquation hs).solutionSpace,
      Set.EqOn y (HolomorphicFunctions.extend f.val) V := by
  let c : Fin s → ℂ := fun j ↦ iteratedDeriv (j : ℕ) y z₀
  let f : (B.linearEquation hs).solutionSpace :=
    (B.initialJetEquivAt hs (hVB hz₀)).symm c
  have hfjet : (B.linearEquation hs).initialJet (hVB hz₀) f = c := by
    rw [← B.initialJetEquivAt_apply hs (hVB hz₀)]
    exact (B.initialJetEquivAt hs (hVB hz₀)).apply_symm_apply c
  have hyNative := B.eulerIsSolution_restrict_linearEquation hs hVB hy hzero
  have hfFull : (B.linearEquation hs).IsSolution
      (HolomorphicFunctions.extend f.val) :=
    ((B.linearEquation hs).mem_solutionSpace f.val).mp f.property
  have hfNative := hfFull.restrict hVB
  refine ⟨f, hyNative.eqOn_of_isPreconnected_of_iteratedDeriv_eq hV hfNative hz₀ ?_⟩
  intro j
  simpa [c, TauCeti.LinearEquation.initialJet_apply] using (congrFun hfjet j).symm

end OrdinaryBall

/-- Pullback sends an actual differentiable solution of `E` to an actual
solution of the normalized ramified equation. -/
theorem IsSolution.pullback {s : ℕ} (e : ℕ) (E : Equation s) {U V : Set ℂ}
    {y : ℂ → ℂ} (hy : E.IsSolution U y)
    (hmap : ∀ z ∈ V, powerMap e z ∈ U) :
    (E.pullback e).IsSolution V (y ∘ powerMap e) := by
  rcases hy with ⟨J, hdiff, hsol⟩
  let K := J.pullbackJet e hmap hdiff
  refine ⟨K, ?_, ?_⟩
  · intro n z hz
    change DifferentiableAt ℂ (fun w ↦ (e : ℂ) ^ n * J.value n (powerMap e w)) z
    exact ((hdiff n (powerMap e z) (hmap z hz)).comp z
      (differentiableAt_powerMap e z)).const_mul ((e : ℂ) ^ n)
  · intro z hz
    change (E.pullback e).apply
      (fun n w ↦ (e : ℂ) ^ n * J.value n (powerMap e w)) z = 0
    rw [apply_pullback, hsol (powerMap e z) (hmap z hz), mul_zero]

end Equation

end RamifiedEulerPullback
end TauCeti
