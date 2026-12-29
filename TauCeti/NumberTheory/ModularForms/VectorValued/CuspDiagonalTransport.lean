/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import TauCeti.Analysis.Meromorphic.LaurentSeries.Germ
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.LinearAlgebra.Matrix.Intertwining
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Diagonal cusp transport

Write a component as `F_j(τ) = exp(2πi r_j τ/w) h_j(q_w(τ))`, where `h_j` is a meromorphic
germ at zero and `q_w(τ) = exp(2πi τ/w)`. A rectangular matrix `P` intertwines the diagonal
monodromies with exponents `r_j` and `s_l`; at each nonzero entry, `r_j = s_l + d_lj` for the
integer shift `d_lj`. Removing the target exponential from `P F` multiplies each Laurent
factor by `P l j * q_w ^ d_lj` before summing over `j`.

This computes how cusp expansions of vector-valued modular forms change under intertwiners
and integer exponent lifts. The Laurent factors below are represented by their `tsum`;
their agreement with the germs is local near the puncture.

## Main definitions

* `component` and `gauge`: the component and removal of its target diagonal exponential.
* `transportGerm`: the finite sum of meromorphic germs multiplied by integer coordinate powers.

## Main results

* `monodromy_eq_monodromy_iff` and `integerShift_eq_iff`: the characteristic integer-shift
  descriptions of equal monodromies and the canonical shift at a nonzero matrix entry.
* `intertwines_iff_mul_eq`: the direct bridge from entrywise rectangular intertwiners to the
  corresponding diagonal matrix equation.
* `coeff_transportSeries`: the Laurent coefficients of the transported germ's formal series.
* `transportGerm_one_add_intCast`, `coeff_transportSeries_one_add_intCast` and `gauge_add_intCast`:
  the germ, Laurent coefficient and analytic gauge laws for an integer exponent lift.
* `actualExponent_sub_integerShift`: each shifted coefficient preserves its actual exponent.
* `gauge_mulVec`: the pointwise formula for the gauged matrix image of the Laurent sums.
* `gauge_mulVec_eventuallyEq_transportGerm_tsum`: for `0 < w`, the gauged matrix image agrees
  with the transported Laurent sum sufficiently high in the upper half-plane.
-/

noncomputable section

public section

open scoped BigOperators
open scoped UpperHalfPlane
open scoped Topology

namespace TauCeti.CuspDiagonalTransport

/-- The diagonal monodromy eigenvalue associated to a complex cusp exponent. -/
def monodromy (r : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * r)

theorem monodromy_def (r : ℂ) :
    monodromy r = Complex.exp (2 * Real.pi * Complex.I * r) := (rfl)

/-- Two exponents have the same monodromy exactly when they differ by an integer. -/
theorem monodromy_eq_monodromy_iff {r s : ℂ} :
    monodromy r = monodromy s ↔ ∃ d : ℤ, r = s + d := by
  simpa only [monodromy_def] using
    Complex.exp_two_pi_mul_I_mul_eq_exp_two_pi_mul_I_mul_iff

/-- Adding an integer to an exponent does not change its monodromy. -/
@[simp] theorem monodromy_add_intCast (r : ℂ) (d : ℤ) : monodromy (r + d) = monodromy r :=
  monodromy_eq_monodromy_iff.mpr ⟨d, rfl⟩

/-- A rectangular matrix intertwines two diagonal monodromies entrywise. -/
def Intertwines {J L : Type*} (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) : Prop :=
  ∀ l j, P l j * monodromy (r j) = monodromy (s l) * P l j

theorem intertwines_iff {J L : Type*} (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) :
    Intertwines P r s ↔ ∀ l j, P l j * monodromy (r j) = monodromy (s l) * P l j :=
  Iff.rfl

/-- The diagonal monodromy matrix attached to a vector of exponents. -/
def diagonalMonodromy {J : Type*} [DecidableEq J] (r : J → ℂ) : Matrix J J ℂ :=
  Matrix.diagonal fun j => monodromy (r j)

@[simp] theorem diagonalMonodromy_apply {J : Type*} [DecidableEq J] (r : J → ℂ)
    (i j : J) : diagonalMonodromy r i j = if i = j then monodromy (r i) else 0 := by
  simp [diagonalMonodromy, Matrix.diagonal_apply]

/-- The rectangular matrix equation is exactly its entrywise form. -/
theorem intertwines_iff_mul_eq {J L : Type*} [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) :
    Intertwines P r s ↔ P * diagonalMonodromy r = diagonalMonodromy s * P := by
  constructor
  · intro h
    ext l j
    simpa [diagonalMonodromy, Matrix.mul_diagonal, Matrix.diagonal_mul] using h l j
  · intro h l j
    have hij := congrArg (fun M : Matrix L J ℂ => M l j) h
    simpa [diagonalMonodromy, Matrix.mul_diagonal, Matrix.diagonal_mul] using hij

/-- The two-sided inverse of a diagonal monodromy intertwiner intertwines in the reverse
direction. -/
theorem Intertwines.of_inverse {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L]
    [DecidableEq L] {P : Matrix L J ℂ} {Q : Matrix J L ℂ} {r : J → ℂ} {s : L → ℂ}
    (hP : Intertwines P r s) (hQP : Q * P = 1) (hPQ : P * Q = 1) : Intertwines Q s r := by
  apply (intertwines_iff_mul_eq Q s r).2
  simpa using Matrix.map_mul_eq_mul_of_mul_eq_one (RingHom.id ℂ) hQP hPQ
    (by simpa using (intertwines_iff_mul_eq P r s).1 hP)

/-- The identity matrix intertwines an exponent vector with any of its integer lifts. -/
theorem intertwines_one_add_intCast {J : Type*} [DecidableEq J]
    (r : J → ℂ) (m : J → ℤ) :
    Intertwines (1 : Matrix J J ℂ) r (fun j ↦ r j + m j) := by
  rw [intertwines_iff]
  intro l j
  by_cases h : l = j
  · subst j
    simp
  · rw [Matrix.one_apply_ne h, zero_mul, mul_zero]

/-- An intertwiner entry between unequal diagonal eigenvalues vanishes. -/
theorem entry_eq_zero_of_monodromy_ne {J L : Type*} {P : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} (hP : Intertwines P r s) {l : L} {j : J}
    (hne : monodromy (r j) ≠ monodromy (s l)) : P l j = 0 := by
  by_contra h
  apply hne
  apply mul_left_cancel₀ h
  simpa [mul_comm] using hP l j

/-- A nonzero intertwiner entry forces the two complex exponents to differ by an integer. -/
theorem exists_eq_add_intCast_of_entry_ne_zero {J L : Type*} {P : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} (hP : Intertwines P r s) {l : L} {j : J}
    (h : P l j ≠ 0) : ∃ d : ℤ, r j = s l + d := by
  have hexp : monodromy (r j) = monodromy (s l) := by
    by_contra hne
    exact h (entry_eq_zero_of_monodromy_ne hP hne)
  exact monodromy_eq_monodromy_iff.mp hexp

/-- The canonical integer shift at an entry; it is zero at a zero entry. -/
def integerShift {J L : Type*} (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ)
    (hP : Intertwines P r s) (l : L) (j : J) : ℤ :=
  if h : P l j = 0 then 0 else Classical.choose (exists_eq_add_intCast_of_entry_ne_zero hP h)

/-- The canonical shift witnesses exponent equality at every nonzero entry. -/
theorem integerShift_spec {J L : Type*} {P : Matrix L J ℂ} {r : J → ℂ} {s : L → ℂ}
    (hP : Intertwines P r s) {l : L} {j : J} (h : P l j ≠ 0) :
    r j = s l + integerShift P r s hP l j := by
  simp only [integerShift, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_eq_add_intCast_of_entry_ne_zero hP h)

/-- At a nonzero entry, the canonical shift is the unique integer witnessing exponent equality. -/
theorem integerShift_eq_iff {J L : Type*} {P : Matrix L J ℂ} {r : J → ℂ} {s : L → ℂ}
    (hP : Intertwines P r s) {l : L} {j : J} (h : P l j ≠ 0) (d : ℤ) :
    integerShift P r s hP l j = d ↔ r j = s l + d := by
  constructor
  · intro hd
    simpa [hd] using integerShift_spec hP h
  · intro hd
    have hcast : (integerShift P r s hP l j : ℂ) = d := by
      apply add_left_cancel (a := s l)
      exact (integerShift_spec hP h).symm.trans hd
    exact_mod_cast hcast

@[simp] theorem integerShift_of_eq_zero {J L : Type*} {P : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} (hP : Intertwines P r s) {l : L} {j : J}
    (h : P l j = 0) : integerShift P r s hP l j = 0 := by
  simp [integerShift, h]

/-- The function `τ ↦ exp(2πi r_j τ/w) * ∑' n, a_n * q_w(τ)^n`, where `a_n` are the
Laurent coefficients at zero of the meromorphic germ `h j` and `q_w(τ) = exp(2πi τ/w)`.
The `tsum` represents the germ where the series converges, in particular sufficiently high
in the upper half-plane when `0 < w`. -/
def component {J : Type*} (w : ℝ) (r : J → ℂ) (h : J → meromorphicGerms ℂ 0)
    (j : J) (τ : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r j * (τ : ℂ) / w) *
    ∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n *
      Function.Periodic.qParam w τ ^ n

@[simp] theorem component_apply {J : Type*} (w : ℝ) (r : J → ℂ)
    (h : J → meromorphicGerms ℂ 0) (j : J) (τ : ℍ) :
    component w r h j τ = Complex.exp (2 * Real.pi * Complex.I * r j * (τ : ℂ) / w) *
      ∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n *
        Function.Periodic.qParam w τ ^ n := (rfl)

/-- Remove the target diagonal exponential from a component. -/
def gauge {L : Type*} (w : ℝ) (s : L → ℂ) (G : L → ℍ → ℂ)
    (l : L) (τ : ℍ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) * G l τ

@[simp] theorem gauge_apply {L : Type*} (w : ℝ) (s : L → ℂ) (G : L → ℍ → ℂ)
    (l : L) (τ : ℍ) : gauge w s G l τ =
      Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) * G l τ := (rfl)

/-- The `l`-th gauged component of the matrix image is the finite sum
`∑ j, P l j * q_w ^ d_lj * (Laurent sum of h j at q_w)`, where `d_lj` is `integerShift`
and `q_w(τ) = exp(2πi τ/w)`. The identity holds at every upper-half-plane point and every width. -/
theorem gauge_mulVec {J L : Type*} [Fintype J] (w : ℝ)
    (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) (h : J → meromorphicGerms ℂ 0)
    (hP : Intertwines P r s) (l : L) (τ : ℍ) :
    gauge w s (fun l τ => Matrix.mulVec P (fun j => component w r h j τ) l) l τ =
      ∑ j, P l j * Function.Periodic.qParam w τ ^ integerShift P r s hP l j *
        (∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n *
            Function.Periodic.qParam w τ ^ n) := by
  simp only [gauge, Matrix.mulVec, dotProduct, component, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hPj : P l j = 0
  · simp [hPj]
  have hshift := integerShift_spec hP hPj
  rw [hshift]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) *
          Complex.exp (2 * Real.pi * Complex.I *
            (s l + integerShift P r s hP l j) * (τ : ℂ) / w) =
        Function.Periodic.qParam w τ ^ integerShift P r s hP l j := by
    rw [TauCeti.Periodic.qParam_zpow, ← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) *
        (P l j * (Complex.exp (2 * Real.pi * Complex.I *
          (s l + integerShift P r s hP l j) * (τ : ℂ) / w) *
          (∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n *
            Function.Periodic.qParam w τ ^ n))) =
        P l j * (Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) *
          Complex.exp (2 * Real.pi * Complex.I *
            (s l + integerShift P r s hP l j) * (τ : ℂ) / w)) *
          (∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n *
            Function.Periodic.qParam w τ ^ n) := by ring
    _ = P l j * Function.Periodic.qParam w τ ^ integerShift P r s hP l j *
        (∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n *
            Function.Periodic.qParam w τ ^ n) := by
      rw [hexp]

/-- The transported Laurent series of a target component. -/
def transportSeries {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → meromorphicGerms ℂ 0) (l : L) : LaurentSeries ℂ :=
  ∑ j, P l j • (HahnSeries.single (integerShift P r s hP l j) 1 *
    meromorphicGerms.laurentSeries 0 (h j))

theorem transportSeries_def {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → meromorphicGerms ℂ 0) (l : L) :
    transportSeries P r s hP h l = ∑ j, P l j •
      (HahnSeries.single (integerShift P r s hP l j) 1 *
        meromorphicGerms.laurentSeries 0 (h j)) := (rfl)

/-- The transported meromorphic germ obtained by the finite coordinate-power transport. -/
def transportGerm {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → meromorphicGerms ℂ 0) (l : L) : meromorphicGerms ℂ 0 :=
  ∑ j, P l j • (meromorphicGerms.coordinate (0 : ℂ) ^ integerShift P r s hP l j * h j)

theorem transportGerm_def {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → meromorphicGerms ℂ 0) (l : L) :
    transportGerm P r s hP h l = ∑ j, P l j •
      (meromorphicGerms.coordinate (0 : ℂ) ^ integerShift P r s hP l j * h j) := (rfl)

/-- The transported Laurent sum agrees with the finite shifted sum near the puncture. -/
theorem eventuallyEq_transportGerm_tsum {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → meromorphicGerms ℂ 0) (l : L) :
    (fun q => ∑' n : ℤ,
      (meromorphicGerms.laurentSeries 0 (transportGerm P r s hP h l)).coeff n * q ^ n)
      =ᶠ[𝓝[≠] 0] fun q => ∑ j, P l j * q ^ integerShift P r s hP l j *
        ∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n * q ^ n := by
  classical
  have htransport :=
    meromorphicGerms.coe_eq_laurentSeries_tsum (transportGerm P r s hP h l)
  simp only [sub_zero] at htransport
  rw [← Filter.Germ.coe_eq, ← htransport]
  -- Unfold the finite sum in the germ ring before choosing Laurent-sum representatives.
  rw [transportGerm_def]
  simp only [AddSubmonoidClass.coe_finsetSum, meromorphicGerms.coe_smul,
    Subring.coe_mul, meromorphicGerms.coe_zpow, meromorphicGerms.coe_coordinate, sub_zero]
  simp only [meromorphicGerms.coe_eq_laurentSeries_tsum, sub_zero, ← Filter.Germ.coe_pow,
    ← Filter.Germ.coe_mul, ← Filter.Germ.coe_smul]
  have hsum := map_sum (Filter.Germ.coeRingHom (R := ℂ) (𝓝[≠] (0 : ℂ)))
    (fun j => P l j • ((fun z : ℂ => z) ^ integerShift P r s hP l j *
      fun q => ∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n * q ^ n))
    Finset.univ
  have hfun : (∑ j, P l j • ((fun z : ℂ => z) ^ integerShift P r s hP l j *
      fun q => ∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n * q ^ n)) =
      (fun q => ∑ j, P l j * q ^ integerShift P r s hP l j *
        ∑' n : ℤ, (meromorphicGerms.laurentSeries 0 (h j)).coeff n * q ^ n) := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul,
      mul_assoc]
  rw [Filter.Germ.coe_coeRingHom, hfun] at hsum
  exact hsum.symm

/-- High enough in the upper half-plane, the analytic gauge is the transported Laurent sum.
Positive width is required only to approach the puncture in this statement. -/
theorem gauge_mulVec_eventuallyEq_transportGerm_tsum
    {J L : Type*} [Fintype J] (w : ℝ) (hw : 0 < w) (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (h : J → meromorphicGerms ℂ 0)
    (hP : Intertwines P r s) (l : L) :
    (fun τ : ℍ => gauge w s
      (fun l τ => Matrix.mulVec P (fun j => component w r h j τ) l) l τ) =ᶠ[
        UpperHalfPlane.atImInfty] fun τ => ∑' n : ℤ,
          (meromorphicGerms.laurentSeries 0 (transportGerm P r s hP h l)).coeff n *
            Function.Periodic.qParam w τ ^ n := by
  have heq := (eventuallyEq_transportGerm_tsum P r s hP h l).comp_tendsto
    ((Function.Periodic.qParam_tendsto hw).comp UpperHalfPlane.tendsto_coe_atImInfty)
  filter_upwards [heq] with τ hτ
  exact (gauge_mulVec w P r s h hP l τ).trans hτ.symm

/-- The Laurent series of the transported germ is the formal transported series. -/
@[simp] theorem laurentSeries_transportGerm {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → meromorphicGerms ℂ 0) (l : L) :
    meromorphicGerms.laurentSeries 0 (transportGerm P r s hP h l) =
      transportSeries P r s hP h l := by
  classical
  simp only [transportGerm, transportSeries, map_sum, Algebra.smul_def, map_mul,
    AlgHom.commutes, TauCeti.laurentSeries_algebraMap_mul_eq_smul,
    meromorphicGerms.laurentSeries_coordinate_zpow]

/-- Laurent coefficients transform by the entrywise integer shifts. -/
@[simp] theorem coeff_transportSeries {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → meromorphicGerms ℂ 0) (l : L) (n : ℤ) :
    (transportSeries P r s hP h l).coeff n =
      ∑ j, P l j *
        (meromorphicGerms.laurentSeries 0 (h j)).coeff (n - integerShift P r s hP l j) := by
  simp [transportSeries, HahnSeries.coeff_single_mul]

/-- The coefficient formula may be summed only over nonzero intertwiner entries. -/
theorem coeff_transportSeries_eq_sum_filter {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → meromorphicGerms ℂ 0) (l : L) (n : ℤ) :
    (transportSeries P r s hP h l).coeff n =
      ∑ j with P l j ≠ 0,
        P l j *
        (meromorphicGerms.laurentSeries 0 (h j)).coeff (n - integerShift P r s hP l j) := by
  rw [coeff_transportSeries]
  exact (Finset.sum_filter_of_ne fun j _ hj => left_ne_zero_of_mul hj).symm

/-- The diagonal entry of the identity transport cancels the chosen integer lift. -/
private theorem integerShift_one_add_intCast {J : Type*} [DecidableEq J]
    (r : J → ℂ) (m : J → ℤ) (l : J) :
    integerShift 1 r (fun j ↦ r j + m j) (intertwines_one_add_intCast r m) l l = -m l := by
  apply (integerShift_eq_iff (intertwines_one_add_intCast r m)
    (l := l) (j := l) (by simp) (-m l)).2
  simp

/-- Raising the chosen exponent by an integer multiplies its Laurent germ by the inverse
coordinate power. -/
theorem transportGerm_one_add_intCast {J : Type*} [Fintype J] [DecidableEq J]
    (r : J → ℂ) (m : J → ℤ) (h : J → meromorphicGerms ℂ 0) (l : J) :
    transportGerm 1 r (fun j ↦ r j + m j) (intertwines_one_add_intCast r m) h l =
      meromorphicGerms.coordinate (0 : ℂ) ^ (-m l) * h l := by
  rw [transportGerm_def, Finset.sum_eq_single l]
  · simp [integerShift_one_add_intCast]
  · intro j _ hj
    rw [Matrix.one_apply_ne' hj, zero_smul]
  · simp

/-- Under an integer exponent lift, the target coefficient at degree `n` is the source
coefficient at degree `n + m l`. -/
theorem coeff_transportSeries_one_add_intCast {J : Type*} [Fintype J] [DecidableEq J]
    (r : J → ℂ) (m : J → ℤ) (h : J → meromorphicGerms ℂ 0) (l : J) (n : ℤ) :
    (transportSeries 1 r (fun j ↦ r j + m j) (intertwines_one_add_intCast r m) h l).coeff n =
      (meromorphicGerms.laurentSeries 0 (h l)).coeff (n + m l) := by
  rw [coeff_transportSeries, Finset.sum_eq_single l]
  · simp [integerShift_one_add_intCast]
  · intro j _ hj
    rw [Matrix.one_apply_ne' hj, zero_mul]
  · simp

/-- The actual complex exponent attached to Laurent degree `n`. -/
def actualExponent (r : ℂ) (n : ℤ) : ℂ := n + r

theorem actualExponent_def (r : ℂ) (n : ℤ) : actualExponent r n = n + r := (rfl)

/-- Integer lifts preserve the actual exponent after reindexing coefficients. -/
theorem actualExponent_add_intCast (r : ℂ) (m n : ℤ) :
    actualExponent (r + m) n = actualExponent r (n + m) := by
  simp [actualExponent]
  ring

/-- At a nonzero intertwiner entry, the source degree selected by transport has the same actual
exponent as the target degree. -/
theorem actualExponent_sub_integerShift {J L : Type*} {P : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} (hP : Intertwines P r s) {l : L} {j : J}
    (h : P l j ≠ 0) (n : ℤ) :
    actualExponent (r j) (n - integerShift P r s hP l j) = actualExponent (s l) n := by
  rw [integerShift_spec hP h, actualExponent_add_intCast, sub_add_cancel]

/-- The analytic gauge changes by `q_w⁻ᵐ` under an integer exponent lift. -/
theorem gauge_add_intCast {L : Type*} (w : ℝ) (s : L → ℂ) (m : L → ℤ)
    (G : L → ℍ → ℂ) (l : L) (τ : ℍ) :
    gauge w (fun i => s i + m i) G l τ =
      Function.Periodic.qParam w τ ^ (-m l) * gauge w s G l τ := by
  simp only [gauge]
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (s l + m l) * (τ : ℂ) / w) =
        Function.Periodic.qParam w τ ^ (-m l) *
          Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) := by
    rw [TauCeti.Periodic.qParam_zpow, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

end TauCeti.CuspDiagonalTransport
