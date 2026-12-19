/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.Analysis.Meromorphic.LaurentSeries.Germ

/-!
# Diagonal cusp transport

This file proves the local transport identities for diagonal cusp monodromy.  It allows a
rectangular constant intertwiner and arbitrary complex exponent lifts.  No invertibility,
reality, finite-order, or distinct-eigenvalue hypothesis is imposed.
-/

noncomputable section

public section

open scoped BigOperators
open scoped UpperHalfPlane
open scoped Topology

namespace TauCeti.CuspDiagonalTransport

/-- The diagonal monodromy eigenvalue associated to a complex cusp exponent. -/
def monodromy (r : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * r)

/-- A rectangular matrix intertwines two diagonal monodromies entrywise. -/
def Intertwines {J L : Type*} (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) : Prop :=
  ∀ l j, P l j * monodromy (r j) = monodromy (s l) * P l j

/-- The diagonal monodromy matrix attached to a vector of exponents. -/
def diagonalMonodromy {J : Type*} [DecidableEq J] (r : J → ℂ) : Matrix J J ℂ :=
  Matrix.diagonal fun j => monodromy (r j)

/-- The matrix equation expressing a rectangular diagonal intertwiner. -/
def MatrixIntertwines {J L : Type*} [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) : Prop :=
  P * diagonalMonodromy r = diagonalMonodromy s * P

/-- The rectangular matrix equation is exactly its entrywise form. -/
theorem matrixIntertwines_iff {J L : Type*} [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) :
    MatrixIntertwines P r s ↔ Intertwines P r s := by
  constructor
  · intro h l j
    have hij := congrArg (fun M : Matrix L J ℂ => M l j) h
    simpa [MatrixIntertwines, diagonalMonodromy, Matrix.mul_diagonal,
      Matrix.diagonal_mul] using hij
  · intro h
    ext l j
    simpa [diagonalMonodromy, Matrix.mul_diagonal, Matrix.diagonal_mul] using h l j

/-- An intertwiner entry between unequal diagonal eigenvalues vanishes. -/
theorem entry_eq_zero_of_monodromy_ne {J L : Type*} {P : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} (hP : Intertwines P r s) {l : L} {j : J}
    (hne : monodromy (r j) ≠ monodromy (s l)) : P l j = 0 := by
  by_contra h
  apply hne
  apply mul_left_cancel₀ h
  simpa [mul_comm] using hP l j

/-- A nonzero intertwiner entry forces the two complex exponents to differ by an integer. -/
theorem exists_integer_shift_of_entry_ne_zero {J L : Type*} {P : Matrix L J ℂ}
    {r : J → ℂ} {s : L → ℂ} (hP : Intertwines P r s) {l : L} {j : J}
    (h : P l j ≠ 0) : ∃ d : ℤ, r j = s l + d := by
  have hexp : monodromy (r j) = monodromy (s l) := by
    apply mul_left_cancel₀ h
    simpa [mul_comm] using hP l j
  obtain ⟨d, hd⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨d, ?_⟩
  apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
  calc
    (2 * Real.pi * Complex.I) * r j =
        (2 * Real.pi * Complex.I) * s l + d * (2 * Real.pi * Complex.I) := by
          simpa [monodromy, mul_assoc] using hd
    _ = (2 * Real.pi * Complex.I) * (s l + d) := by ring

/-- The canonical integer shift at an entry; it is zero at a zero entry. -/
def integerShift {J L : Type*} (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ)
    (hP : Intertwines P r s) (l : L) (j : J) : ℤ :=
  if h : P l j = 0 then 0 else Classical.choose (exists_integer_shift_of_entry_ne_zero hP h)

/-- The canonical shift witnesses exponent equality at every nonzero entry. -/
theorem integerShift_spec {J L : Type*} {P : Matrix L J ℂ} {r : J → ℂ} {s : L → ℂ}
    (hP : Intertwines P r s) {l : L} {j : J} (h : P l j ≠ 0) :
    r j = s l + integerShift P r s hP l j := by
  simp only [integerShift, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_integer_shift_of_entry_ne_zero hP h)

end TauCeti.CuspDiagonalTransport

namespace TauCeti.LaurentGerm

/-- Evaluate a Laurent germ in the actual width-`w` cusp coordinate. -/
def value (w : ℝ) (h : LaurentGerm) (τ : ℍ) : ℂ :=
  h.toFun (Function.Periodic.qParam w τ)

end TauCeti.LaurentGerm

namespace TauCeti.CuspDiagonalTransport

/-- A component with exponent `r` and gauged holomorphic/Laurent factor `h`. -/
def component {J : Type*} (w : ℝ) (r : J → ℂ) (h : J → LaurentGerm)
    (j : J) (τ : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * r j * (τ : ℂ) / w) * (h j).value w τ

/-- Apply a rectangular constant matrix to a finite family of functions. -/
def mapComponents {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (F : J → ℍ → ℂ) (l : L) (τ : ℍ) : ℂ :=
  ∑ j, P l j * F j τ

/-- Remove the target diagonal exponential from a component. -/
def gauge {L : Type*} (w : ℝ) (s : L → ℂ) (G : L → ℍ → ℂ)
    (l : L) (τ : ℍ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) * G l τ

/-- For every `τ`, gauging the component image gives the finite sum with terms
`P l j * Function.Periodic.qParam w τ ^ integerShift P r s hP l j *`
`(h j).value w τ`. -/
theorem gauge_mapComponents {J L : Type*} [Fintype J] (w : ℝ)
    (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) (h : J → LaurentGerm)
    (hP : Intertwines P r s) (l : L) (τ : ℍ) :
    gauge w s (mapComponents P (component w r h)) l τ =
      ∑ j, P l j * Function.Periodic.qParam w τ ^ integerShift P r s hP l j *
        (h j).value w τ := by
  simp only [gauge, mapComponents, component, Finset.mul_sum]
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
    simp only [Function.Periodic.qParam, ← Complex.exp_intCast_mul,
      ← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) *
        (P l j * (Complex.exp (2 * Real.pi * Complex.I *
          (s l + integerShift P r s hP l j) * (τ : ℂ) / w) * (h j).value w τ)) =
        P l j * (Complex.exp (-2 * Real.pi * Complex.I * s l * (τ : ℂ) / w) *
          Complex.exp (2 * Real.pi * Complex.I *
            (s l + integerShift P r s hP l j) * (τ : ℂ) / w)) * (h j).value w τ := by ring
    _ = P l j * Function.Periodic.qParam w τ ^ integerShift P r s hP l j *
        (h j).value w τ := by
      rw [hexp]

/-- The transported Laurent series of a target component. -/
def transportSeries {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) : LaurentSeries ℂ :=
  ∑ j, P l j • (HahnSeries.single (integerShift P r s hP l j) 1 * (h j).series)

/-- The transported Laurent germ whose series is `transportSeries`, carrying convergence on a
punctured disc and meromorphicity at zero. -/
def transportGerm {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) : LaurentGerm :=
  ∑ j, P l j • LaurentGerm.shift (integerShift P r s hP l j) (h j)

/-- The transported germ is represented by the expected finite sum on a punctured neighbourhood. -/
theorem eventuallyEq_transportGerm_toFun {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) :
    (transportGerm P r s hP h l).toFun =ᶠ[𝓝[≠] 0]
      fun q => ∑ j, P l j * q ^ integerShift P r s hP l j * (h j).toFun q := by
  classical
  have hsum := LaurentGerm.eventuallyEq_sum_toFun Finset.univ
    (fun j => P l j • LaurentGerm.shift (integerShift P r s hP l j) (h j))
  have hterms : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ j : J,
      (P l j • LaurentGerm.shift (integerShift P r s hP l j) (h j)).toFun q =
        P l j * q ^ integerShift P r s hP l j * (h j).toFun q :=
    Filter.eventually_all.mpr fun j =>
      (LaurentGerm.eventuallyEq_smul_toFun (P l j)
        (LaurentGerm.shift (integerShift P r s hP l j) (h j))).and
          (LaurentGerm.eventuallyEq_shift_toFun
            (integerShift P r s hP l j) (h j)) |>.mono fun q hq => by
              calc
                _ = P l j * (LaurentGerm.shift
                    (integerShift P r s hP l j) (h j)).toFun q := hq.1
                _ = P l j * (q ^ integerShift P r s hP l j * (h j).toFun q) :=
                  congrArg (fun z => P l j * z) hq.2
                _ = _ := by ring
  filter_upwards [hsum, hterms] with q hsumq htermq
  rw [show (transportGerm P r s hP h l).toFun q =
      ∑ j, (P l j • LaurentGerm.shift (integerShift P r s hP l j) (h j)).toFun q by
    simpa [transportGerm] using hsumq]
  apply Finset.sum_congr rfl
  intro j _
  exact htermq j

/-- The local transported-germ identity holds high enough in the upper half-plane. -/
theorem eventuallyEq_transportGerm_toFun_atImInfty {J L : Type*} [Fintype J]
    (w : ℝ) (hw : 0 < w) (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ)
    (hP : Intertwines P r s) (h : J → LaurentGerm) (l : L) :
    (fun τ : ℍ => (transportGerm P r s hP h l).toFun
      (Function.Periodic.qParam w τ)) =ᶠ[UpperHalfPlane.atImInfty]
        fun τ => ∑ j, P l j * Function.Periodic.qParam w τ ^
          integerShift P r s hP l j * (h j).toFun (Function.Periodic.qParam w τ) :=
  (eventuallyEq_transportGerm_toFun P r s hP h l).comp_tendsto
    ((Function.Periodic.qParam_tendsto hw).comp UpperHalfPlane.tendsto_coe_atImInfty)

/-- High enough in the upper half-plane, the analytic gauge is the canonical transported germ. -/
theorem gauge_mapComponents_eventuallyEq_transportGerm_value
    {J L : Type*} [Fintype J] (w : ℝ) (hw : 0 < w) (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (h : J → LaurentGerm) (hP : Intertwines P r s)
    (l : L) :
    (fun τ : ℍ => gauge w s (mapComponents P (component w r h)) l τ) =ᶠ[
      UpperHalfPlane.atImInfty] fun τ =>
        (transportGerm P r s hP h l).value w τ := by
  filter_upwards [eventuallyEq_transportGerm_toFun_atImInfty w hw P r s hP h l] with τ hτ
  simpa [LaurentGerm.value] using (gauge_mapComponents w P r s h hP l τ).trans hτ.symm

/-- The Laurent series of the transported germ is the formal transported series. -/
@[simp] theorem transportGerm_series {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) :
    (transportGerm P r s hP h l).series = transportSeries P r s hP h l := by
  classical
  unfold transportGerm transportSeries
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, LaurentGerm.add_series,
        LaurentGerm.smul_series, LaurentGerm.shift_series, ih]

/-- Laurent coefficients transform by the entrywise integer shifts. -/
theorem transportSeries_coeff {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) (n : ℤ) :
    (transportSeries P r s hP h l).coeff n =
      ∑ j, P l j * (h j).series.coeff (n - integerShift P r s hP l j) := by
  simp [transportSeries, HahnSeries.coeff_single_mul]

/-- The coefficient formula may be summed only over nonzero intertwiner entries. -/
theorem transportSeries_coeff_eq_sum_filter {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) (n : ℤ) :
    (transportSeries P r s hP h l).coeff n =
      ∑ j with P l j ≠ 0,
        P l j * (h j).series.coeff (n - integerShift P r s hP l j) := by
  rw [transportSeries_coeff]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j _ hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
  simp [hj]

/-- The Laurent series multiplied by `q⁻ᵐ`, namely the series of the gauge after lifting the
exponent by `m`. -/
@[expose] def liftSeries (m : ℤ) (h : LaurentSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.single (-m) 1 * h

/-- The Laurent germ obtained by changing an exponent lift by the integer `m`. -/
@[expose] def liftGerm (m : ℤ) (h : LaurentGerm) : LaurentGerm := LaurentGerm.shift (-m) h

/-- An integer lift multiplies the canonical germ by `q⁻ᵐ` near the puncture. -/
theorem eventuallyEq_liftGerm_toFun (m : ℤ) (h : LaurentGerm) :
    (liftGerm m h).toFun =ᶠ[𝓝[≠] 0] fun q => q ^ (-m) * h.toFun q :=
  LaurentGerm.eventuallyEq_shift_toFun (-m) h

@[simp] theorem liftGerm_series (m : ℤ) (h : LaurentGerm) :
    (liftGerm m h).series = liftSeries m h.series := rfl

/-- Coefficients under an arbitrary integer exponent lift. -/
theorem liftSeries_coeff (m n : ℤ) (h : LaurentSeries ℂ) :
    (liftSeries m h).coeff n = h.coeff (n + m) := by
  simp [liftSeries, HahnSeries.coeff_single_mul]

/-- The actual complex exponent attached to Laurent degree `n`. -/
def actualExponent (r : ℂ) (n : ℤ) : ℂ := n + r

/-- Integer lifts preserve the actual exponent after reindexing coefficients. -/
theorem actualExponent_lift (r : ℂ) (m n : ℤ) :
    actualExponent (r + m) n = actualExponent r (n + m) := by
  simp [actualExponent]
  ring

/-- Every predicate on actual exponents, hence every exact cutoff predicate, is preserved. -/
theorem actualExponent_lift_iff (r : ℂ) (m n : ℤ) (C : ℂ → Prop) :
    C (actualExponent (r + m) n) ↔ C (actualExponent r (n + m)) := by
  rw [actualExponent_lift]

/-- Reindexing by an integer lift preserves the condition that the actual exponent is zero. -/
theorem actualExponent_lift_eq_zero_iff (r : ℂ) (m n : ℤ) :
    actualExponent (r + m) n = 0 ↔ actualExponent r (n + m) = 0 :=
  actualExponent_lift_iff r m n (· = 0)

/-- The analytic gauge changes by `q_w⁻ᵐ` under an integer exponent lift. -/
theorem exp_neg_mul_add_intCast_eq_qParam_zpow_mul (w : ℝ) (r : ℂ) (m : ℤ)
    (F : ℍ → ℂ) (τ : ℍ) :
    Complex.exp (-2 * Real.pi * Complex.I * (r + m) * (τ : ℂ) / w) * F τ =
      Function.Periodic.qParam w τ ^ (-m) *
        (Complex.exp (-2 * Real.pi * Complex.I * r * (τ : ℂ) / w) * F τ) := by
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (r + m) * (τ : ℂ) / w) =
        Function.Periodic.qParam w τ ^ (-m) *
          Complex.exp (-2 * Real.pi * Complex.I * r * (τ : ℂ) / w) := by
    simp only [Function.Periodic.qParam, ← Complex.exp_intCast_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

end TauCeti.CuspDiagonalTransport
