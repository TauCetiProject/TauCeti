/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.RingTheory.LaurentSeries

/-!
# Diagonal cusp transport

This file proves the local transport identities for diagonal cusp monodromy.  It allows a
rectangular constant intertwiner and arbitrary complex exponent lifts.  No invertibility,
reality, finite-order, or distinct-eigenvalue hypothesis is imposed.
-/

noncomputable section

@[expose] public section

open scoped BigOperators
open scoped UpperHalfPlane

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

/-- The width-`w` parameter on the upper half-plane. -/
def qParam (w : ℝ) (τ : ℍ) : ℂ := Function.Periodic.qParam w τ

/-- A meromorphic Laurent germ together with the convergent series that represents it near zero. -/
structure LaurentGerm where
  /-- The meromorphic function of the local cusp coordinate. -/
  toFun : ℂ → ℂ
  /-- Its formal Laurent expansion. -/
  series : LaurentSeries ℂ
  /-- Meromorphicity at the puncture. -/
  meromorphicAt_zero : MeromorphicAt toFun 0
  /-- Convergence to the function on a punctured disc. -/
  expansion : ∃ R : ℝ, 0 < R ∧ ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R →
    Summable (fun n : ℤ => series.coeff n * q ^ n) ∧
      toFun q = ∑' n : ℤ, series.coeff n * q ^ n

namespace LaurentGerm

/-- The zero Laurent germ. -/
protected def zero : LaurentGerm where
  toFun := 0
  series := 0
  meromorphicAt_zero := MeromorphicAt.const 0 0
  expansion := by
    refine ⟨1, zero_lt_one, fun q _ _ => ?_⟩
    simp

instance : Zero LaurentGerm := ⟨LaurentGerm.zero⟩

/-- The sum of two Laurent germs, represented on their common punctured disc. -/
protected def add (f g : LaurentGerm) : LaurentGerm where
  toFun q := f.toFun q + g.toFun q
  series := f.series + g.series
  meromorphicAt_zero := f.meromorphicAt_zero.add g.meromorphicAt_zero
  expansion := by
    obtain ⟨Rf, hRf, hf⟩ := f.expansion
    obtain ⟨Rg, hRg, hg⟩ := g.expansion
    refine ⟨min Rf Rg, lt_min hRf hRg, fun q hq hqR => ?_⟩
    obtain ⟨hsf, hfq⟩ := hf q hq (hqR.trans_le (min_le_left _ _))
    obtain ⟨hsg, hgq⟩ := hg q hq (hqR.trans_le (min_le_right _ _))
    constructor
    · simpa only [HahnSeries.coeff_add, add_mul] using hsf.add hsg
    · rw [hfq, hgq]
      simpa only [HahnSeries.coeff_add, add_mul] using (hsf.tsum_add hsg).symm

instance : Add LaurentGerm := ⟨LaurentGerm.add⟩

/-- Laurent germs are determined by their actual functions and formal Laurent series. -/
@[ext] theorem ext {f g : LaurentGerm} (hfun : f.toFun = g.toFun)
    (hseries : f.series = g.series) : f = g := by
  cases f with
  | mk ffun fseries fmer fexp =>
    cases g with
    | mk gfun gseries gmer gexp =>
      dsimp at hfun hseries
      cases hfun
      cases hseries
      rfl

/-- Pointwise addition makes Laurent germs an additive commutative monoid. -/
instance : AddCommMonoid LaurentGerm where
  add_assoc f g h := by
    apply ext
    · funext q
      exact add_assoc _ _ _
    · exact add_assoc _ _ _
  zero_add f := by
    apply ext
    · funext q
      exact zero_add _
    · exact zero_add _
  add_zero f := by
    apply ext
    · funext q
      exact add_zero _
    · exact add_zero _
  add_comm f g := by
    apply ext
    · funext q
      exact add_comm _ _
    · exact add_comm _ _
  nsmul := nsmulRec

/-- Constant scalar multiplication of a Laurent germ. -/
protected def smul (c : ℂ) (f : LaurentGerm) : LaurentGerm where
  toFun q := c * f.toFun q
  series := c • f.series
  meromorphicAt_zero := (MeromorphicAt.const c 0).mul f.meromorphicAt_zero
  expansion := by
    obtain ⟨R, hR, hf⟩ := f.expansion
    refine ⟨R, hR, fun q hq hqR => ?_⟩
    obtain ⟨hs, hfq⟩ := hf q hq hqR
    constructor
    · simpa [smul_eq_mul, mul_assoc] using hs.mul_left c
    · rw [hfq]
      simpa [smul_eq_mul, mul_assoc] using (hs.tsum_mul_left c).symm

instance : SMul ℂ LaurentGerm := ⟨LaurentGerm.smul⟩

/-- Multiply a Laurent germ by the integer power `qᵈ`, shifting every Laurent degree. -/
def shift (d : ℤ) (f : LaurentGerm) : LaurentGerm where
  toFun q := q ^ d * f.toFun q
  series := HahnSeries.single d 1 * f.series
  meromorphicAt_zero := (MeromorphicAt.id (0 : ℂ)).zpow d |>.mul f.meromorphicAt_zero
  expansion := by
    obtain ⟨R, hR, hf⟩ := f.expansion
    refine ⟨R, hR, fun q hq hqR => ?_⟩
    obtain ⟨hs, hfq⟩ := hf q hq hqR
    have hq0 : q ≠ 0 := norm_pos_iff.mp hq
    let e : ℤ ≃ ℤ := Equiv.addRight d
    let a : ℤ → ℂ := fun n => f.series.coeff n * q ^ n
    let b : ℤ → ℂ := fun n => f.series.coeff (n - d) * q ^ n
    have hsa : Summable a := by simpa [a] using hs
    have heb (n : ℤ) : b (e n) = q ^ d * a n := by
      simp [a, b, e, zpow_add₀ hq0]
      ring
    have hcomp : Summable (b ∘ e) := by
      rw [show b ∘ e = fun n => q ^ d * a n by
        funext n
        exact heb n]
      exact hsa.mul_left (q ^ d)
    have hsb : Summable b := e.summable_iff.mp hcomp
    constructor
    · simpa only [b, HahnSeries.coeff_single_mul, one_mul] using hsb
    · rw [hfq]
      change q ^ d * (∑' n : ℤ, a n) =
        ∑' n : ℤ, (HahnSeries.single d 1 * f.series).coeff n * q ^ n
      exact calc
        q ^ d * (∑' n : ℤ, a n) = ∑' n : ℤ, q ^ d * a n :=
          (hsa.tsum_mul_left (q ^ d)).symm
        _ = ∑' n : ℤ, b (e n) := tsum_congr fun n => (heb n).symm
        _ = ∑' n : ℤ, b n := e.tsum_eq b
        _ = ∑' n : ℤ, (HahnSeries.single d 1 * f.series).coeff n * q ^ n := by
          apply tsum_congr
          intro n
          simp [b, HahnSeries.coeff_single_mul]

@[simp] theorem zero_toFun (q : ℂ) : (0 : LaurentGerm).toFun q = 0 := rfl

@[simp] theorem zero_series : (0 : LaurentGerm).series = 0 := rfl

@[simp] theorem add_toFun (f g : LaurentGerm) (q : ℂ) :
    (f + g).toFun q = f.toFun q + g.toFun q := rfl

@[simp] theorem add_series (f g : LaurentGerm) : (f + g).series = f.series + g.series := rfl

@[simp] theorem smul_toFun (c : ℂ) (f : LaurentGerm) (q : ℂ) :
    (c • f).toFun q = c * f.toFun q := rfl

@[simp] theorem smul_series (c : ℂ) (f : LaurentGerm) :
    (c • f).series = c • f.series := rfl

@[simp] theorem shift_toFun (d : ℤ) (f : LaurentGerm) (q : ℂ) :
    (shift d f).toFun q = q ^ d * f.toFun q := rfl

@[simp] theorem shift_series (d : ℤ) (f : LaurentGerm) :
    (shift d f).series = HahnSeries.single d 1 * f.series := rfl

/-- Evaluation of a finite sum of Laurent germs is the corresponding finite sum. -/
@[simp] theorem sum_toFun {ι : Type*} (s : Finset ι) (f : ι → LaurentGerm) (q : ℂ) :
    (∑ i ∈ s, f i).toFun q = ∑ i ∈ s, (f i).toFun q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- The formal series of a finite sum of Laurent germs is the corresponding finite sum. -/
@[simp] theorem sum_series {ι : Type*} (s : Finset ι) (f : ι → LaurentGerm) :
    (∑ i ∈ s, f i).series = ∑ i ∈ s, (f i).series := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

end LaurentGerm

/-- Evaluate a Laurent germ in the actual width-`w` cusp coordinate. -/
def LaurentGerm.value (w : ℝ) (h : LaurentGerm) (τ : ℍ) : ℂ := h.toFun (qParam w τ)

/-- A Laurent germ's coefficients vanish below its intrinsic Laurent-series order. -/
theorem LaurentGerm.coeff_eq_zero_of_lt_order (h : LaurentGerm) {n : ℤ}
    (hn : n < h.series.order) : h.series.coeff n = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order hn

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

/-- The actual high-half-plane gauge identity for a rectangular diagonal intertwiner. -/
theorem gauge_mapComponents {J L : Type*} [Fintype J] (w : ℝ)
    (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) (h : J → LaurentGerm)
    (hP : Intertwines P r s) (l : L) (τ : ℍ) :
    gauge w s (mapComponents P (component w r h)) l τ =
      ∑ j, P l j * qParam w τ ^ integerShift P r s hP l j * (h j).value w τ := by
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
        qParam w τ ^ integerShift P r s hP l j := by
    simp only [qParam, Function.Periodic.qParam, ← Complex.exp_intCast_mul,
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
    _ = P l j * qParam w τ ^ integerShift P r s hP l j * (h j).value w τ := by
      rw [hexp]

/-- The transported Laurent series of a target component. -/
def transportSeries {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) : LaurentSeries ℂ :=
  ∑ j, P l j • (HahnSeries.single (integerShift P r s hP l j) 1 * (h j).series)

/-- The transported Laurent germ, including the analytic function represented by the formal
coefficient transport. -/
def transportGerm {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) : LaurentGerm :=
  ∑ j, P l j • LaurentGerm.shift (integerShift P r s hP l j) (h j)

@[simp] theorem transportGerm_toFun {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) (q : ℂ) :
    (transportGerm P r s hP h l).toFun q =
      ∑ j, P l j * q ^ integerShift P r s hP l j * (h j).toFun q := by
  simp [transportGerm, mul_assoc]

@[simp] theorem transportGerm_series {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) :
    (transportGerm P r s hP h l).series = transportSeries P r s hP h l := by
  simp [transportGerm, transportSeries]

/-- The actual high-half-plane gauge is the value of the transported Laurent germ. -/
theorem gauge_mapComponents_eq_transportGerm_value {J L : Type*} [Fintype J] (w : ℝ)
    (P : Matrix L J ℂ) (r : J → ℂ) (s : L → ℂ) (h : J → LaurentGerm)
    (hP : Intertwines P r s) (l : L) (tau : ℍ) :
    gauge w s (mapComponents P (component w r h)) l tau =
      (transportGerm P r s hP h l).value w tau := by
  simpa [LaurentGerm.value] using gauge_mapComponents w P r s h hP l tau

/-- Laurent coefficients transform by the entrywise integer shifts. -/
theorem transportSeries_coeff {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
    (r : J → ℂ) (s : L → ℂ) (hP : Intertwines P r s)
    (h : J → LaurentGerm) (l : L) (n : ℤ) :
    (transportSeries P r s hP h l).coeff n =
      ∑ j, P l j * (h j).series.coeff (n - integerShift P r s hP l j) := by
  simp [transportSeries, HahnSeries.coeff_single_mul]

/-- The coefficient formula may be summed only over nonzero intertwiner entries. -/
theorem transportSeries_coeff_ne_zero {J L : Type*} [Fintype J] (P : Matrix L J ℂ)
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

/-- Shift a Laurent germ after changing one exponent by an integer. -/
def liftSeries (m : ℤ) (h : LaurentSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.single (-m) 1 * h

/-- The Laurent germ obtained by changing an exponent lift by the integer `m`. -/
def liftGerm (m : ℤ) (h : LaurentGerm) : LaurentGerm := LaurentGerm.shift (-m) h

@[simp] theorem liftGerm_toFun (m : ℤ) (h : LaurentGerm) (q : ℂ) :
    (liftGerm m h).toFun q = q ^ (-m) * h.toFun q := rfl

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
theorem cutoff_lift_iff (r : ℂ) (m n : ℤ) (C : ℂ → Prop) :
    C (actualExponent (r + m) n) ↔ C (actualExponent r (n + m)) := by
  rw [actualExponent_lift]

/-- In particular, the actual exponent-zero coefficient is preserved exactly. -/
theorem exponent_zero_lift_iff (r : ℂ) (m n : ℤ) :
    actualExponent (r + m) n = 0 ↔ actualExponent r (n + m) = 0 :=
  cutoff_lift_iff r m n (· = 0)

/-- The analytic gauge changes by `q_w⁻ᵐ` under an integer exponent lift. -/
theorem gauge_integer_lift (w : ℝ) (r : ℂ) (m : ℤ)
    (F : ℍ → ℂ) (τ : ℍ) :
    Complex.exp (-2 * Real.pi * Complex.I * (r + m) * (τ : ℂ) / w) * F τ =
      qParam w τ ^ (-m) *
        (Complex.exp (-2 * Real.pi * Complex.I * r * (τ : ℂ) / w) * F τ) := by
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (r + m) * (τ : ℂ) / w) =
        qParam w τ ^ (-m) *
          Complex.exp (-2 * Real.pi * Complex.I * r * (τ : ℂ) / w) := by
    simp only [qParam, Function.Periodic.qParam, ← Complex.exp_intCast_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

end TauCeti.CuspDiagonalTransport
