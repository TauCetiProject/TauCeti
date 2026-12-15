/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite Schur obstructions for shifted principal parts

This file implements the finite linear-algebra obstruction that occurs when integer lifts of
chosen cusp exponents change which Fourier coefficients belong to a principal part.  The chosen
principal map is an input: no existence result for arbitrary representations is asserted here.

The source follows `TauCetiRoadmap/VectorValuedModularFunctions/README.md`, §2.2, as accepted in
TauCetiRoadmap PR #4974.  The frozen accepted-files packet has SHA-256
`74215b68e69d4dc5ccc2172c43e18b66d65cb5f6020813b88fc2dcd95ec048db`.
-/

public section

namespace TauCeti

open LinearMap

universe u v w x

namespace ExponentShift

/-! ### The four coefficient-index regions -/

/-- Native principal coordinates for a finite carrier. -/
@[expose] def PrincipalIndex (I : Type*) := {p : I × ℤ // p.2 ≤ 0}
/-- Old coordinates retained by the shifted principal cut. -/
@[expose] def CommonIndex {I : Type*} (m : I → ℤ) :=
  {p : I × ℤ // p.2 ≤ 0 ∧ p.2 ≤ m p.1}
/-- Old principal coordinates removed by a negative integer shift. -/
@[expose] def RemovedIndex {I : Type*} (m : I → ℤ) :=
  {p : I × ℤ // m p.1 < p.2 ∧ p.2 ≤ 0}
/-- Positive old coordinates added to the shifted principal part. -/
@[expose] def AddedIndex {I : Type*} (m : I → ℤ) :=
  {p : I × ℤ // 1 ≤ p.2 ∧ p.2 ≤ m p.1}
/-- Removed coordinates as a finite dependent union of integer intervals. -/
def removedIndexSigmaEquiv {I : Type*} (m : I → ℤ) :
    RemovedIndex m ≃ Σ i : I, Set.Ioc (m i) 0 where
  toFun p := ⟨p.val.fst, ⟨p.val.snd, p.property⟩⟩
  invFun p := ⟨(p.fst, p.snd.val), p.snd.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Added coordinates as a finite dependent union of integer intervals. -/
def addedIndexSigmaEquiv {I : Type*} (m : I → ℤ) :
    AddedIndex m ≃ Σ i : I, Set.Icc 1 (m i) where
  toFun p := ⟨p.val.fst, ⟨p.val.snd, p.property⟩⟩
  invFun p := ⟨(p.fst, p.snd.val), p.snd.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- The removed region is finite for a finite cusp carrier. -/
noncomputable instance removedIndexFintype {I : Type*} [Fintype I] (m : I → ℤ) :
    Fintype (RemovedIndex m) :=
  Fintype.ofEquiv (Σ i : I, Set.Ioc (m i) 0) (removedIndexSigmaEquiv m).symm
/-- The added region is finite for a finite cusp carrier. -/
noncomputable instance addedIndexFintype {I : Type*} [Fintype I] (m : I → ℤ) :
    Fintype (AddedIndex m) :=
  Fintype.ofEquiv (Σ i : I, Set.Icc 1 (m i)) (addedIndexSigmaEquiv m).symm
theorem card_removedIndex_eq_sum {I : Type*} [Fintype I] (m : I → ℤ) :
    (Fintype.card (RemovedIndex m) : ℤ) =
      ∑ i, ((-m i).toNat : ℤ) := by
  rw [Fintype.card_congr (removedIndexSigmaEquiv m), Fintype.card_sigma]
  simp
theorem card_addedIndex_eq_sum {I : Type*} [Fintype I] (m : I → ℤ) :
    (Fintype.card (AddedIndex m) : ℤ) =
      ∑ i, ((m i).toNat : ℤ) := by
  rw [Fintype.card_congr (addedIndexSigmaEquiv m), Fintype.card_sigma]
  simp
/-- The signed size of the removed/added coefficient windows is `-Σ mᵢ`. -/
theorem card_removed_sub_card_added {I : Type*} [Fintype I] (m : I → ℤ) :
    (Fintype.card (RemovedIndex m) : ℤ) - Fintype.card (AddedIndex m) =
      -∑ i, m i := by
  rw [card_removedIndex_eq_sum, card_addedIndex_eq_sum, ← Finset.sum_sub_distrib]
  calc
    ∑ i, (((-m i).toNat : ℤ) - (m i).toNat) = ∑ i, -m i := by
      apply Finset.sum_congr rfl
      intro i _
      omega
    _ = -∑ i, m i := by simp
private def commonSubtypeEquiv {I : Type*} (m : I → ℤ) :
    {p : PrincipalIndex I // p.val.snd ≤ m p.val.fst} ≃ CommonIndex m :=
  Equiv.subtypeSubtypeEquivSubtypeInter (fun p : I × ℤ => p.2 ≤ 0)
    (fun p => p.2 ≤ m p.1)
private def removedSubtypeEquiv {I : Type*} (m : I → ℤ) :
    {p : PrincipalIndex I // ¬p.val.snd ≤ m p.val.fst} ≃ RemovedIndex m :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : I × ℤ => p.2 ≤ 0)
      (fun p => ¬p.2 ≤ m p.1)).trans <|
    Equiv.subtypeEquivRight fun p => by omega
private theorem commonSubtypeEquiv_val {I : Type*} (m : I → ℤ)
    (p : {p : PrincipalIndex I // p.val.snd ≤ m p.val.fst}) :
    (commonSubtypeEquiv m p).val = p.val.val := rfl
private theorem removedSubtypeEquiv_val {I : Type*} (m : I → ℤ)
    (p : {p : PrincipalIndex I // ¬p.val.snd ≤ m p.val.fst}) :
    (removedSubtypeEquiv m p).val = p.val.val := rfl
/-- The old principal indices split exactly into common and removed coordinates. -/
noncomputable def oldIndexEquiv {I : Type*} (m : I → ℤ) :
    PrincipalIndex I ≃ CommonIndex m ⊕ RemovedIndex m :=
  (Equiv.sumCompl fun p : PrincipalIndex I => p.val.snd ≤ m p.val.fst).symm |>.trans
    (Equiv.sumCongr (commonSubtypeEquiv m) (removedSubtypeEquiv m))
/-- Recover the underlying component and exponent from either side of the old-index split. -/
def oldSplitIndexValue {I : Type*} {m : I → ℤ} :
    CommonIndex m ⊕ RemovedIndex m → I × ℤ
  | Sum.inl p => p.val
  | Sum.inr p => p.val

theorem oldIndexEquiv_value {I : Type*} (m : I → ℤ) (p : PrincipalIndex I) :
    oldSplitIndexValue (oldIndexEquiv m p) = p.val := by
  by_cases h : p.val.snd ≤ m p.val.fst
  · simp [oldIndexEquiv, h, oldSplitIndexValue, commonSubtypeEquiv_val]
  · simp [oldIndexEquiv, h, oldSplitIndexValue, removedSubtypeEquiv_val]

theorem oldIndexEquiv_symm_inl_value {I : Type*} (m : I → ℤ) (c : CommonIndex m) :
    ((oldIndexEquiv m).symm (Sum.inl c)).val = c.val := by
  have h := oldIndexEquiv_value m ((oldIndexEquiv m).symm (Sum.inl c))
  simpa [oldSplitIndexValue] using h.symm

private def ShiftBoundIndex {I : Type*} (m : I → ℤ) :=
  {p : I × ℤ // p.2 ≤ m p.1}

private def shiftBaseEquiv {I : Type*} (m : I → ℤ) : I × ℤ ≃ I × ℤ where
  toFun p := (p.1, p.2 + m p.1)
  invFun p := (p.1, p.2 - m p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def shiftPrincipalEquiv {I : Type*} (m : I → ℤ) :
    PrincipalIndex I ≃ ShiftBoundIndex m :=
  (shiftBaseEquiv m).subtypeEquiv fun p => by simp [shiftBaseEquiv]

private def shiftedCommonSubtypeEquiv {I : Type*} (m : I → ℤ) :
    {p : ShiftBoundIndex m // p.val.snd ≤ 0} ≃ CommonIndex m :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : I × ℤ => p.2 ≤ m p.1)
      (fun p => p.2 ≤ 0)).trans <|
    Equiv.subtypeEquivRight fun _ => and_comm

private def addedSubtypeEquiv {I : Type*} (m : I → ℤ) :
    {p : ShiftBoundIndex m // ¬p.val.snd ≤ 0} ≃ AddedIndex m :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : I × ℤ => p.2 ≤ m p.1)
      (fun p => ¬p.2 ≤ 0)).trans <|
    Equiv.subtypeEquivRight fun p => by omega

private theorem shiftPrincipalEquiv_val {I : Type*} (m : I → ℤ) (p : PrincipalIndex I) :
    (shiftPrincipalEquiv m p).val = (p.val.fst, p.val.snd + m p.val.fst) := rfl

private theorem shiftedCommonSubtypeEquiv_val {I : Type*} (m : I → ℤ)
    (p : {p : ShiftBoundIndex m // p.val.snd ≤ 0}) :
    (shiftedCommonSubtypeEquiv m p).val = p.val.val := rfl

private theorem addedSubtypeEquiv_val {I : Type*} (m : I → ℤ)
    (p : {p : ShiftBoundIndex m // ¬p.val.snd ≤ 0}) :
    (addedSubtypeEquiv m p).val = p.val.val := rfl

/-- Reindexing `n ↦ n + mᵢ` splits shifted principal coordinates into common and added old
coordinates.  This is the exact coefficient-index content of the integer gauge lift. -/
noncomputable def shiftedIndexEquiv {I : Type*} (m : I → ℤ) :
    PrincipalIndex I ≃ CommonIndex m ⊕ AddedIndex m :=
  (shiftPrincipalEquiv m).trans <|
    (Equiv.sumCompl fun p : ShiftBoundIndex m => p.val.snd ≤ 0).symm |>.trans
      (Equiv.sumCongr (shiftedCommonSubtypeEquiv m) (addedSubtypeEquiv m))

/-- Recover the underlying component and exponent from either side of the shifted-index split. -/
def shiftedSplitIndexValue {I : Type*} {m : I → ℤ} :
    CommonIndex m ⊕ AddedIndex m → I × ℤ
  | Sum.inl p => p.val
  | Sum.inr p => p.val

/-- Reindexing really sends the shifted label `(i,n)` to the old label `(i,n+mᵢ)`. -/
theorem shiftedIndexEquiv_value {I : Type*} (m : I → ℤ) (p : PrincipalIndex I) :
    shiftedSplitIndexValue (shiftedIndexEquiv m p) =
      (p.val.fst, p.val.snd + m p.val.fst) := by
  unfold shiftedIndexEquiv
  simp only [Equiv.trans_apply]
  by_cases h : (shiftPrincipalEquiv m p).val.snd ≤ 0
  · have hs :
        (Equiv.sumCompl (fun q : ShiftBoundIndex m => q.val.snd ≤ 0)).symm
            (shiftPrincipalEquiv m p) = Sum.inl ⟨shiftPrincipalEquiv m p, h⟩ :=
        Equiv.sumCompl_symm_apply_of_pos
          (p := fun q : ShiftBoundIndex m => q.val.snd ≤ 0)
          (a := shiftPrincipalEquiv m p) h
    rw [hs]
    change (shiftedCommonSubtypeEquiv m ⟨shiftPrincipalEquiv m p, h⟩).val = _
    rw [shiftedCommonSubtypeEquiv_val, shiftPrincipalEquiv_val]
  · have hs :
        (Equiv.sumCompl (fun q : ShiftBoundIndex m => q.val.snd ≤ 0)).symm
            (shiftPrincipalEquiv m p) = Sum.inr ⟨shiftPrincipalEquiv m p, h⟩ :=
        Equiv.sumCompl_symm_apply_of_neg
          (p := fun q : ShiftBoundIndex m => q.val.snd ≤ 0)
          (a := shiftPrincipalEquiv m p) h
    rw [hs]
    change (addedSubtypeEquiv m ⟨shiftPrincipalEquiv m p, h⟩).val = _
    rw [addedSubtypeEquiv_val, shiftPrincipalEquiv_val]

/-! ### Linear coefficient splittings -/

/-- The old principal-part dictionary, split into common and removed coefficients. -/
noncomputable def oldPrincipalSplit (K : Type*) [Semiring K] {I : Type*} (m : I → ℤ) :
    (PrincipalIndex I →₀ K) ≃ₗ[K]
      (CommonIndex m →₀ K) × (RemovedIndex m →₀ K) :=
  (Finsupp.domLCongr (oldIndexEquiv m)).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp K)

/-- The shifted principal-part dictionary, split into common and added coefficients. -/
noncomputable def shiftedPrincipalSplit (K : Type*) [Semiring K] {I : Type*} (m : I → ℤ) :
    (PrincipalIndex I →₀ K) ≃ₗ[K]
      (CommonIndex m →₀ K) × (AddedIndex m →₀ K) :=
  (Finsupp.domLCongr (shiftedIndexEquiv m)).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp K)

@[simp]
theorem oldPrincipalSplit_common_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (f : PrincipalIndex I →₀ K) (p : CommonIndex m) :
    (oldPrincipalSplit K m f).1 p = f ((oldIndexEquiv m).symm (Sum.inl p)) := by
  simp [oldPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

@[simp]
theorem oldPrincipalSplit_removed_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (f : PrincipalIndex I →₀ K) (p : RemovedIndex m) :
    (oldPrincipalSplit K m f).2 p = f ((oldIndexEquiv m).symm (Sum.inr p)) := by
  simp [oldPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

@[simp]
theorem shiftedPrincipalSplit_common_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (f : PrincipalIndex I →₀ K) (p : CommonIndex m) :
    (shiftedPrincipalSplit K m f).1 p =
      f ((shiftedIndexEquiv m).symm (Sum.inl p)) := by
  simp [shiftedPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

@[simp]
theorem shiftedPrincipalSplit_added_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (f : PrincipalIndex I →₀ K) (p : AddedIndex m) :
    (shiftedPrincipalSplit K m f).2 p =
      f ((shiftedIndexEquiv m).symm (Sum.inr p)) := by
  simp [shiftedPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-! ### A chosen native coefficient dictionary -/

/-- Data of the chosen principal-part theorem used by the exponent-shift construction.

The strong equivalence is deliberately a field: this file does not assert its existence for an
arbitrary representation.  The second field is the native convergent coefficient dictionary, and
`added` packages the proved finite support of each positive window. -/
structure CoefficientModel (K : Type u) [Field K] (I : Type v) (W : Type w)
    [AddCommGroup W] [Module K W] where
  /-- The chosen principal-part equivalence for the supplied function space. -/
  principal : W ≃ₗ[K] (PrincipalIndex I →₀ K)
  /-- The native coefficient functional at a component and integral exponent. -/
  coefficient : I → ℤ → W →ₗ[K] K
  principal_apply : ∀ (f : W) (p : PrincipalIndex I),
    principal f p = coefficient p.val.fst p.val.snd f
  /-- The finitely supported positive-window coefficients for an exponent shift. -/
  added : (m : I → ℤ) → W →ₗ[K] (AddedIndex m →₀ K)
  added_apply : ∀ (m : I → ℤ) (f : W) (p : AddedIndex m),
    added m f p = coefficient p.val.fst p.val.snd f

/-- Analytic data that attach the coefficient model to actual cusp functions.

The periodic meromorphic gauge and its Laurent coefficients are part of the supplied actual
function space.  In particular, this structure does not manufacture a principal equivalence
from analytic hypotheses. -/
structure AnalyticCoefficientModel (I : Type v) (W : Type w)
    [AddCommGroup W] [Module ℂ W] extends CoefficientModel ℂ I W where
  /-- The positive translation width at the cusp. -/
  width : ℝ
  width_pos : 0 < width
  /-- The possibly nonreal exponent of each component. -/
  exponent : I → ℂ
  /-- The actual component function before removing its exponential factor. -/
  actual : I → W →ₗ[ℂ] (ℂ → ℂ)
  /-- The periodic meromorphic gauge of each actual component. -/
  gauge : I → W →ₗ[ℂ] (ℂ → ℂ)
  actual_eq_exp_mul_gauge : ∀ (i : I) (f : W) (τ : ℂ),
    actual i f τ =
      Complex.exp (2 * Real.pi * Complex.I * exponent i * τ / width) * gauge i f τ
  actual_translation : ∀ (i : I) (f : W) (τ : ℂ),
    actual i f (τ + width) =
      Complex.exp (2 * Real.pi * Complex.I * exponent i) * actual i f τ
  periodic_gauge : ∀ (i : I) (f : W),
    Function.Periodic (gauge i f) width
  meromorphic_gauge : ∀ (i : I) (f : W),
    Meromorphic (gauge i f)
  /-- A height above which the supplied Laurent expansion converges to the gauge. -/
  cuspHeight : I → W → ℝ
  hasSum_gauge : ∀ (i : I) (f : W) (τ : ℂ), cuspHeight i f < τ.im →
    HasSum (fun n : ℤ ↦ coefficient i n f *
      Complex.exp (2 * Real.pi * Complex.I * n * τ / width)) (gauge i f τ)

/-- The supplied native coefficients genuinely give the convergent Laurent expansion
of every periodic meromorphic gauge sufficiently high in the cusp. -/
theorem AnalyticCoefficientModel.hasSum_gauge_of_high
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (i : I) (f : W) :
    ∀ τ : ℂ, D.cuspHeight i f < τ.im →
      HasSum (fun n : ℤ ↦ D.coefficient i n f *
        Complex.exp (2 * Real.pi * Complex.I * n * τ / D.width)) (D.gauge i f τ) :=
  D.hasSum_gauge i f

/-- Adding an integer to an arbitrary complex exponent preserves its monodromy. -/
theorem exp_two_pi_I_add_int (lambda : ℂ) (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (lambda + m)) =
      Complex.exp (2 * Real.pi * Complex.I * lambda) := by
  rw [show 2 * Real.pi * Complex.I * (lambda + m) =
    2 * Real.pi * Complex.I * lambda + m * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- The integer-lifted exponent vector; no reality condition on the original exponents is used. -/
def AnalyticCoefficientModel.shiftedExponent
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ) : I → ℂ :=
  fun i ↦ D.exponent i + m i

theorem AnalyticCoefficientModel.exp_shiftedExponent
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ) (i : I) :
    Complex.exp (2 * Real.pi * Complex.I * D.shiftedExponent m i) =
      Complex.exp (2 * Real.pi * Complex.I * D.exponent i) :=
  exp_two_pi_I_add_int _ _

/-- The periodic gauge after changing the chosen exponent lift by an integer vector. -/
noncomputable def AnalyticCoefficientModel.shiftedGauge
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ)
    (i : I) (f : W) (τ : ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width)) * D.gauge i f τ

/-- The integer gauge factor preserves periodicity and meromorphy. -/
theorem AnalyticCoefficientModel.shiftedGauge_periodic_meromorphic
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ) (i : I) (f : W) :
    Function.Periodic (D.shiftedGauge m i f) D.width ∧ Meromorphic (D.shiftedGauge m i f) := by
  constructor
  · intro τ
    rw [shiftedGauge, shiftedGauge, D.periodic_gauge i f τ, show
      -(2 * Real.pi * Complex.I * (m i : ℂ) * (τ + D.width) / D.width) =
        -(2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width) +
          (-m i : ℤ) * (2 * Real.pi * Complex.I) by
            field_simp [ne_of_gt D.width_pos]; push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I]
    simp
  · unfold shiftedGauge
    intro z
    exact (show AnalyticAt ℂ (fun τ ↦ Complex.exp
      (-(2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width))) z by fun_prop).meromorphicAt.mul
        (D.meromorphic_gauge i f z)

/-- The shifted gauge has the reindexed native coefficients used by `shiftedPrincipal_apply`. -/
theorem AnalyticCoefficientModel.hasSum_shiftedGauge_of_high
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ) (i : I) (f : W) (τ : ℂ)
    (hτ : D.cuspHeight i f < τ.im) :
    HasSum (fun n : ℤ ↦ D.coefficient i (n + m i) f *
      Complex.exp (2 * Real.pi * Complex.I * n * τ / D.width)) (D.shiftedGauge m i f τ) := by
  have h := (D.hasSum_gauge i f τ hτ).mul_left
    (Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width)))
  have h' := (Equiv.addRight (m i)).hasSum_iff.mpr h
  convert h' using 1 with n
  · funext n
    change _ = Complex.exp _ * (D.coefficient i ((Equiv.addRight (m i)) n) f *
      Complex.exp (2 * Real.pi * Complex.I * ((Equiv.addRight (m i)) n) * τ / D.width))
    rw [show (Equiv.addRight (m i)) n = n + m i by rfl]
    let A := 2 * Real.pi * Complex.I * (n : ℂ) * τ / D.width
    let B := 2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width
    rw [show 2 * Real.pi * Complex.I * ((n + m i : ℤ) : ℂ) * τ / D.width = A + B by
      dsimp [A, B]; push_cast; ring, Complex.exp_add]
    have hB : Complex.exp (-B) * Complex.exp B = 1 := by rw [← Complex.exp_add]; simp
    change D.coefficient i (n + m i) f * Complex.exp A =
      Complex.exp (-B) * (D.coefficient i (n + m i) f * (Complex.exp A * Complex.exp B))
    calc
      _ = (Complex.exp (-B) * Complex.exp B) *
          (D.coefficient i (n + m i) f * Complex.exp A) := by rw [hB, one_mul]
      _ = _ := by ring
  · rfl

/-- Integer gauge lifts change only the chosen coordinates: reconstruction gives the same actual
function pointwise. -/
theorem AnalyticCoefficientModel.exp_shifted_mul_shiftedGauge
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ)
    (i : I) (f : W) (τ : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * D.shiftedExponent m i * τ / D.width) *
        D.shiftedGauge m i f τ = D.actual i f τ := by
  rw [D.actual_eq_exp_mul_gauge]
  unfold shiftedExponent shiftedGauge
  let A := 2 * Real.pi * Complex.I * D.exponent i * τ / D.width
  let B := 2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width
  rw [show 2 * Real.pi * Complex.I * (D.exponent i + (m i : ℂ)) * τ / D.width =
    A + B by dsimp [A, B]; ring, Complex.exp_add]
  change Complex.exp A * Complex.exp B * (Complex.exp (-B) * D.gauge i f τ) =
    Complex.exp A * D.gauge i f τ
  calc
    _ = Complex.exp A * (Complex.exp B * Complex.exp (-B)) * D.gauge i f τ := by ring
    _ = Complex.exp A * D.gauge i f τ := by rw [← Complex.exp_add]; simp

variable {K : Type u} [Field K]
variable {I : Type v} {W : Type w}
variable [AddCommGroup W] [Module K W]

/-- Original principal coordinates, split into common and removed coordinates. -/
noncomputable def oldCoordinateEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    W ≃ₗ[K] (CommonIndex m →₀ K) × (RemovedIndex m →₀ K) :=
  D.principal.trans (oldPrincipalSplit K m)

/-- Reconstruct a global function from common data and no removed coefficients. -/
noncomputable def commonSection (D : CoefficientModel K I W) (m : I → ℤ) :
    (CommonIndex m →₀ K) →ₗ[K] W :=
  (oldCoordinateEquiv D m).symm.toLinearMap.comp
    (LinearMap.inl K (CommonIndex m →₀ K) (RemovedIndex m →₀ K))

/-- Reconstruct a global function from removed data and no common coefficients. -/
noncomputable def removedSection (D : CoefficientModel K I W) (m : I → ℤ) :
    (RemovedIndex m →₀ K) →ₗ[K] W :=
  (oldCoordinateEquiv D m).symm.toLinearMap.comp
    (LinearMap.inr K (CommonIndex m →₀ K) (RemovedIndex m →₀ K))

/-- The canonical global section attached to one removed coordinate. -/
noncomputable def canonicalRemovedSection (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m) : W :=
  removedSection D m (Finsupp.single e 1)

/-- Added coefficients created by reconstructing only the common old principal data. -/
noncomputable def commonToAdded (D : CoefficientModel K I W) (m : I → ℤ) :
    (CommonIndex m →₀ K) →ₗ[K] (AddedIndex m →₀ K) :=
  (D.added m).comp (commonSection D m)

/-- The finite Schur block from removed old coordinates to added shifted coordinates. -/
noncomputable def removedToAdded (D : CoefficientModel K I W) (m : I → ℤ) :
    (RemovedIndex m →₀ K) →ₗ[K] (AddedIndex m →₀ K) :=
  (D.added m).comp (removedSection D m)

/-- Entrywise form of the finite Schur matrix. -/
noncomputable def schurEntry (D : CoefficientModel K I W) (m : I → ℤ)
    (a : AddedIndex m) (e : RemovedIndex m) : K :=
  D.coefficient a.val.fst a.val.snd (canonicalRemovedSection D m e)

@[simp]
theorem commonToAdded_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (x : CommonIndex m →₀ K) (a : AddedIndex m) :
    commonToAdded D m x a = D.coefficient a.val.fst a.val.snd (commonSection D m x) := by
  simp [commonToAdded, D.added_apply]

@[simp]
theorem removedToAdded_single (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m) (a : AddedIndex m) :
    removedToAdded D m (Finsupp.single e 1) a = schurEntry D m a e := by
  simp [removedToAdded, canonicalRemovedSection, schurEntry, D.added_apply]

/-- The common contribution is the finite sum of the reconstructed coordinate sections. -/
theorem commonToAdded_apply_eq_sum_support (D : CoefficientModel K I W) (m : I → ℤ)
    (x : CommonIndex m →₀ K) (a : AddedIndex m) :
    commonToAdded D m x a = ∑ c ∈ x.support, x c *
      D.coefficient a.val.fst a.val.snd
        ((oldCoordinateEquiv D m).symm (Finsupp.single c 1, 0)) := by
  classical
  calc
    commonToAdded D m x a =
        commonToAdded D m (∑ c ∈ x.support, Finsupp.single c (x c)) a := by
      congr 2
      exact (Finsupp.sum_single x).symm
    _ = ∑ c ∈ x.support, commonToAdded D m (Finsupp.single c (x c)) a := by
      simp only [map_sum]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      calc
        commonToAdded D m (Finsupp.single c (x c)) a =
            x c * commonToAdded D m (Finsupp.single c 1) a := by
          rw [show Finsupp.single c (x c) = (x c) • Finsupp.single c 1 by ext; simp]
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        _ = _ := by rw [commonToAdded_apply]; rfl

/-- The finite Schur block evaluates by summing its matrix entries over the input support. -/
theorem removedToAdded_apply_eq_sum_support (D : CoefficientModel K I W) (m : I → ℤ)
    (z : RemovedIndex m →₀ K) (a : AddedIndex m) :
    removedToAdded D m z a = ∑ e ∈ z.support, z e * schurEntry D m a e := by
  classical
  calc
    removedToAdded D m z a =
        removedToAdded D m (∑ e ∈ z.support, Finsupp.single e (z e)) a := by
      congr 2
      exact (Finsupp.sum_single z).symm
    _ = ∑ e ∈ z.support, removedToAdded D m (Finsupp.single e (z e)) a := by
      simp only [map_sum]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      calc
        removedToAdded D m (Finsupp.single e (z e)) a =
            z e * removedToAdded D m (Finsupp.single e 1) a := by
          rw [show Finsupp.single e (z e) = (z e) • Finsupp.single e 1 by ext; simp]
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
        _ = _ := by rw [removedToAdded_single]

variable {C : Type v} {Eminus : Type w} {Eplus : Type x}
variable [AddCommGroup C] [Module K C]
variable [AddCommGroup Eminus] [Module K Eminus]
variable [AddCommGroup Eplus] [Module K Eplus]

/-- The block map left after splitting old and shifted principal data into common, removed, and
added coordinates.  The common coordinate is unchanged; the new finite coordinates are `A x+B z`.
-/
def schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    C × Eminus →ₗ[K] C × Eplus where
  toFun p := (p.1, A p.1 + B p.2)
  map_add' p q := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  map_smul' a p := by ext <;> simp

@[simp]
theorem schurMap_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) (p : C × Eminus) :
    schurMap A B p = (p.1, A p.1 + B p.2) := by simp [schurMap]

/-- The actual shifted principal map, constructed from the native coefficient dictionary. -/
noncomputable def shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    W →ₗ[K] (PrincipalIndex I →₀ K) :=
  (shiftedPrincipalSplit K m).symm.toLinearMap.comp <|
    (schurMap (commonToAdded D m) (removedToAdded D m)).comp
      (oldCoordinateEquiv D m).toLinearMap

/-- In exact old and shifted coordinates, the constructed principal map is the Schur block
`(x,z) ↦ (x, A x + B z)`. -/
theorem shiftedPrincipal_block (D : CoefficientModel K I W) (m : I → ℤ) (f : W) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m f) =
      schurMap (commonToAdded D m) (removedToAdded D m) (oldCoordinateEquiv D m f) := by
  simp [shiftedPrincipal]

private theorem common_removed_reconstruct (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) :
    commonSection D m (oldCoordinateEquiv D m f).1 +
        removedSection D m (oldCoordinateEquiv D m f).2 = f := by
  apply (oldCoordinateEquiv D m).injective
  simp [commonSection, removedSection]

/-- The added window is the sum of the common and removed reconstructions; thus `A` and `B` are
derived from the actual coefficient dictionary rather than independently assumed. -/
theorem added_eq_commonToAdded_add_removedToAdded (D : CoefficientModel K I W)
    (m : I → ℤ) (f : W) :
    D.added m f =
      commonToAdded D m (oldCoordinateEquiv D m f).1 +
        removedToAdded D m (oldCoordinateEquiv D m f).2 := by
  change D.added m f =
    D.added m (commonSection D m (oldCoordinateEquiv D m f).1) +
      D.added m (removedSection D m (oldCoordinateEquiv D m f).2)
  rw [← map_add, common_removed_reconstruct]

/-- Exact common/added description of the constructed shifted principal coefficients. -/
theorem shiftedPrincipal_coordinates (D : CoefficientModel K I W) (m : I → ℤ) (f : W) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m f) =
      ((oldCoordinateEquiv D m f).1, D.added m f) := by
  rw [shiftedPrincipal_block, schurMap_apply]
  apply Prod.ext
  · rfl
  · exact (added_eq_commonToAdded_add_removedToAdded D m f).symm

@[simp]
theorem shiftedPrincipal_added_coefficient (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (a : AddedIndex m) :
    shiftedPrincipal D m f ((shiftedIndexEquiv m).symm (Sum.inr a)) =
      D.coefficient a.val.fst a.val.snd f := by
  rw [← shiftedPrincipalSplit_added_apply]
  rw [shiftedPrincipal_coordinates]
  exact D.added_apply m f a

@[simp]
theorem shiftedPrincipal_common_coefficient (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (c : CommonIndex m) :
    shiftedPrincipal D m f ((shiftedIndexEquiv m).symm (Sum.inl c)) =
      D.coefficient ((oldIndexEquiv m).symm (Sum.inl c)).val.fst
        ((oldIndexEquiv m).symm (Sum.inl c)).val.snd f := by
  rw [← shiftedPrincipalSplit_common_apply]
  rw [shiftedPrincipal_coordinates]
  change (oldPrincipalSplit K m (D.principal f)).1 c = _
  rw [oldPrincipalSplit_common_apply, D.principal_apply]

/-- Exact native coefficient reindexing under the integer exponent lift:
`a′ᵢ(n) = aᵢ(n + mᵢ)`. -/
theorem shiftedPrincipal_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (p : PrincipalIndex I) :
    shiftedPrincipal D m f p =
      D.coefficient p.val.fst (p.val.snd + m p.val.fst) f := by
  generalize hs : shiftedIndexEquiv m p = s
  cases s with
  | inl c =>
      have hp : (shiftedIndexEquiv m).symm (Sum.inl c) = p := by
        rw [← hs, (shiftedIndexEquiv m).symm_apply_apply]
      have hv : c.val = (p.val.fst, p.val.snd + m p.val.fst) := by
        have hc := congrArg shiftedSplitIndexValue hs
        exact (by
          simpa [shiftedSplitIndexValue] using
            hc.symm.trans (shiftedIndexEquiv_value m p))
      calc
        shiftedPrincipal D m f p =
            (shiftedPrincipalSplit K m (shiftedPrincipal D m f)).1 c := by
              rw [shiftedPrincipalSplit_common_apply, hp]
        _ = D.coefficient ((oldIndexEquiv m).symm (Sum.inl c)).val.fst
              ((oldIndexEquiv m).symm (Sum.inl c)).val.snd f :=
            shiftedPrincipal_common_coefficient D m f c
        _ = D.coefficient c.val.fst c.val.snd f := by
            rw [oldIndexEquiv_symm_inl_value]
        _ = D.coefficient p.val.fst (p.val.snd + m p.val.fst) f := by rw [hv]
  | inr a =>
      have hp : (shiftedIndexEquiv m).symm (Sum.inr a) = p := by
        rw [← hs, (shiftedIndexEquiv m).symm_apply_apply]
      have hv : a.val = (p.val.fst, p.val.snd + m p.val.fst) := by
        have ha := congrArg shiftedSplitIndexValue hs
        exact (by
          simpa [shiftedSplitIndexValue] using
            ha.symm.trans (shiftedIndexEquiv_value m p))
      calc
        shiftedPrincipal D m f p =
            (shiftedPrincipalSplit K m (shiftedPrincipal D m f)).2 a := by
              rw [shiftedPrincipalSplit_added_apply, hp]
        _ = D.coefficient a.val.fst a.val.snd f :=
            shiftedPrincipal_added_coefficient D m f a
        _ = D.coefficient p.val.fst (p.val.snd + m p.val.fst) f := by rw [hv]

/-- The explicit target shear removing the common-data contribution `A x`. -/
def targetShear (A : C →ₗ[K] Eplus) : (C × Eplus) ≃ₗ[K] C × Eplus where
  toFun p := (p.1, p.2 - A p.1)
  invFun p := (p.1, p.2 + A p.1)
  map_add' p q := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  map_smul' a p := by ext <;> simp [smul_sub]
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp]
theorem targetShear_apply (A : C →ₗ[K] Eplus) (p : C × Eplus) :
    targetShear A p = (p.1, p.2 - A p.1) := by simp [targetShear]

@[simp]
theorem targetShear_symm_apply (A : C →ₗ[K] Eplus) (p : C × Eplus) :
    (targetShear A).symm p = (p.1, p.2 + A p.1) := by simp [targetShear]

/-- After the target shear, the shifted principal map is exactly `id × B`. -/
theorem targetShear_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) (p : C × Eminus) :
    targetShear A (schurMap A B p) = (p.1, B p.2) := by
  ext <;> simp [schurMap, targetShear]

/-- The kernel of the full block is canonically the kernel of its finite Schur block. -/
def kerSchurEquiv (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    LinearMap.ker (schurMap A B) ≃ₗ[K] LinearMap.ker B where
  toFun p := ⟨p.val.snd, by
    have hfst : p.val.fst = 0 := by
      simpa [schurMap] using congrArg Prod.fst p.property
    have hsnd := congrArg Prod.snd p.property
    simpa [schurMap, hfst] using hsnd⟩
  invFun z := ⟨(0, z.val), by ext <;> simp [schurMap]⟩
  map_add' p q := rfl
  map_smul' a p := rfl
  left_inv p := by
    apply Subtype.ext
    have hfst : p.val.fst = 0 := by
      simpa [schurMap] using congrArg Prod.fst p.property
    ext <;> simp [hfst]
  right_inv z := rfl

@[simp]
theorem kerSchurEquiv_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (p : LinearMap.ker (schurMap A B)) : (kerSchurEquiv A B p).val = p.val.snd := by
  simp [kerSchurEquiv]

theorem schurMap_injective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Injective (schurMap A B) ↔ Function.Injective B := by
  constructor
  · intro h z z' hz
    have hp : schurMap A B (0, z) = schurMap A B (0, z') := by
      ext <;> simp [schurMap, hz]
    exact congrArg Prod.snd (h hp)
  · intro h p q hp
    have hfst : p.1 = q.1 := by
      simpa [schurMap] using congrArg Prod.fst hp
    have hsnd := congrArg Prod.snd hp
    have hB : B p.2 = B q.2 := by
      simpa [schurMap, hfst] using hsnd
    exact Prod.ext hfst (h hB)

theorem schurMap_surjective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Surjective (schurMap A B) ↔ Function.Surjective B := by
  constructor
  · intro h y
    obtain ⟨p, hp⟩ := h (0, y)
    refine ⟨p.2, ?_⟩
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    simp only [schurMap_apply] at h₁ h₂
    simpa [h₁] using h₂
  · intro h p
    obtain ⟨z, hz⟩ := h (p.2 - A p.1)
    refine ⟨(p.1, z), ?_⟩
    ext
    · rfl
    · simp [schurMap, hz]

theorem schurMap_bijective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Bijective (schurMap A B) ↔ Function.Bijective B := by
  constructor
  · rintro ⟨hi, hs⟩
    exact ⟨(schurMap_injective_iff A B).1 hi, (schurMap_surjective_iff A B).1 hs⟩
  · rintro ⟨hi, hs⟩
    exact ⟨(schurMap_injective_iff A B).2 hi, (schurMap_surjective_iff A B).2 hs⟩

/-- The constructed shifted principal map is injective exactly when its canonical finite Schur
block is injective. -/
theorem shiftedPrincipal_injective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Injective (shiftedPrincipal D m) ↔ Function.Injective (removedToAdded D m) := by
  constructor
  · intro h z z' hz
    let f := (oldCoordinateEquiv D m).symm (0, z)
    let g := (oldCoordinateEquiv D m).symm (0, z')
    have hfg : shiftedPrincipal D m f = shiftedPrincipal D m g := by
      apply (shiftedPrincipalSplit K m).injective
      rw [shiftedPrincipal_block, shiftedPrincipal_block]
      ext
      · simp [f, g]
      · simp [schurMap, f, g, hz]
    have := congrArg (oldCoordinateEquiv D m) (h hfg)
    simpa [f, g] using congrArg Prod.snd this
  · intro h f g hfg
    apply (oldCoordinateEquiv D m).injective
    apply (schurMap_injective_iff (commonToAdded D m) (removedToAdded D m)).2 h
    rw [← shiftedPrincipal_block, ← shiftedPrincipal_block, hfg]

/-- The constructed shifted principal map is surjective exactly when its canonical finite Schur
block is surjective. -/
theorem shiftedPrincipal_surjective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Surjective (shiftedPrincipal D m) ↔ Function.Surjective (removedToAdded D m) := by
  constructor
  · intro h y
    obtain ⟨f, hf⟩ := h ((shiftedPrincipalSplit K m).symm (0, y))
    refine ⟨(oldCoordinateEquiv D m f).2, ?_⟩
    have hs := congrArg (shiftedPrincipalSplit K m) hf
    rw [shiftedPrincipal_block] at hs
    have hfst := congrArg Prod.fst hs
    have hsnd := congrArg Prod.snd hs
    simp only [LinearEquiv.apply_symm_apply] at hfst hsnd
    have hx : (oldCoordinateEquiv D m f).1 = 0 := by
      simpa [schurMap] using hfst
    simpa [schurMap, hx] using hsnd
  · intro h q
    let y := shiftedPrincipalSplit K m q
    obtain ⟨z, hz⟩ := h (y.2 - commonToAdded D m y.1)
    refine ⟨(oldCoordinateEquiv D m).symm (y.1, z), ?_⟩
    apply (shiftedPrincipalSplit K m).injective
    rw [shiftedPrincipal_block]
    ext
    · simp [y]
    · simp [schurMap, y, hz]

/-- Bijectivity of the actual shifted principal map is completely controlled by `B`. -/
theorem shiftedPrincipal_bijective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Bijective (shiftedPrincipal D m) ↔ Function.Bijective (removedToAdded D m) := by
  exact and_congr (shiftedPrincipal_injective_iff D m)
    (shiftedPrincipal_surjective_iff D m)

/-- Reindex an equal-size Schur block as an endomorphism of the removed-coordinate space. -/
noncomputable def squareSchurMap (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) :
    (RemovedIndex m →₀ K) →ₗ[K] (RemovedIndex m →₀ K) :=
  (Finsupp.domLCongr e.symm).toLinearMap.comp (removedToAdded D m)

/-- The exact finite Schur determinant after the supplied equal-size reindexing. -/
noncomputable def schurDeterminant (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) : K :=
  LinearMap.det (squareSchurMap D m e)

private theorem removedToAdded_bijective_iff_square (D : CoefficientModel K I W)
    (m : I → ℤ) (e : RemovedIndex m ≃ AddedIndex m) :
    Function.Bijective (removedToAdded D m) ↔ Function.Bijective (squareSchurMap D m e) := by
  let E : (AddedIndex m →₀ K) ≃ₗ[K] (RemovedIndex m →₀ K) :=
    Finsupp.domLCongr e.symm
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · exact E.injective.comp hi
    · intro y
      obtain ⟨x, hx⟩ := hs (E.symm y)
      refine ⟨x, ?_⟩
      change E (removedToAdded D m x) = y
      rw [hx, E.apply_symm_apply]
  · rintro ⟨hi, hs⟩
    constructor
    · intro x y hxy
      apply hi
      change E (removedToAdded D m x) = E (removedToAdded D m y)
      rw [hxy]
    · intro y
      obtain ⟨x, hx⟩ := hs (E y)
      refine ⟨x, ?_⟩
      apply E.injective
      change E (removedToAdded D m x) = E y at hx
      exact hx

/-- In equal finite dimensions, the actual shifted principal map is bijective exactly when the
finite Schur determinant is nonzero. -/
theorem shiftedPrincipal_bijective_iff_schurDeterminant_ne_zero [Finite I]
    (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) :
    Function.Bijective (shiftedPrincipal D m) ↔ schurDeterminant D m e ≠ 0 := by
  let fintypeI : Fintype I := Fintype.ofFinite I
  rw [shiftedPrincipal_bijective_iff, removedToAdded_bijective_iff_square]
  · let f := squareSchurMap D m e
    constructor
    · intro h hdet
      have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 h.1
      exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet) hker
    · intro hdet
      have hker : LinearMap.ker f = ⊥ := by
        by_contra h
        exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
      have hi : Function.Injective f := LinearMap.ker_eq_bot.1 hker
      exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem removedIndex_false_of_nonnegative (m : I → ℤ) (hm : ∀ i, 0 ≤ m i)
    (e : RemovedIndex m) : False := by
  exact (not_lt_of_ge (hm e.val.fst)) (lt_of_lt_of_le e.property.1 e.property.2)

theorem addedIndex_false_of_nonpositive (m : I → ℤ) (hm : ∀ i, m i ≤ 0)
    (a : AddedIndex m) : False := by
  exact (not_lt_of_ge (le_trans a.property.2 (hm a.val.fst)))
    (lt_of_lt_of_le Int.zero_lt_one a.property.1)

/-- All-positive shifts create no new kernel. -/
theorem shiftedPrincipal_injective_of_nonnegative (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) : Function.Injective (shiftedPrincipal D m) := by
  apply (shiftedPrincipal_injective_iff D m).2
  intro x y _
  ext e
  exact (removedIndex_false_of_nonnegative m hm e).elim

/-- All-negative shifts create no cokernel. -/
theorem shiftedPrincipal_surjective_of_nonpositive (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) : Function.Surjective (shiftedPrincipal D m) := by
  apply (shiftedPrincipal_surjective_iff D m).2
  intro y
  refine ⟨0, ?_⟩
  ext a
  exact (addedIndex_false_of_nonpositive m hm a).elim

/-- The zero shift recovers a genuine principal equivalence. -/
theorem shiftedPrincipal_bijective_zero (D : CoefficientModel K I W) :
    Function.Bijective (shiftedPrincipal D (fun _ => 0)) :=
  ⟨shiftedPrincipal_injective_of_nonnegative D _ (fun _ => le_rfl),
    shiftedPrincipal_surjective_of_nonpositive D _ (fun _ => le_rfl)⟩

/-- With no cusp carrier every integer-shifted principal map is an equivalence. -/
theorem shiftedPrincipal_bijective_of_isEmpty [IsEmpty I]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Bijective (shiftedPrincipal D m) :=
  ⟨shiftedPrincipal_injective_of_nonnegative D m (fun i => isEmptyElim i),
    shiftedPrincipal_surjective_of_nonpositive D m (fun i => isEmptyElim i)⟩

/-- The kernel equivalence in the original global function space. -/
noncomputable def kerShiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    LinearMap.ker (shiftedPrincipal D m) ≃ₗ[K] LinearMap.ker (removedToAdded D m) where
  toFun f := ⟨(oldCoordinateEquiv D m f.val).2, by
    have hs := congrArg (shiftedPrincipalSplit K m) f.property
    rw [shiftedPrincipal_block] at hs
    have hx : (oldCoordinateEquiv D m f.val).1 = 0 := by
      simpa [schurMap] using congrArg Prod.fst hs
    simpa [schurMap, hx] using congrArg Prod.snd hs⟩
  invFun z := ⟨(oldCoordinateEquiv D m).symm (0, z.val), by
    apply (shiftedPrincipalSplit K m).injective
    rw [shiftedPrincipal_block]
    simp [schurMap]⟩
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp
  left_inv f := by
    apply Subtype.ext
    apply (oldCoordinateEquiv D m).injective
    have hs := congrArg (shiftedPrincipalSplit K m) f.property
    rw [shiftedPrincipal_block] at hs
    have hx : (oldCoordinateEquiv D m f.val).1 = 0 := by
      simpa [schurMap] using congrArg Prod.fst hs
    apply Prod.ext
    · simpa using hx.symm
    · simp
  right_inv z := by ext; simp

/-- The cokernel of a linear map, presented as the quotient by its range. -/
abbrev Cokernel {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) := N ⧸ LinearMap.range f

private def shearProjection (A : C →ₗ[K] Eplus) : C × Eplus →ₗ[K] Eplus where
  toFun y := y.2 - A y.1
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' a p := by simp [smul_sub]

private def cokerForward (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Cokernel (schurMap A B) →ₗ[K] Cokernel B :=
  (LinearMap.range (schurMap A B)).liftQ
    ((LinearMap.range B).mkQ.comp (shearProjection A)) <| by
      rintro p ⟨z, rfl⟩
      simp [shearProjection, schurMap, Submodule.Quotient.mk_eq_zero]

private def cokerBackward (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Cokernel B →ₗ[K] Cokernel (schurMap A B) :=
  (LinearMap.range B).liftQ
    ((LinearMap.range (schurMap A B)).mkQ.comp (LinearMap.inr K C Eplus)) <| by
      rintro y ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      apply (Submodule.Quotient.mk_eq_zero _).2
      exact ⟨(0, z), by simp [schurMap]⟩

/-- The cokernel of the infinite block is canonically the cokernel of the finite Schur block. -/
noncomputable def cokerSchurEquiv (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Cokernel (schurMap A B) ≃ₗ[K] Cokernel B :=
  LinearEquiv.ofLinearMap (cokerForward A B) (cokerBackward A B)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range B) y
      simp [cokerForward, cokerBackward, shearProjection])
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (schurMap A B)) y
      apply (Submodule.Quotient.eq _).2
      refine ⟨(-y.1, 0), ?_⟩
      rw [schurMap_apply]
      apply Prod.ext
      · simp
      · simp [shearProjection])

private noncomputable def shiftedCokerForward (D : CoefficientModel K I W) (m : I → ℤ) :
    Cokernel (shiftedPrincipal D m) →ₗ[K] Cokernel (removedToAdded D m) :=
  (LinearMap.range (shiftedPrincipal D m)).liftQ
    ((LinearMap.range (removedToAdded D m)).mkQ.comp <|
      (shearProjection (commonToAdded D m)).comp
        (shiftedPrincipalSplit K m).toLinearMap) <| by
      rintro q ⟨f, rfl⟩
      rw [LinearMap.mem_ker]
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨(oldCoordinateEquiv D m f).2, ?_⟩
      change removedToAdded D m (oldCoordinateEquiv D m f).2 =
        shearProjection (commonToAdded D m)
          (shiftedPrincipalSplit K m (shiftedPrincipal D m f))
      rw [shiftedPrincipal_block]
      simp [shearProjection, schurMap]

private noncomputable def shiftedCokerBackward (D : CoefficientModel K I W) (m : I → ℤ) :
    Cokernel (removedToAdded D m) →ₗ[K] Cokernel (shiftedPrincipal D m) :=
  (LinearMap.range (removedToAdded D m)).liftQ
    ((LinearMap.range (shiftedPrincipal D m)).mkQ.comp <|
      (shiftedPrincipalSplit K m).symm.toLinearMap.comp
        (LinearMap.inr K (CommonIndex m →₀ K) (AddedIndex m →₀ K))) <| by
      rintro y ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨(oldCoordinateEquiv D m).symm (0, z), ?_⟩
      apply (shiftedPrincipalSplit K m).injective
      rw [shiftedPrincipal_block]
      simp [schurMap]

/-- The cokernel equivalence in the original shifted principal coordinates. -/
noncomputable def cokerShiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    Cokernel (shiftedPrincipal D m) ≃ₗ[K] Cokernel (removedToAdded D m) :=
  LinearEquiv.ofLinearMap (shiftedCokerForward D m) (shiftedCokerBackward D m)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (removedToAdded D m)) y
      simp [shiftedCokerForward, shiftedCokerBackward, shearProjection])
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (shiftedPrincipal D m)) q
      apply (Submodule.Quotient.eq _).2
      refine ⟨(oldCoordinateEquiv D m).symm
        (-(shiftedPrincipalSplit K m q).1, 0), ?_⟩
      apply (shiftedPrincipalSplit K m).injective
      rw [shiftedPrincipal_block]
      apply Prod.ext
      · simp [shearProjection, schurMap]
      · simp [shearProjection, schurMap])

/-- If the codomain is zero, the kernel of a map is its whole domain. -/
def kerEquivOfCodomainSubsingleton {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (B : M →ₗ[K] N) (hN : ∀ y : N, y = 0) : LinearMap.ker B ≃ₗ[K] M where
  toFun x := x.val
  invFun x := ⟨x, hN (B x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- If the domain is zero, the cokernel of a map is its whole codomain. -/
noncomputable def cokerEquivOfDomainSubsingleton {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (B : M →ₗ[K] N) (hM : ∀ x : M, x = 0) : Cokernel B ≃ₗ[K] N :=
  LinearEquiv.ofLinearMap
    ((LinearMap.range B).liftQ LinearMap.id <| by
      rintro y ⟨x, rfl⟩
      rw [hM x]
      simp)
    (LinearMap.range B).mkQ
    (by
      apply LinearMap.ext
      intro y
      rfl)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range B) y
      rfl)

/-- A nonnegative exponent shift has the explicit finite added-window cokernel. -/
noncomputable def cokerShiftedPrincipalEquivAdded (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) :
    Cokernel (shiftedPrincipal D m) ≃ₗ[K] (AddedIndex m →₀ K) :=
  (cokerShiftedPrincipalEquiv D m).trans <|
    cokerEquivOfDomainSubsingleton (removedToAdded D m) <| by
      intro x
      ext e
      exact (removedIndex_false_of_nonnegative m hm e).elim

/-- A nonpositive exponent shift has the explicit finite removed-window kernel. -/
noncomputable def kerShiftedPrincipalEquivRemoved (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) :
    LinearMap.ker (shiftedPrincipal D m) ≃ₗ[K] (RemovedIndex m →₀ K) :=
  (kerShiftedPrincipalEquiv D m).trans <|
    kerEquivOfCodomainSubsingleton (removedToAdded D m) <| by
      intro y
      ext a
      exact (addedIndex_false_of_nonpositive m hm a).elim

private theorem finsupp_eq_single_of_unique {J : Type*} (e : J)
    (he : ∀ e' : J, e' = e) (x : J →₀ K) : x = Finsupp.single e (x e) := by
  ext e'
  rw [he e']
  simp

private theorem removedToAdded_apply_of_unique (D : CoefficientModel K I W)
    (m : I → ℤ) (a : AddedIndex m) (e : RemovedIndex m)
    (he : ∀ e' : RemovedIndex m, e' = e)
    (x : RemovedIndex m →₀ K) :
    removedToAdded D m x a = x e * schurEntry D m a e := by
  rw [finsupp_eq_single_of_unique e he x]
  have hs : Finsupp.single e (x e) = (x e) • Finsupp.single e 1 := by
    ext e'
    by_cases h : e = e' <;> simp [h]
  rw [hs, map_smul]
  simp [removedToAdded_single]

/-- For one removed and one added coordinate, the actual mixed shift is bijective exactly when
its unique Schur entry is nonzero. -/
theorem shiftedPrincipal_bijective_iff_single_schurEntry_ne_zero
    (D : CoefficientModel K I W) (m : I → ℤ)
    (a : AddedIndex m) (e : RemovedIndex m)
    (ha : ∀ a' : AddedIndex m, a' = a) (he : ∀ e' : RemovedIndex m, e' = e) :
    Function.Bijective (shiftedPrincipal D m) ↔ schurEntry D m a e ≠ 0 := by
  rw [shiftedPrincipal_bijective_iff]
  constructor
  · intro hB hzero
    have hz : removedToAdded D m (Finsupp.single e 1) = 0 := by
      ext a'
      rw [ha a', removedToAdded_single, hzero]
      simp
    have hsingle := hB.1 (show
      removedToAdded D m (Finsupp.single e 1) = removedToAdded D m 0 by simpa using hz)
    have := DFunLike.congr_fun hsingle e
    simp at this
  · intro hentry
    constructor
    · intro x y hxy
      rw [finsupp_eq_single_of_unique e he x, finsupp_eq_single_of_unique e he y]
      congr 1
      have hv := DFunLike.congr_fun hxy a
      rw [removedToAdded_apply_of_unique D m a e he,
        removedToAdded_apply_of_unique D m a e he] at hv
      exact mul_right_cancel₀ hentry hv
    · intro y
      refine ⟨Finsupp.single e (y a / schurEntry D m a e), ?_⟩
      ext a'
      rw [ha a', removedToAdded_apply_of_unique D m a e he]
      simp [hentry]

section Finite

/-- The Fredholm index, with finite kernel and cokernel dimensions. -/
noncomputable def fredholmIndex {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) : ℤ :=
  (Module.finrank K (LinearMap.ker f) : ℤ) - (Module.finrank K (Cokernel f) : ℤ)

theorem finrank_ker_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Module.finrank K (LinearMap.ker (schurMap A B)) =
      Module.finrank K (LinearMap.ker B) :=
  LinearEquiv.finrank_eq (kerSchurEquiv A B)

theorem finrank_coker_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Module.finrank K (Cokernel (schurMap A B)) = Module.finrank K (Cokernel B) :=
  LinearEquiv.finrank_eq (cokerSchurEquiv A B)

/-- The common infinite summand cancels from the index. -/
theorem fredholmIndex_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    fredholmIndex (schurMap A B) = fredholmIndex B := by
  simp only [fredholmIndex, finrank_ker_schurMap, finrank_coker_schurMap]

/-- Rank-nullity turns the finite Schur index into `dim E₋ - dim E₊`. -/
theorem fredholmIndex_eq_finrank_sub {M N : Type x}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [Module.Finite K M] [Module.Finite K N] [HasRankNullity.{x} K]
    [StrongRankCondition K] (B : M →ₗ[K] N) :
    fredholmIndex B = (Module.finrank K M : ℤ) - Module.finrank K N := by
  have hdom := (LinearMap.ker B).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq B.quotKerEquivRange] at hdom
  have hcod := (LinearMap.range B).finrank_quotient_add_finrank
  change (Module.finrank K (LinearMap.ker B) : ℤ) -
      Module.finrank K (N ⧸ LinearMap.range B) =
    (Module.finrank K M : ℤ) - Module.finrank K N
  omega

theorem fredholmIndex_schurMap_eq_finrank_sub
    {M N : Type x} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [Module.Finite K M] [Module.Finite K N] [HasRankNullity.{x} K]
    [StrongRankCondition K] (A : C →ₗ[K] N) (B : M →ₗ[K] N) :
    fredholmIndex (schurMap A B) =
      (Module.finrank K M : ℤ) - Module.finrank K N := by
  rw [fredholmIndex_schurMap, fredholmIndex_eq_finrank_sub]

theorem finrank_ker_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    Module.finrank K (LinearMap.ker (shiftedPrincipal D m)) =
      Module.finrank K (LinearMap.ker (removedToAdded D m)) :=
  LinearEquiv.finrank_eq (kerShiftedPrincipalEquiv D m)

theorem finrank_coker_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    Module.finrank K (Cokernel (shiftedPrincipal D m)) =
      Module.finrank K (Cokernel (removedToAdded D m)) :=
  LinearEquiv.finrank_eq (cokerShiftedPrincipalEquiv D m)

/-- The infinite common summand cancels from the actual shifted principal index. -/
theorem fredholmIndex_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    fredholmIndex (shiftedPrincipal D m) = fredholmIndex (removedToAdded D m) := by
  simp only [fredholmIndex, finrank_ker_shiftedPrincipal, finrank_coker_shiftedPrincipal]

/-- Before evaluating the finite interval cardinalities, the index is exactly
`#Removed - #Added`. -/
theorem fredholmIndex_shiftedPrincipal_eq_card_sub [Fintype I]
    [HasRankNullity.{max u v} K] [StrongRankCondition K]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    fredholmIndex (shiftedPrincipal D m) =
      (Fintype.card (RemovedIndex m) : ℤ) - Fintype.card (AddedIndex m) := by
  rw [fredholmIndex_shiftedPrincipal, fredholmIndex_eq_finrank_sub]
  simp [Module.finrank_finsupp_self]

/-- Exact exponent-shift index formula. -/
theorem fredholmIndex_shiftedPrincipal_eq_neg_sum [Fintype I]
    [HasRankNullity.{max u v} K] [StrongRankCondition K]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    fredholmIndex (shiftedPrincipal D m) = -∑ i, m i := by
  rw [fredholmIndex_shiftedPrincipal_eq_card_sub, card_removed_sub_card_added]

end Finite

/-- A target is realized precisely when its sheared added coordinate lies in the range of `B`. -/
theorem mem_range_schurMap_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (y : C × Eplus) :
    y ∈ LinearMap.range (schurMap A B) ↔ y.2 - A y.1 ∈ LinearMap.range B := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, by simp [schurMap]⟩
  · rintro ⟨z, hz⟩
    refine ⟨(y.1, z), ?_⟩
    ext
    · rfl
    · rw [schurMap_apply, Prod.snd, hz]
      abel

/-- Explicit realization from a solution of the finite Schur equation. -/
theorem schurMap_realizes (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (y : C × Eplus) (z : Eminus) (hz : B z = y.2 - A y.1) :
    schurMap A B (y.1, z) = y := by
  ext
  · rfl
  · simp [schurMap, hz]

/-- The actual global function reconstructed through the original strong principal equivalence. -/
noncomputable def actualRealizer (D : CoefficientModel K I W) (m : I → ℤ)
    (y : (CommonIndex m →₀ K) × (AddedIndex m →₀ K))
    (z : RemovedIndex m →₀ K) : W :=
  (oldCoordinateEquiv D m).symm (y.1, z)

/-- A solution of the finite Schur equation produces an actual global function with precisely the
prescribed shifted principal data. -/
theorem actualRealizer_spec (D : CoefficientModel K I W) (m : I → ℤ)
    (y : (CommonIndex m →₀ K) × (AddedIndex m →₀ K))
    (z : RemovedIndex m →₀ K)
    (hz : removedToAdded D m z = y.2 - commonToAdded D m y.1) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m (actualRealizer D m y z)) = y := by
  rw [shiftedPrincipal_block]
  simpa [actualRealizer] using
    schurMap_realizes (commonToAdded D m) (removedToAdded D m) y z hz

/-- Exact realization criterion for arbitrary finite shifted principal data. -/
theorem mem_range_shiftedPrincipal_iff (D : CoefficientModel K I W) (m : I → ℤ)
    (q : PrincipalIndex I →₀ K) :
    q ∈ LinearMap.range (shiftedPrincipal D m) ↔
      (shiftedPrincipalSplit K m q).2 -
          commonToAdded D m (shiftedPrincipalSplit K m q).1 ∈
        LinearMap.range (removedToAdded D m) := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [shiftedPrincipal_block]
    exact (mem_range_schurMap_iff (commonToAdded D m) (removedToAdded D m) _).1
      ⟨oldCoordinateEquiv D m f, rfl⟩
  · intro h
    obtain ⟨z, hz⟩ := h
    let y := shiftedPrincipalSplit K m q
    refine ⟨actualRealizer D m y z, ?_⟩
    apply (shiftedPrincipalSplit K m).injective
    apply actualRealizer_spec
    simpa [y] using hz

/-- Two realizers of the same shifted data are equal exactly when their removed components agree;
in particular, injectivity of `B` gives uniqueness. -/
theorem schurMap_eq_of_eq_of_injective (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (hB : Function.Injective B) {p q : C × Eminus}
    (h : schurMap A B p = schurMap A B q) : p = q :=
  (schurMap_injective_iff A B).2 hB h

/-- The complete inverse of the block map when the finite Schur block is invertible. -/
def schurEquiv (A : C →ₗ[K] Eplus) (B : Eminus ≃ₗ[K] Eplus) :
    (C × Eminus) ≃ₗ[K] C × Eplus where
  toFun := schurMap A B
  invFun y := (y.1, B.symm (y.2 - A y.1))
  map_add' p q := by ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' a p := by simp
  left_inv p := by ext <;> simp [schurMap]
  right_inv y := by ext <;> simp [schurMap]

@[simp]
theorem schurEquiv_apply (A : C →ₗ[K] Eplus) (B : Eminus ≃ₗ[K] Eplus)
    (p : C × Eminus) : schurEquiv A B p = (p.1, A p.1 + B p.2) := by
  simp [schurEquiv, schurMap]

@[simp]
theorem schurEquiv_symm_apply (A : C →ₗ[K] Eplus) (B : Eminus ≃ₗ[K] Eplus)
    (y : C × Eplus) : (schurEquiv A B).symm y = (y.1, B.symm (y.2 - A y.1)) := by
  simp [schurEquiv]

/-- The complete actual shifted principal equivalence when the finite Schur block is bijective. -/
noncomputable def shiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) :
    W ≃ₗ[K] (PrincipalIndex I →₀ K) :=
  (oldCoordinateEquiv D m).trans
    (schurEquiv (commonToAdded D m)
      (LinearEquiv.ofBijective (removedToAdded D m) hB)) |>.trans
        (shiftedPrincipalSplit K m).symm

@[simp]
theorem shiftedPrincipalEquiv_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) (f : W) :
    shiftedPrincipalEquiv D m hB f = shiftedPrincipal D m f := by
  apply (shiftedPrincipalSplit K m).injective
  simp [shiftedPrincipalEquiv, shiftedPrincipal_block, schurEquiv_apply]

/-- Its inverse is the original global reconstruction with
`z = B⁻¹ (y₊ - A y_C)`. -/
theorem shiftedPrincipalEquiv_symm_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) (q : PrincipalIndex I →₀ K) :
    (shiftedPrincipalEquiv D m hB).symm q =
      actualRealizer D m (shiftedPrincipalSplit K m q)
        ((LinearEquiv.ofBijective (removedToAdded D m) hB).symm
          ((shiftedPrincipalSplit K m q).2 -
            commonToAdded D m (shiftedPrincipalSplit K m q).1)) := by
  simp [shiftedPrincipalEquiv, actualRealizer, schurEquiv_symm_apply]

end ExponentShift

end TauCeti
