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
# Coefficient regions for shifted principal parts

This file sets up the finite linear-algebra obstruction that occurs when integer lifts of
chosen cusp exponents change which Fourier coefficients belong to a principal part: the four
coefficient-index regions, the common/removed/added splittings, and the chosen coefficient
dictionary with its finite blocks.  The Schur block itself is analysed in
`TauCeti.NumberTheory.ModularForms.Terry.ExponentShiftSchurObstruction.Schur`.  The chosen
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
@[expose] def shiftedSplitIndexValue {I : Type*} {m : I → ℤ} :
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
@[expose] noncomputable def oldPrincipalSplit (K : Type*) [Semiring K] {I : Type*} (m : I → ℤ) :
    (PrincipalIndex I →₀ K) ≃ₗ[K]
      (CommonIndex m →₀ K) × (RemovedIndex m →₀ K) :=
  (Finsupp.domLCongr (oldIndexEquiv m)).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp K)

/-- The shifted principal-part dictionary, split into common and added coefficients. -/
@[expose] noncomputable def shiftedPrincipalSplit (K : Type*) [Semiring K] {I : Type*} (m : I → ℤ) :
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
from analytic hypotheses.  The component functions are only constrained on the upper half-plane
`{τ | 0 < τ.im}`: the factorization, translation law, periodicity, meromorphy and Laurent
expansion are all required there, so the gauge of an actual weakly holomorphic function such as
`j`, which has the real line as natural boundary, is admissible. -/
structure AnalyticCoefficientModel (I : Type v) (W : Type w)
    [AddCommGroup W] [Module ℂ W] extends CoefficientModel ℂ I W where
  /-- The positive translation width at the cusp. -/
  width : ℝ
  width_pos : 0 < width
  /-- The possibly nonreal exponent of each component. -/
  exponent : I → ℂ
  /-- The actual component function before removing its exponential factor; only its values
  on the upper half-plane are constrained. -/
  actual : I → W →ₗ[ℂ] (ℂ → ℂ)
  /-- The periodic meromorphic gauge of each actual component on the upper half-plane. -/
  gauge : I → W →ₗ[ℂ] (ℂ → ℂ)
  actual_eq_exp_mul_gauge : ∀ (i : I) (f : W) (τ : ℂ), 0 < τ.im →
    actual i f τ =
      Complex.exp (2 * Real.pi * Complex.I * exponent i * τ / width) * gauge i f τ
  actual_translation : ∀ (i : I) (f : W) (τ : ℂ), 0 < τ.im →
    actual i f (τ + width) =
      Complex.exp (2 * Real.pi * Complex.I * exponent i) * actual i f τ
  periodic_gauge : ∀ (i : I) (f : W) (τ : ℂ), 0 < τ.im →
    gauge i f (τ + width) = gauge i f τ
  meromorphic_gauge : ∀ (i : I) (f : W),
    MeromorphicOn (gauge i f) {τ : ℂ | 0 < τ.im}
  /-- A height above which the supplied Laurent expansion converges to the gauge. -/
  cuspHeight : I → W → ℝ
  hasSum_gauge : ∀ (i : I) (f : W) (τ : ℂ), 0 < τ.im → cuspHeight i f < τ.im →
    HasSum (fun n : ℤ ↦ coefficient i n f *
      Complex.exp (2 * Real.pi * Complex.I * n * τ / width)) (gauge i f τ)

/-- The supplied native coefficients genuinely give the convergent Laurent expansion
of every periodic meromorphic gauge sufficiently high in the cusp. -/
theorem AnalyticCoefficientModel.hasSum_gauge_of_high
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (i : I) (f : W) :
    ∀ τ : ℂ, 0 < τ.im → D.cuspHeight i f < τ.im →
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

/-- The integer gauge factor preserves periodicity and meromorphy on the upper half-plane. -/
theorem AnalyticCoefficientModel.shiftedGauge_periodic_meromorphic
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ) (i : I) (f : W) :
    (∀ τ : ℂ, 0 < τ.im → D.shiftedGauge m i f (τ + D.width) = D.shiftedGauge m i f τ) ∧
      MeromorphicOn (D.shiftedGauge m i f) {τ : ℂ | 0 < τ.im} := by
  constructor
  · intro τ hτ
    rw [shiftedGauge, shiftedGauge, D.periodic_gauge i f τ hτ, show
      -(2 * Real.pi * Complex.I * (m i : ℂ) * (τ + D.width) / D.width) =
        -(2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width) +
          (-m i : ℤ) * (2 * Real.pi * Complex.I) by
            field_simp [ne_of_gt D.width_pos]; push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I]
    simp
  · unfold shiftedGauge
    intro z hz
    exact (show AnalyticAt ℂ (fun τ ↦ Complex.exp
      (-(2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width))) z by fun_prop).meromorphicAt.mul
        (D.meromorphic_gauge i f z hz)

/-- The shifted gauge has the reindexed native coefficients used by `shiftedPrincipal_apply`. -/
theorem AnalyticCoefficientModel.hasSum_shiftedGauge_of_high
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ) (i : I) (f : W) (τ : ℂ)
    (hτ₀ : 0 < τ.im) (hτ : D.cuspHeight i f < τ.im) :
    HasSum (fun n : ℤ ↦ D.coefficient i (n + m i) f *
      Complex.exp (2 * Real.pi * Complex.I * n * τ / D.width)) (D.shiftedGauge m i f τ) := by
  have h := (D.hasSum_gauge i f τ hτ₀ hτ).mul_left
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
function pointwise on the upper half-plane. -/
theorem AnalyticCoefficientModel.exp_shifted_mul_shiftedGauge
    {I : Type v} {W : Type w} [AddCommGroup W] [Module ℂ W]
    (D : AnalyticCoefficientModel I W) (m : I → ℤ)
    (i : I) (f : W) (τ : ℂ) (hτ : 0 < τ.im) :
    Complex.exp (2 * Real.pi * Complex.I * D.shiftedExponent m i * τ / D.width) *
        D.shiftedGauge m i f τ = D.actual i f τ := by
  rw [D.actual_eq_exp_mul_gauge i f τ hτ]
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
@[expose] noncomputable def oldCoordinateEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    W ≃ₗ[K] (CommonIndex m →₀ K) × (RemovedIndex m →₀ K) :=
  D.principal.trans (oldPrincipalSplit K m)

/-- Reconstruct a global function from common data and no removed coefficients. -/
@[expose] noncomputable def commonSection (D : CoefficientModel K I W) (m : I → ℤ) :
    (CommonIndex m →₀ K) →ₗ[K] W :=
  (oldCoordinateEquiv D m).symm.toLinearMap.comp
    (LinearMap.inl K (CommonIndex m →₀ K) (RemovedIndex m →₀ K))

/-- Reconstruct a global function from removed data and no common coefficients. -/
@[expose] noncomputable def removedSection (D : CoefficientModel K I W) (m : I → ℤ) :
    (RemovedIndex m →₀ K) →ₗ[K] W :=
  (oldCoordinateEquiv D m).symm.toLinearMap.comp
    (LinearMap.inr K (CommonIndex m →₀ K) (RemovedIndex m →₀ K))

/-- The canonical global section attached to one removed coordinate. -/
noncomputable def canonicalRemovedSection (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m) : W :=
  removedSection D m (Finsupp.single e 1)

/-- Added coefficients created by reconstructing only the common old principal data. -/
@[expose] noncomputable def commonToAdded (D : CoefficientModel K I W) (m : I → ℤ) :
    (CommonIndex m →₀ K) →ₗ[K] (AddedIndex m →₀ K) :=
  (D.added m).comp (commonSection D m)

/-- The finite Schur block from removed old coordinates to added shifted coordinates. -/
@[expose] noncomputable def removedToAdded (D : CoefficientModel K I W) (m : I → ℤ) :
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
          simp only [map_smul, smul_apply, smul_eq_mul]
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
          simp only [map_smul, smul_apply, smul_eq_mul]
        _ = _ := by rw [removedToAdded_single]

end ExponentShift

end TauCeti
