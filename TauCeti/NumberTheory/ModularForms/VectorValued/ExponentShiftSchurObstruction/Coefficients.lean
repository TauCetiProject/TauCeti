/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import TauCeti.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Coefficient regions for shifted principal parts

This file sets up the linear-algebra obstruction that occurs when integer lifts of
chosen cusp exponents change which Fourier coefficients belong to a principal part: the four
coefficient-index regions, the common/removed/added splittings, and the chosen coefficient
dictionary with its coordinate blocks.  The Schur block itself is analysed in
`TauCeti.NumberTheory.ModularForms.VectorValued.ExponentShiftSchurObstruction.Schur`.  The chosen
principal map is an input: no existence result for arbitrary representations is asserted here.

`AnalyticCoefficientModel` attaches actual upper-half-plane functions, their native exponent
gauges and an eventual Laurent expansion to the dictionary. The Schur results use only
`CoefficientModel`, which supplies no convergence assumption.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1 (16 October 2013), §3.2, equation (23) (p. 10), Theorem 3.2
  (p. 11), and Proposition 3.1 (p. 13).

Equation (23) includes degree zero in the exponent-dependent principal part. Theorem 3.2(b)
provides a bijective exponent for an admissible multiplier with diagonal translation matrix;
this file takes the corresponding coefficient dictionary as supplied data, without constructing
that multiplier or proving the theorem. The removed and added regions are those of
Proposition 3.1, with its nonnegative pole-order label negated to give the integer exponent.

-/

public section

open scoped UpperHalfPlane

namespace TauCeti

open LinearMap

universe u v w x

namespace ExponentShift

/-! ### The four coefficient-index regions -/

/-- Principal coordinates, including the degree-zero coordinate. -/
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
/-- Removed coordinates as the disjoint union over components of integer intervals. -/
def removedIndexSigmaEquiv {I : Type*} (m : I → ℤ) :
    RemovedIndex m ≃ Σ i : I, Set.Ioc (m i) 0 :=
  Equiv.subtypeProdEquivSigmaSubtype fun i n => n ∈ Set.Ioc (m i) 0
/-- Added coordinates as the disjoint union over components of integer intervals. -/
def addedIndexSigmaEquiv {I : Type*} (m : I → ℤ) :
    AddedIndex m ≃ Σ i : I, Set.Icc 1 (m i) :=
  Equiv.subtypeProdEquivSigmaSubtype fun i n => n ∈ Set.Icc 1 (m i)
/-- The removed-index equivalence preserves its component and integer label. -/
@[simp] theorem removedIndexSigmaEquiv_apply {I : Type*} (m : I → ℤ)
    (e : RemovedIndex m) : removedIndexSigmaEquiv m e = ⟨e.val.fst, ⟨e.val.snd, e.property⟩⟩ := by
  rfl

/-- The added-index equivalence preserves its component and integer label. -/
@[simp] theorem addedIndexSigmaEquiv_apply {I : Type*} (m : I → ℤ)
    (a : AddedIndex m) : addedIndexSigmaEquiv m a = ⟨a.val.fst, ⟨a.val.snd, a.property⟩⟩ := by
  rfl

/-- The removed region is finite for a finite cusp carrier. -/
noncomputable instance removedIndexFintype {I : Type*} [Fintype I] (m : I → ℤ) :
    Fintype (RemovedIndex m) :=
  Fintype.ofEquiv (Σ i : I, Set.Ioc (m i) 0) (removedIndexSigmaEquiv m).symm
/-- The added region is finite for a finite cusp carrier. -/
noncomputable instance addedIndexFintype {I : Type*} [Fintype I] (m : I → ℤ) :
    Fintype (AddedIndex m) :=
  Fintype.ofEquiv (Σ i : I, Set.Icc 1 (m i)) (addedIndexSigmaEquiv m).symm
/-- Removed coordinates are finite when the component carrier is finite. -/
noncomputable instance removedIndexFinite {I : Type*} [Finite I] (m : I → ℤ) :
    Finite (RemovedIndex m) := by
  let := Fintype.ofFinite I
  infer_instance

/-- Added coordinates are finite when the component carrier is finite. -/
noncomputable instance addedIndexFinite {I : Type*} [Finite I] (m : I → ℤ) :
    Finite (AddedIndex m) := by
  let := Fintype.ofFinite I
  infer_instance

/-- The removed coordinate count is the sum of the negative parts of the shifts. -/
theorem card_removedIndex_eq_sum {I : Type*} [Fintype I] (m : I → ℤ) :
    (Fintype.card (RemovedIndex m) : ℤ) =
      ∑ i, ((-m i).toNat : ℤ) := by
  rw [Fintype.card_congr (removedIndexSigmaEquiv m), Fintype.card_sigma]
  simp
/-- The added coordinate count is the sum of the positive parts of the shifts. -/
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
    (commonSubtypeEquiv m p).val = p.val.val := by rfl
private theorem removedSubtypeEquiv_val {I : Type*} (m : I → ℤ)
    (p : {p : PrincipalIndex I // ¬p.val.snd ≤ m p.val.fst}) :
    (removedSubtypeEquiv m p).val = p.val.val := by rfl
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

/-- A common coordinate retains its underlying component and exponent. -/
@[simp] theorem oldSplitIndexValue_inl {I : Type*} {m : I → ℤ} (p : CommonIndex m) :
    oldSplitIndexValue (Sum.inl p) = p.val := by rfl

/-- A removed coordinate retains its underlying component and exponent. -/
@[simp] theorem oldSplitIndexValue_inr {I : Type*} {m : I → ℤ} (p : RemovedIndex m) :
    oldSplitIndexValue (Sum.inr p) = p.val := by rfl

/-- Splitting the old index preserves its underlying component and exponent. -/
theorem oldSplitIndexValue_oldIndexEquiv {I : Type*} (m : I → ℤ) (p : PrincipalIndex I) :
    oldSplitIndexValue (oldIndexEquiv m p) = p.val := by
  by_cases h : p.val.snd ≤ m p.val.fst
  · simp [oldIndexEquiv, h, oldSplitIndexValue, commonSubtypeEquiv_val]
  · simp [oldIndexEquiv, h, oldSplitIndexValue, removedSubtypeEquiv_val]

/-- The inverse old-index split preserves a common coordinate. -/
@[simp] theorem oldIndexEquiv_symm_inl_val {I : Type*} (m : I → ℤ) (c : CommonIndex m) :
    ((oldIndexEquiv m).symm (Sum.inl c)).val = c.val := by
  have h := oldSplitIndexValue_oldIndexEquiv m ((oldIndexEquiv m).symm (Sum.inl c))
  simpa [oldSplitIndexValue] using h.symm

/-- The inverse old-index split preserves a removed coordinate. -/
@[simp] theorem oldIndexEquiv_symm_inr_val {I : Type*} (m : I → ℤ)
    (e : RemovedIndex m) : ((oldIndexEquiv m).symm (Sum.inr e)).val = e.val := by
  have h := oldSplitIndexValue_oldIndexEquiv m ((oldIndexEquiv m).symm (Sum.inr e))
  simpa using h.symm

private def ShiftBoundIndex {I : Type*} (m : I → ℤ) :=
  {p : I × ℤ // p.2 ≤ m p.1}

private def shiftPrincipalEquiv {I : Type*} (m : I → ℤ) :
    PrincipalIndex I ≃ ShiftBoundIndex m :=
  ((Equiv.refl I).prodShear fun i => Equiv.addRight (m i)).subtypeEquiv fun p => by simp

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
    (shiftPrincipalEquiv m p).val = (p.val.fst, p.val.snd + m p.val.fst) := by rfl

private theorem shiftedCommonSubtypeEquiv_val {I : Type*} (m : I → ℤ)
    (p : {p : ShiftBoundIndex m // p.val.snd ≤ 0}) :
    (shiftedCommonSubtypeEquiv m p).val = p.val.val := by rfl

private theorem addedSubtypeEquiv_val {I : Type*} (m : I → ℤ)
    (p : {p : ShiftBoundIndex m // ¬p.val.snd ≤ 0}) :
    (addedSubtypeEquiv m p).val = p.val.val := by rfl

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

/-- A common shifted coordinate retains its old component and exponent. -/
@[simp] theorem shiftedSplitIndexValue_inl {I : Type*} {m : I → ℤ} (p : CommonIndex m) :
    shiftedSplitIndexValue (Sum.inl p) = p.val := by rfl

/-- An added shifted coordinate retains its old component and exponent. -/
@[simp] theorem shiftedSplitIndexValue_inr {I : Type*} {m : I → ℤ} (p : AddedIndex m) :
    shiftedSplitIndexValue (Sum.inr p) = p.val := by rfl

/-- Splitting the shifted index adds its component shift to the integer label. -/
theorem shiftedSplitIndexValue_shiftedIndexEquiv {I : Type*} (m : I → ℤ)
    (p : PrincipalIndex I) : shiftedSplitIndexValue (shiftedIndexEquiv m p) =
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
    -- The private subtype equivalence preserves the underlying pair; display this value.
    change (shiftedCommonSubtypeEquiv m ⟨shiftPrincipalEquiv m p, h⟩).val = _
    rw [shiftedCommonSubtypeEquiv_val, shiftPrincipalEquiv_val]
  · have hs :
        (Equiv.sumCompl (fun q : ShiftBoundIndex m => q.val.snd ≤ 0)).symm
            (shiftPrincipalEquiv m p) = Sum.inr ⟨shiftPrincipalEquiv m p, h⟩ :=
        Equiv.sumCompl_symm_apply_of_neg
          (p := fun q : ShiftBoundIndex m => q.val.snd ≤ 0)
          (a := shiftPrincipalEquiv m p) h
    rw [hs]
    -- The private subtype equivalence preserves the underlying pair; display this value.
    change (addedSubtypeEquiv m ⟨shiftPrincipalEquiv m p, h⟩).val = _
    rw [addedSubtypeEquiv_val, shiftPrincipalEquiv_val]

/-- A common coordinate is the integer shift of its inverse image. -/
@[simp] theorem shiftedIndexEquiv_symm_inl_val {I : Type*} (m : I → ℤ)
    (c : CommonIndex m) :
    let p := (shiftedIndexEquiv m).symm (Sum.inl c)
    (p.val.fst, p.val.snd + m p.val.fst) = c.val := by
  simpa using (shiftedSplitIndexValue_shiftedIndexEquiv m
    ((shiftedIndexEquiv m).symm (Sum.inl c))).symm

/-- An added coordinate is the integer shift of its inverse image. -/
@[simp] theorem shiftedIndexEquiv_symm_inr_val {I : Type*} (m : I → ℤ)
    (a : AddedIndex m) :
    let p := (shiftedIndexEquiv m).symm (Sum.inr a)
    (p.val.fst, p.val.snd + m p.val.fst) = a.val := by
  simpa using (shiftedSplitIndexValue_shiftedIndexEquiv m
    ((shiftedIndexEquiv m).symm (Sum.inr a))).symm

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

/-- The common projection reads the coefficient at the inverse old index. -/
@[simp]
theorem oldPrincipalSplit_common_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (f : PrincipalIndex I →₀ K) (p : CommonIndex m) :
    (oldPrincipalSplit K m f).1 p = f ((oldIndexEquiv m).symm (Sum.inl p)) := by
  simp [oldPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The removed projection reads the coefficient at the inverse old index. -/
@[simp]
theorem oldPrincipalSplit_removed_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (f : PrincipalIndex I →₀ K) (p : RemovedIndex m) :
    (oldPrincipalSplit K m f).2 p = f ((oldIndexEquiv m).symm (Sum.inr p)) := by
  simp [oldPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The common projection reads the coefficient at the inverse shifted index. -/
@[simp]
theorem shiftedPrincipalSplit_common_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (f : PrincipalIndex I →₀ K) (p : CommonIndex m) :
    (shiftedPrincipalSplit K m f).1 p =
      f ((shiftedIndexEquiv m).symm (Sum.inl p)) := by
  simp [shiftedPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The added projection reads the coefficient at the inverse shifted index. -/
@[simp]
theorem shiftedPrincipalSplit_added_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (f : PrincipalIndex I →₀ K) (p : AddedIndex m) :
    (shiftedPrincipalSplit K m f).2 p =
      f ((shiftedIndexEquiv m).symm (Sum.inr p)) := by
  simp [shiftedPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-! ### A chosen native coefficient dictionary -/

/-- Data of the chosen principal-part theorem used by the exponent-shift construction.

The strong equivalence is deliberately a field: this file does not assert its existence for an
arbitrary representation.  The coefficient fields are arbitrary linear functionals agreeing
with `principal` at exponents at most zero. `added` supplies finitely supported window data;
when the carrier is infinite, this is an extra support hypothesis. Convergence belongs to
`AnalyticCoefficientModel`. -/
structure CoefficientModel (K : Type u) [Semiring K] (I : Type v) (W : Type w)
    [AddCommMonoid W] [Module K W] where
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

/-- Actual upper-half-plane component functions with a chosen coefficient dictionary.

The principal equivalence, width, translation law, meromorphic gauge and eventual
convergent Laurent expansion are supplied hypotheses; existence of this data is not asserted.
Only `actual` is stored: the periodic gauge is the native `exponentGauge` accessor. -/
structure AnalyticCoefficientModel (I : Type v) (W : Type w)
    [AddCommMonoid W] [Module ℂ W] extends CoefficientModel ℂ I W where
  /-- The translation width. -/
  width : ℝ
  /-- The exponent of each component. -/
  exponent : I → ℂ
  /-- Actual component functions on the upper half-plane. -/
  actual : I → W →ₗ[ℂ] (ℍ → ℂ)
  actual_translation : ∀ (i : I) (f : W) (τ : ℍ),
    actual i f (width +ᵥ τ) =
      Complex.exp (2 * Real.pi * Complex.I * exponent i) * actual i f τ
  meromorphic_gauge : ∀ (i : I) (f : W),
    MeromorphicOn
      (TauCeti.UpperHalfPlane.exponentGauge width (exponent i) (actual i f) ∘
        UpperHalfPlane.ofComplex) {τ : ℂ | 0 < τ.im}
  hasSum_gauge : ∀ (i : I) (f : W), ∃ h : ℝ, ∀ τ : ℍ, h < τ.im →
    HasSum (fun n : ℤ ↦ coefficient i n f *
      Complex.exp (2 * Real.pi * Complex.I * n * τ / width))
      (TauCeti.UpperHalfPlane.exponentGauge width (exponent i) (actual i f) τ)

namespace AnalyticCoefficientModel

variable {I : Type v} {W : Type w} [AddCommMonoid W] [Module ℂ W]

open TauCeti.UpperHalfPlane

/-- The integer-lifted exponent vector. -/
def shiftedExponent (D : AnalyticCoefficientModel I W) (m : I → ℤ) : I → ℂ :=
  fun i ↦ D.exponent i + m i

/-- An integer lift adds the chosen integer to each exponent. -/
@[simp] theorem shiftedExponent_apply (D : AnalyticCoefficientModel I W)
    (m : I → ℤ) (i : I) : D.shiftedExponent m i = D.exponent i + m i := by rfl

/-- An integer shift does not change the translation multiplier. -/
theorem exp_shiftedExponent (D : AnalyticCoefficientModel I W) (m : I → ℤ) (i : I) :
    Complex.exp (2 * Real.pi * Complex.I * D.shiftedExponent m i) =
      Complex.exp (2 * Real.pi * Complex.I * D.exponent i) :=
  Complex.exp_two_pi_mul_I_mul_add_intCast _ _

/-- The native gauge for the shifted exponent. -/
noncomputable def shiftedGauge (D : AnalyticCoefficientModel I W) (m : I → ℤ)
    (i : I) (f : W) : ℍ → ℂ :=
  exponentGauge D.width (D.shiftedExponent m i) (D.actual i f)

/-- The shifted native gauge removes the exponential factor of the shifted exponent. -/
theorem shiftedGauge_apply (D : AnalyticCoefficientModel I W) (m : I → ℤ)
    (i : I) (f : W) (τ : ℍ) :
    D.shiftedGauge m i f τ =
      Complex.exp (-(2 * Real.pi * Complex.I * D.shiftedExponent m i * τ / D.width)) *
        D.actual i f τ := by
  rw [shiftedGauge, exponentGauge_apply]

/-- Successive native gauges express the integer change of lift. -/
theorem shiftedGauge_eq_exponentGauge (D : AnalyticCoefficientModel I W) (m : I → ℤ)
    (i : I) (f : W) : D.shiftedGauge m i f =
      exponentGauge D.width (m i) (exponentGauge D.width (D.exponent i) (D.actual i f)) := by
  rw [exponentGauge_exponentGauge, shiftedGauge, shiftedExponent_apply, add_comm]

/-- The shifted gauge remains periodic and meromorphic on the upper half-plane. -/
theorem shiftedGauge_periodic_meromorphic (D : AnalyticCoefficientModel I W)
    (m : I → ℤ) (i : I) (f : W) :
    Function.Periodic (D.shiftedGauge m i f ∘ UpperHalfPlane.ofComplex) D.width ∧
      MeromorphicOn (D.shiftedGauge m i f ∘ UpperHalfPlane.ofComplex)
        {τ : ℂ | 0 < τ.im} := by
  constructor
  · by_cases hh : D.width = 0
    · rw [hh]
      intro z
      rw [Complex.ofReal_zero, add_zero]
    · rw [shiftedGauge]
      apply (periodic_exponentGauge_comp_ofComplex_iff hh).2
      intro τ
      rw [exp_shiftedExponent]
      exact D.actual_translation i f τ
  · rw [shiftedGauge_eq_exponentGauge]
    intro z hz
    have hf := (show AnalyticAt ℂ (fun τ : ℂ ↦ Complex.exp
      (-(2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width))) z by
        fun_prop).meromorphicAt.mul (D.meromorphic_gauge i f z hz)
    apply hf.congr
    filter_upwards [(UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hz).filter_mono
      nhdsWithin_le_nhds] with τ hτ
    simp only [Function.comp_apply, id_eq] at hτ
    simp only [Pi.mul_apply, Function.comp_apply, exponentGauge_apply]
    rw [hτ]

/-- The shifted gauge has the reindexed coefficients above some height. -/
theorem hasSum_shiftedGauge (D : AnalyticCoefficientModel I W) (m : I → ℤ)
    (i : I) (f : W) : ∃ h : ℝ, ∀ τ : ℍ, h < τ.im →
    HasSum (fun n : ℤ ↦ D.coefficient i (n + m i) f *
      Complex.exp (2 * Real.pi * Complex.I * n * τ / D.width)) (D.shiftedGauge m i f τ) := by
  obtain ⟨h, hh⟩ := D.hasSum_gauge i f
  refine ⟨h, fun τ hτ ↦ ?_⟩
  rw [shiftedGauge_eq_exponentGauge, exponentGauge_apply]
  have hs := (Equiv.addRight (m i)).hasSum_iff.mpr ((hh τ hτ).mul_left
    (Complex.exp (-(2 * Real.pi * Complex.I * (m i : ℂ) * τ / D.width))))
  convert hs using 1
  funext n
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [mul_left_comm, ← Complex.exp_add]
  apply congrArg (fun z : ℂ ↦ D.coefficient i (n + m i) f * Complex.exp z)
  push_cast
  ring

/-- Reconstruction with the shifted native gauge recovers the same actual function. -/
theorem exp_shifted_mul_shiftedGauge (D : AnalyticCoefficientModel I W)
    (m : I → ℤ) (i : I) (f : W) (τ : ℍ) :
    Complex.exp (2 * Real.pi * Complex.I * D.shiftedExponent m i * τ / D.width) *
        D.shiftedGauge m i f τ = D.actual i f τ := by
  rw [shiftedGauge, exp_mul_exponentGauge]

end AnalyticCoefficientModel

variable {K : Type u} [Semiring K]
variable {I : Type v} {W : Type w}
variable [AddCommMonoid W] [Module K W]

/-- Original principal coordinates, split into common and removed coordinates. -/
noncomputable def oldCoordinateEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    W ≃ₗ[K] (CommonIndex m →₀ K) × (RemovedIndex m →₀ K) :=
  D.principal.trans (oldPrincipalSplit K m)

/-- Old coordinates are the principal dictionary followed by its common/removed split. -/
theorem oldCoordinateEquiv_apply (D : CoefficientModel K I W) (m : I → ℤ) (f : W) :
    oldCoordinateEquiv D m f = oldPrincipalSplit K m (D.principal f) := by rfl

/-- The common coordinate is the supplied coefficient functional. -/
@[simp] theorem oldCoordinateEquiv_common_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (c : CommonIndex m) :
    (oldCoordinateEquiv D m f).1 c = D.coefficient c.val.fst c.val.snd f := by
  rw [oldCoordinateEquiv_apply, oldPrincipalSplit_common_apply, D.principal_apply,
    oldIndexEquiv_symm_inl_val]

/-- The removed coordinate is the supplied coefficient functional. -/
@[simp] theorem oldCoordinateEquiv_removed_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (e : RemovedIndex m) :
    (oldCoordinateEquiv D m f).2 e = D.coefficient e.val.fst e.val.snd f := by
  rw [oldCoordinateEquiv_apply, oldPrincipalSplit_removed_apply, D.principal_apply,
    oldIndexEquiv_symm_inr_val]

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

/-- The common section reconstructs through the inverse old-coordinate equivalence. -/
theorem commonSection_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (x : CommonIndex m →₀ K) :
    commonSection D m x = (oldCoordinateEquiv D m).symm (x, 0) := by rfl

/-- The removed section reconstructs through the inverse old-coordinate equivalence. -/
theorem removedSection_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (z : RemovedIndex m →₀ K) :
    removedSection D m z = (oldCoordinateEquiv D m).symm (0, z) := by rfl

/-- The common section has its prescribed common coordinates and zero removed coordinates. -/
@[simp] theorem oldCoordinateEquiv_commonSection (D : CoefficientModel K I W) (m : I → ℤ)
    (x : CommonIndex m →₀ K) : oldCoordinateEquiv D m (commonSection D m x) = (x, 0) := by
  rw [commonSection_apply, LinearEquiv.apply_symm_apply]

/-- The removed section has zero common coordinates and its prescribed removed coordinates. -/
@[simp] theorem oldCoordinateEquiv_removedSection (D : CoefficientModel K I W) (m : I → ℤ)
    (z : RemovedIndex m →₀ K) : oldCoordinateEquiv D m (removedSection D m z) = (0, z) := by
  rw [removedSection_apply, LinearEquiv.apply_symm_apply]

/-- The canonical global section attached to one removed coordinate. -/
noncomputable def canonicalRemovedSection (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m) : W :=
  removedSection D m (Finsupp.single e 1)

/-- Added coefficients created by reconstructing only the common old principal data. -/
noncomputable def commonToAdded (D : CoefficientModel K I W) (m : I → ℤ) :
    (CommonIndex m →₀ K) →ₗ[K] (AddedIndex m →₀ K) :=
  (D.added m).comp (commonSection D m)

/-- The Schur block from removed old coordinates to added shifted coordinates. -/
noncomputable def removedToAdded (D : CoefficientModel K I W) (m : I → ℤ) :
    (RemovedIndex m →₀ K) →ₗ[K] (AddedIndex m →₀ K) :=
  (D.added m).comp (removedSection D m)

/-- Entries of the removed-to-added coefficient matrix. -/
noncomputable def schurEntry (D : CoefficientModel K I W) (m : I → ℤ)
    (a : AddedIndex m) (e : RemovedIndex m) : K :=
  D.coefficient a.val.fst a.val.snd (canonicalRemovedSection D m e)

/-- The common-to-added map evaluates the supplied added dictionary on the common section. -/
theorem commonToAdded_eq (D : CoefficientModel K I W) (m : I → ℤ)
    (x : CommonIndex m →₀ K) : commonToAdded D m x = D.added m (commonSection D m x) := by rfl

/-- The Schur map evaluates the supplied added dictionary on the removed section. -/
theorem removedToAdded_eq (D : CoefficientModel K I W) (m : I → ℤ)
    (z : RemovedIndex m →₀ K) : removedToAdded D m z = D.added m (removedSection D m z) := by rfl

/-- A canonical removed section is the reconstruction of one removed basis vector. -/
theorem canonicalRemovedSection_def (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m) :
    canonicalRemovedSection D m e = removedSection D m (Finsupp.single e 1) := by rfl

/-- A Schur entry evaluates the added coefficient on a canonical removed section. -/
theorem schurEntry_def (D : CoefficientModel K I W) (m : I → ℤ)
    (a : AddedIndex m) (e : RemovedIndex m) :
    schurEntry D m a e = D.coefficient a.val.fst a.val.snd (canonicalRemovedSection D m e) := by rfl

/-- The common-to-added coordinate is the supplied coefficient of the common section. -/
@[simp]
theorem commonToAdded_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (x : CommonIndex m →₀ K) (a : AddedIndex m) :
    commonToAdded D m x a = D.coefficient a.val.fst a.val.snd (commonSection D m x) := by
  simp [commonToAdded, D.added_apply]

/-- The image of a removed basis vector is its column of Schur entries. -/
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
  rw [LinearMap.apply_apply_eq_finsuppSum_mul, Finsupp.sum]
  simp only [RingHom.id_apply, commonToAdded_apply, commonSection_apply]

/-- The Schur block evaluates by summing its matrix entries over the input support. -/
theorem removedToAdded_apply_eq_sum_support (D : CoefficientModel K I W) (m : I → ℤ)
    (z : RemovedIndex m →₀ K) (a : AddedIndex m) :
    removedToAdded D m z a = ∑ e ∈ z.support, z e * schurEntry D m a e := by
  rw [LinearMap.apply_apply_eq_finsuppSum_mul, Finsupp.sum]
  simp only [RingHom.id_apply, removedToAdded_single]

end ExponentShift

end TauCeti
