/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Logic.Equiv.Sum

/-!
# Coefficient regions for shifted principal parts

This file sets up the linear-algebra obstruction that occurs when integer lifts of
chosen cusp exponents change which Fourier coefficients belong to a principal part: the four
coefficient-index regions, the common/removed/added splittings, and the chosen coefficient
dictionary with its coordinate blocks.  The Schur block itself is analysed in
`TauCeti.NumberTheory.ModularForms.VectorValued.ExponentShiftSchurObstruction.Schur`.  The chosen
principal map is an input: no existence result for arbitrary representations is asserted here.

The coefficient dictionary is algebraic and supplies no convergence assumption. Actual
modular-form gauges and coefficients are provided by
`TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic`.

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

/-- Inverting the removed-index equivalence preserves the underlying pair. -/
@[simp] theorem removedIndexSigmaEquiv_symm_val {I : Type*} (m : I → ℤ)
    (e : Σ i : I, Set.Ioc (m i) 0) :
    ((removedIndexSigmaEquiv m).symm e).val = (e.1, e.2.val) := by
  rfl

/-- Inverting the added-index equivalence preserves the underlying pair. -/
@[simp] theorem addedIndexSigmaEquiv_symm_val {I : Type*} (m : I → ℤ)
    (a : Σ i : I, Set.Icc 1 (m i)) :
    ((addedIndexSigmaEquiv m).symm a).val = (a.1, a.2.val) := by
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

/-- Nonnegative shifts have no removed coordinates. -/
theorem isEmpty_removedIndex_of_nonneg {I : Type*} (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) :
    IsEmpty (RemovedIndex m) :=
  ⟨fun e ↦ (not_lt_of_ge (hm e.val.fst)) (lt_of_lt_of_le e.property.1 e.property.2)⟩

/-- Nonpositive shifts have no added coordinates. -/
theorem isEmpty_addedIndex_of_nonpos {I : Type*} (m : I → ℤ) (hm : ∀ i, m i ≤ 0) :
    IsEmpty (AddedIndex m) :=
  ⟨fun a ↦ (not_lt_of_ge (le_trans a.property.2 (hm a.val.fst)))
    (lt_of_lt_of_le Int.zero_lt_one a.property.1)⟩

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
/-- Splitting the old index preserves its underlying component and exponent. -/
theorem sumElim_oldIndexEquiv {I : Type*} (m : I → ℤ) (p : PrincipalIndex I) :
    Sum.elim (fun c : CommonIndex m => c.val) (fun r : RemovedIndex m => r.val)
      (oldIndexEquiv m p) = p.val := by
  by_cases h : p.val.snd ≤ m p.val.fst
  · simp [oldIndexEquiv, h, Sum.elim_inl, commonSubtypeEquiv_val]
  · simp [oldIndexEquiv, h, Sum.elim_inr, removedSubtypeEquiv_val]

/-- The inverse old-index split preserves a common coordinate. -/
@[simp] theorem oldIndexEquiv_symm_inl_val {I : Type*} (m : I → ℤ) (c : CommonIndex m) :
    ((oldIndexEquiv m).symm (Sum.inl c)).val = c.val := by
  have h := sumElim_oldIndexEquiv m ((oldIndexEquiv m).symm (Sum.inl c))
  simpa using h.symm

/-- The inverse old-index split preserves a removed coordinate. -/
@[simp] theorem oldIndexEquiv_symm_inr_val {I : Type*} (m : I → ℤ)
    (e : RemovedIndex m) : ((oldIndexEquiv m).symm (Sum.inr e)).val = e.val := by
  have h := sumElim_oldIndexEquiv m ((oldIndexEquiv m).symm (Sum.inr e))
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

/-- Splitting the shifted index adds its component shift to the integer label. -/
theorem sumElim_shiftedIndexEquiv {I : Type*} (m : I → ℤ)
    (p : PrincipalIndex I) :
    Sum.elim (fun c : CommonIndex m => c.val) (fun a : AddedIndex m => a.val)
      (shiftedIndexEquiv m p) =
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
    rw [hs, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl,
      shiftedCommonSubtypeEquiv_val, shiftPrincipalEquiv_val]
  · have hs :
        (Equiv.sumCompl (fun q : ShiftBoundIndex m => q.val.snd ≤ 0)).symm
            (shiftPrincipalEquiv m p) = Sum.inr ⟨shiftPrincipalEquiv m p, h⟩ :=
        Equiv.sumCompl_symm_apply_of_neg
          (p := fun q : ShiftBoundIndex m => q.val.snd ≤ 0)
          (a := shiftPrincipalEquiv m p) h
    rw [hs, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr,
      addedSubtypeEquiv_val, shiftPrincipalEquiv_val]

/-- Inverting the split at a common coordinate subtracts its component shift. -/
@[simp] theorem shiftedIndexEquiv_symm_inl_val {I : Type*} (m : I → ℤ)
    (c : CommonIndex m) :
    ((shiftedIndexEquiv m).symm (Sum.inl c)).val =
      (c.val.fst, c.val.snd - m c.val.fst) := by
  have h := sumElim_shiftedIndexEquiv m
    ((shiftedIndexEquiv m).symm (Sum.inl c))
  rw [Equiv.apply_symm_apply, Sum.elim_inl] at h
  rw [h]
  simp

/-- Inverting the split at an added coordinate subtracts its component shift. -/
@[simp] theorem shiftedIndexEquiv_symm_inr_val {I : Type*} (m : I → ℤ)
    (a : AddedIndex m) :
    ((shiftedIndexEquiv m).symm (Sum.inr a)).val =
      (a.val.fst, a.val.snd - m a.val.fst) := by
  have h := sumElim_shiftedIndexEquiv m
    ((shiftedIndexEquiv m).symm (Sum.inr a))
  rw [Equiv.apply_symm_apply, Sum.elim_inr] at h
  rw [h]
  simp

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

/-- The inverse old split reconstructs a common coefficient. -/
@[simp]
theorem oldPrincipalSplit_symm_common_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (x : CommonIndex m →₀ K) (z : RemovedIndex m →₀ K)
    (c : CommonIndex m) :
    (oldPrincipalSplit K m).symm (x, z) ((oldIndexEquiv m).symm (Sum.inl c)) = x c := by
  simp [oldPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The inverse old split reconstructs a removed coefficient. -/
@[simp]
theorem oldPrincipalSplit_symm_removed_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (x : CommonIndex m →₀ K) (z : RemovedIndex m →₀ K)
    (e : RemovedIndex m) :
    (oldPrincipalSplit K m).symm (x, z) ((oldIndexEquiv m).symm (Sum.inr e)) = z e := by
  simp [oldPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The inverse shifted split reconstructs a common coefficient. -/
@[simp]
theorem shiftedPrincipalSplit_symm_common_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (x : CommonIndex m →₀ K) (y : AddedIndex m →₀ K)
    (c : CommonIndex m) :
    (shiftedPrincipalSplit K m).symm (x, y)
        ((shiftedIndexEquiv m).symm (Sum.inl c)) = x c := by
  simp [shiftedPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The inverse shifted split reconstructs an added coefficient. -/
@[simp]
theorem shiftedPrincipalSplit_symm_added_apply (K : Type*) [Semiring K] {I : Type*}
    (m : I → ℤ) (x : CommonIndex m →₀ K) (y : AddedIndex m →₀ K)
    (a : AddedIndex m) :
    (shiftedPrincipalSplit K m).symm (x, y)
        ((shiftedIndexEquiv m).symm (Sum.inr a)) = y a := by
  simp [shiftedPrincipalSplit, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-! ### A chosen native coefficient dictionary -/

/-- Data of the chosen principal-part theorem used by the exponent-shift construction.

The strong equivalence is deliberately a field: this file does not assert its existence for an
arbitrary representation.  The coefficient fields are arbitrary linear functionals agreeing
with `principal` at exponents at most zero. `added` supplies finitely supported window data;
when the carrier is infinite, this is an extra support hypothesis. No convergence condition
is imposed on the dictionary. -/
structure CoefficientModel (K : Type u) [Semiring K] (I : Type v) (W : Type w)
    [AddCommMonoid W] [Module K W] where
  /-- The principal-part equivalence for `W`. -/
  principal : W ≃ₗ[K] (PrincipalIndex I →₀ K)
  /-- The native coefficient functional at a component and integral exponent. -/
  coefficient : I → ℤ → W →ₗ[K] K
  principal_apply : ∀ (f : W) (p : PrincipalIndex I),
    principal f p = coefficient p.val.fst p.val.snd f
  /-- The finitely supported positive-window coefficients for an exponent shift. -/
  added : (m : I → ℤ) → W →ₗ[K] (AddedIndex m →₀ K)
  added_apply : ∀ (m : I → ℤ) (f : W) (p : AddedIndex m),
    added m f p = coefficient p.val.fst p.val.snd f

attribute [simp] CoefficientModel.principal_apply CoefficientModel.added_apply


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

/-- The element of `W` with the given common coordinates and zero removed coordinates. -/
noncomputable def commonSection (D : CoefficientModel K I W) (m : I → ℤ) :
    (CommonIndex m →₀ K) →ₗ[K] W :=
  (oldCoordinateEquiv D m).symm.toLinearMap.comp
    (LinearMap.inl K (CommonIndex m →₀ K) (RemovedIndex m →₀ K))

/-- The element of `W` with zero common coordinates and the given removed coordinates. -/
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

/-- The element of `W` with old coordinates supported at one removed coordinate, with value one. -/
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

/-- A canonical removed section is the principal-part basis element at its old index. -/
theorem principal_canonicalRemovedSection (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m) :
    D.principal (canonicalRemovedSection D m e) =
      Finsupp.single (⟨e.val, e.property.2⟩ : PrincipalIndex I) 1 := by
  have he :
      (oldIndexEquiv m).symm (Sum.inr e) =
        (⟨e.val, e.property.2⟩ : PrincipalIndex I) :=
    Subtype.ext (oldIndexEquiv_symm_inr_val m e)
  have h :
      D.principal (canonicalRemovedSection D m e) =
        Finsupp.single ((oldIndexEquiv m).symm (Sum.inr e)) 1 := by
    simp [canonicalRemovedSection, removedSection, oldCoordinateEquiv, oldPrincipalSplit,
      Finsupp.domLCongr_apply]
  rw [he] at h
  exact h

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
