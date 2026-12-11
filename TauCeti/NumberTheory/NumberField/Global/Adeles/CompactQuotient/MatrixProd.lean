/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient

/-!
# Means over the compact quotient of adelic matrices

Let `K` be a number field. An adelic matrix `M ∈ M_{m × k}(𝔸)` is given here by its archimedean
and finite components, `M = (M_∞, M_f) ∈ M_{m × k}(K_∞) × M_{m × k}(𝔸_f)`. The matrices over `K`
form a subgroup `TauCeti.GlobalNumberFields.rationalMatrixPairs K m k` with compact quotient
`M_{m × k}(𝔸) / M_{m × k}(K)` (`TauCeti.GlobalNumberFields.compactSpace_adelicMatrixQuotient`).

The **mean** of a complex function `F` of adelic matrices over this quotient
(`TauCeti.GlobalNumberFields.adelicMatrixMean`) integrates `F` at chosen coset representatives
against the Haar probability measure of the quotient; for `F` periodic under the matrices over
`K`, the choice of representatives does not matter.

## Main definitions

* `TauCeti.GlobalNumberFields.rationalMatrixPairs`: the matrices over `K` in the adelic matrices.
* `TauCeti.GlobalNumberFields.adelicMatrixMean`: the mean over the compact quotient.

## Attribution

The mean is that of `New.quotMean` in `grh/src/Lib/Adelic/QuotientMeasure/Basic.lean` of grh-lean
at revision `72fead1` (lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), there for an
adele ring given as a single ring.
-/

public section

noncomputable section

open MeasureTheory NumberField TopologicalSpace
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (m k : Type*)

/-- The **rational adelic matrices**: the matrices `(q, q)` with `q ∈ M_{m × k}(K)`, embedded in
the adelic matrices given by their archimedean and finite components. -/
def rationalMatrixPairs : AddSubgroup (Matrix m k (InfiniteAdeleRing K) × Matrix m k 𝔸ᶠ[K]) :=
  ((algebraMap K (InfiniteAdeleRing K)).toAddMonoidHom.mapMatrix.prod
    (algebraMap K 𝔸ᶠ[K]).toAddMonoidHom.mapMatrix).range

variable {K m k} in
/-- An adelic matrix is rational when both its components are the image of one matrix over
`K`. -/
theorem mem_rationalMatrixPairs {M : Matrix m k (InfiniteAdeleRing K) × Matrix m k 𝔸ᶠ[K]} :
    M ∈ rationalMatrixPairs K m k ↔
      ∃ q : Matrix m k K, (q.map (algebraMap K _), q.map (algebraMap K _)) = M :=
  Iff.rfl

/-- The quotient `M_{m × k}(𝔸) / M_{m × k}(K)` of the adelic matrices by the rational matrices. -/
abbrev AdelicMatrixQuotient : Type _ :=
  (Matrix m k (InfiniteAdeleRing K) × Matrix m k 𝔸ᶠ[K]) ⧸ rationalMatrixPairs K m k

/-- **The quotient of the adelic matrices by the rational matrices is compact.** It is the image
of a compact set of representatives
(`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`). -/
instance compactSpace_adelicMatrixQuotient :
    CompactSpace (AdelicMatrixQuotient K m k) := by
  obtain ⟨C, hC, hcover⟩ := exists_isCompact_forall_exists_add_map_mem K m k
  refine ⟨?_⟩
  have himage : (QuotientAddGroup.mk : _ → AdelicMatrixQuotient K m k) '' C = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨M, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨q, hq⟩ := hcover M
    exact ⟨_, hq, QuotientAddGroup.mk_add_of_mem M (b := (q.map _, q.map _)) ⟨q, rfl⟩⟩
  rw [← himage]
  exact hC.image continuous_quot_mk

variable {K m k}

/-- The **mean over `M_{m × k}(𝔸) / M_{m × k}(K)`** of a complex function `F` of adelic matrices:
the integral of `F` at the chosen coset representatives against the Haar probability measure of
the compact quotient, for the Borel sets of the quotient. For `F` periodic under the rational
matrices it is the mean of the function induced on the quotient. -/
def adelicMatrixMean (F : Matrix m k (InfiniteAdeleRing K) × Matrix m k 𝔸ᶠ[K] → ℂ) : ℂ :=
  letI : MeasurableSpace (AdelicMatrixQuotient K m k) := borel _
  haveI : BorelSpace (AdelicMatrixQuotient K m k) := ⟨rfl⟩
  ∫ q : AdelicMatrixQuotient K m k, F q.out ∂Measure.addHaarMeasure ⊤

/-- The mean of a constant function is its value: the Haar measure of the quotient is a
probability measure. -/
@[simp]
theorem adelicMatrixMean_const (c : ℂ) :
    adelicMatrixMean (fun _ ↦ c : Matrix m k (InfiniteAdeleRing K) × Matrix m k 𝔸ᶠ[K] → ℂ) =
      c := by
  let : MeasurableSpace (AdelicMatrixQuotient K m k) := borel _
  have : BorelSpace (AdelicMatrixQuotient K m k) := ⟨rfl⟩
  have h := Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts (AdelicMatrixQuotient K m k)))
  rw [PositiveCompacts.coe_top] at h
  rw [adelicMatrixMean, integral_const, measureReal_def, h]
  simp

/-- The mean is homogeneous: a constant factor comes out of it. -/
theorem adelicMatrixMean_const_mul (c : ℂ)
    (F : Matrix m k (InfiniteAdeleRing K) × Matrix m k 𝔸ᶠ[K] → ℂ) :
    adelicMatrixMean (fun M ↦ c * F M) = c * adelicMatrixMean F := by
  rw [adelicMatrixMean, adelicMatrixMean]
  exact integral_const_mul c _

end TauCeti.GlobalNumberFields
