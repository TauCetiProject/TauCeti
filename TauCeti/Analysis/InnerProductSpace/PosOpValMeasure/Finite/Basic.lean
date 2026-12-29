/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Basic

/-!
# Finite-outcome positive operator-valued measures

A finite-outcome positive operator-valued measure (POVM) on a finite coordinate space `ι` with
finite outcome type `Ω` is a family `effect : Ω → Matrix ι ι ℂ` of positive semidefinite matrices
summing to the identity (`TauCeti.FinitePOVM`).

When `Ω` carries a discrete measurable space, `FinitePOVM.toPosOpValMeasure` and
`PosOpValMeasure.toFinitePOVM` establish a bijection (`FinitePOVM.equivPosOpValMeasure`) between
`FinitePOVM ι Ω` and `PosOpValMeasure Ω (EuclideanSpace ℂ ι)`.

## Main declarations

* `TauCeti.FinitePOVM ι Ω`: finite-outcome POVMs on `ℂ^ι` with outcomes in `Ω`.
* `FinitePOVM.ext`, `isHermitian_effect`, `effect_nonneg`, `effect_le_one`, `sum_rank_le`,
  `nonempty_of_nonempty`: characteristic API, contractivity, and rank bound.
* `FinitePOVM.toPosOpValMeasure`, `toPosOpValMeasure_effect`, `toPosOpValMeasure_effect_singleton`,
  `toPosOpValMeasure_injective`: embedding into `PosOpValMeasure`.
* `PosOpValMeasure.toFinitePOVM`, `toFinitePOVM_effect`, `toPosOpValMeasure_toFinitePOVM`,
  `toFinitePOVM_toPosOpValMeasure`, `FinitePOVM.equivPosOpValMeasure`: inverse correspondence.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Theorem 4.6.
* M. A. Naimark, *On a representation of additive operator set functions*, C. R. (Doklady) Acad.
  Sci. URSS 41 (1943), 359–361.
-/

public section

open MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Matrix

namespace TauCeti

/-! ## Finite-outcome POVMs -/

/-- A finite-outcome positive operator-valued measure (POVM) on `ℂ^ι` indexed by outcomes `Ω`:
positive semidefinite complex matrices summing to the identity. -/
structure FinitePOVM (ι Ω : Type*) [Fintype ι] [DecidableEq ι] [Fintype Ω] where
  /-- The effect matrices indexed by outcomes. -/
  effect : Ω → Matrix ι ι ℂ
  /-- Each effect matrix is positive semidefinite. -/
  positive : ∀ i, (effect i).PosSemidef
  /-- The effects sum to the identity matrix. -/
  complete : ∑ i, effect i = 1

namespace FinitePOVM

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Two finite-outcome POVMs are equal if they agree on every outcome. -/
@[ext]
theorem ext {M N : FinitePOVM ι Ω} (h : ∀ i, M.effect i = N.effect i) : M = N := by
  cases M; cases N; congr; exact funext h

/-- Each effect of a finite POVM is Hermitian. -/
theorem isHermitian_effect (M : FinitePOVM ι Ω) (i : Ω) : (M.effect i).IsHermitian :=
  (M.positive i).isHermitian

/-- Each effect of a finite POVM is nonnegative in the Loewner matrix order. -/
theorem effect_nonneg (M : FinitePOVM ι Ω) (i : Ω) : 0 ≤ M.effect i :=
  Matrix.nonneg_iff_posSemidef.mpr (M.positive i)

/-- Contractivity: every effect of a finite POVM satisfies `M.effect i ≤ 1`. -/
theorem effect_le_one (M : FinitePOVM ι Ω) (i : Ω) : M.effect i ≤ 1 := by
  classical
  rw [← sub_nonneg, ← M.complete, ← Finset.sum_erase_add Finset.univ M.effect (Finset.mem_univ i),
    add_sub_cancel_right]
  exact Finset.sum_nonneg fun j _ => M.effect_nonneg j

/-- The sum of the ranks of the effects of a finite POVM on `ℂ^ι` is at most
`Fintype.card ι * Fintype.card Ω`. -/
theorem sum_rank_le (M : FinitePOVM ι Ω) :
    ∑ i, (M.effect i).rank ≤ Fintype.card ι * Fintype.card Ω := by
  calc ∑ i, (M.effect i).rank
      ≤ ∑ _i : Ω, Fintype.card ι :=
        Finset.sum_le_sum fun i _ => (M.effect i).rank_le_card_height
    _ = Fintype.card ι * Fintype.card Ω := by simp [mul_comm]

/-- A finite POVM on a nonempty coordinate space has a nonempty outcome type. -/
theorem nonempty_of_nonempty (M : FinitePOVM ι Ω) [hι : Nonempty ι] : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  have hc := M.complete
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
  obtain ⟨k⟩ := hι
  have := congrFun (congrFun hc k) k
  simp at this

/-! ## Embedding into `PosOpValMeasure` -/

section Measurable

variable [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- View a finite-outcome POVM on `ℂ^ι` as a `PosOpValMeasure` on `Ω` acting on
`EuclideanSpace ℂ ι`. -/
noncomputable def toPosOpValMeasure (M : FinitePOVM ι Ω) :
    PosOpValMeasure Ω (EuclideanSpace ℂ ι) where
  effect B _ :=
    (∑ i : Ω, B.indicator M.effect i).toEuclideanLin.toContinuousLinearMap
  diag ξ := Measure.sum fun i : Ω =>
    ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re • Measure.dirac i
  diag_finite ξ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ => by simp⟩
  inner_effect B hB ξ := by
    classical
    have hnn (i : Ω) :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr (M.positive i)).inner_nonneg_right ξ
    rw [Measure.sum_apply _ hB, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB,
      Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [ENNReal.toReal_sum fun i _ => by split_ifs <;> simp]
    push_cast
    rw [LinearMap.coe_toContinuousLinearMap', map_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte]
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hnn i)
      rw [ENNReal.toReal_ofReal hre]
      exact Complex.ext rfl him.symm
    · simp [hi]
  effect_univ := by
    ext ξ i
    simp [M.complete]

omit [DiscreteMeasurableSpace Ω] in
private lemma toPosOpValMeasure_effect_eq_sum_indicator (M : FinitePOVM ι Ω) (B : Set Ω)
    (hB : MeasurableSet B) :
    M.toPosOpValMeasure.effect B hB =
      (∑ i : Ω, B.indicator M.effect i).toEuclideanLin.toContinuousLinearMap :=
  (rfl)

omit [DiscreteMeasurableSpace Ω] in
/-- The effect of `M.toPosOpValMeasure` on a finite set of outcomes `s` is the operator of
`∑ i ∈ s, M.effect i`. -/
theorem toPosOpValMeasure_effect (M : FinitePOVM ι Ω) (s : Finset Ω)
    (h : MeasurableSet (s : Set Ω)) :
    M.toPosOpValMeasure.effect s h =
      (∑ i ∈ s, M.effect i).toEuclideanLin.toContinuousLinearMap := by
  classical
  rw [M.toPosOpValMeasure_effect_eq_sum_indicator]
  have hsum : ∑ i : Ω, (s : Set Ω).indicator M.effect i = ∑ i ∈ s, M.effect i := by
    simp [Set.indicator_apply, Finset.sum_ite_mem]
  rw [hsum]

/-- The effect of `M.toPosOpValMeasure` on a singleton `{i}` is the operator of `M.effect i`. -/
@[simp]
theorem toPosOpValMeasure_effect_singleton (M : FinitePOVM ι Ω) (i : Ω)
    (h : MeasurableSet ({i} : Set Ω)) :
    M.toPosOpValMeasure.effect {i} h = (M.effect i).toEuclideanLin.toContinuousLinearMap := by
  simpa using M.toPosOpValMeasure_effect {i} (by simp)

/-- Embedding finite-outcome POVMs into `PosOpValMeasure` is injective. -/
theorem toPosOpValMeasure_injective :
    Function.Injective (toPosOpValMeasure (ι := ι) (Ω := Ω)) := by
  intro M N h
  refine FinitePOVM.ext fun i => ?_
  have h1 := congrArg (fun E : PosOpValMeasure Ω (EuclideanSpace ℂ ι) =>
    E.effect {i} (MeasurableSet.singleton i)) h
  simp only [toPosOpValMeasure_effect_singleton] at h1
  exact Matrix.toEuclideanLin.injective (congrArg ContinuousLinearMap.toLinearMap h1)

end Measurable

end FinitePOVM

namespace PosOpValMeasure

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

/-- Recover a `FinitePOVM ι Ω` from a `PosOpValMeasure Ω (EuclideanSpace ℂ ι)` by evaluating on
singletons and applying `Matrix.toEuclideanLin.symm`. -/
noncomputable def toFinitePOVM (E : PosOpValMeasure Ω (EuclideanSpace ℂ ι)) : FinitePOVM ι Ω where
  effect i := Matrix.toEuclideanLin.symm (E.effect {i} (MeasurableSet.singleton i)).toLinearMap
  positive i := by
    rw [← Matrix.isPositive_toEuclideanLin_iff, LinearEquiv.apply_symm_apply]
    exact E.isPositive_effect {i} (MeasurableSet.singleton i)
  complete := by
    apply Matrix.toEuclideanLin.injective
    rw [map_sum]
    simp_rw [LinearEquiv.apply_symm_apply]
    have hdisj : ((Finset.univ : Finset Ω) : Set Ω).Pairwise
        (Function.onFun Disjoint fun i : Ω => ({i} : Set Ω)) :=
      fun _ _ _ _ hij => Set.disjoint_singleton.mpr hij
    have hsum := E.effect_biUnion_finset Finset.univ (fun i => MeasurableSet.singleton i) hdisj
    have hbi : (⋃ i ∈ (Finset.univ : Finset Ω), ({i} : Set Ω)) = Set.univ := by ext x; simp
    have hsum' : ∑ i : Ω, E.effect {i} (MeasurableSet.singleton i) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
      rw [← hsum, E.effect_congr hbi _ MeasurableSet.univ, E.effect_univ]
    have hlin := congrArg ContinuousLinearMap.toLinearMap hsum'
    simpa [map_sum] using hlin

/-- The effect matrix of `E.toFinitePOVM` at `i` corresponds to `E.effect {i}`. -/
@[simp]
theorem toFinitePOVM_effect (E : PosOpValMeasure Ω (EuclideanSpace ℂ ι)) (i : Ω) :
    E.toFinitePOVM.effect i =
      Matrix.toEuclideanLin.symm (E.effect {i} (MeasurableSet.singleton i)).toLinearMap :=
  (rfl)

/-- Converting a finite POVM to a `PosOpValMeasure` and back recovers the original `FinitePOVM`. -/
@[simp]
theorem toFinitePOVM_toPosOpValMeasure (M : FinitePOVM ι Ω) :
    M.toPosOpValMeasure.toFinitePOVM = M := by
  refine FinitePOVM.ext fun i => ?_
  rw [toFinitePOVM_effect, M.toPosOpValMeasure_effect_singleton]
  exact Matrix.toEuclideanLin.symm_apply_apply (M.effect i)

/-- Converting a `PosOpValMeasure` on a finite discrete outcome space to a `FinitePOVM` and back
recovers the original `PosOpValMeasure`. -/
@[simp]
theorem toPosOpValMeasure_toFinitePOVM (E : PosOpValMeasure Ω (EuclideanSpace ℂ ι)) :
    E.toFinitePOVM.toPosOpValMeasure = E := by
  classical
  refine PosOpValMeasure.ext fun B hB => ?_
  let s : Finset Ω := Finset.univ.filter (· ∈ B)
  have hs : (s : Set Ω) = B := by ext x; simp [s]
  have hdisj : (s : Set Ω).Pairwise (Function.onFun Disjoint fun i : Ω => ({i} : Set Ω)) :=
    fun _ _ _ _ hij => Set.disjoint_singleton.mpr hij
  have hbi : (⋃ i ∈ s, ({i} : Set Ω)) = B := by ext x; simp [s]
  rw [show E.toFinitePOVM.toPosOpValMeasure.effect B hB =
      E.toFinitePOVM.toPosOpValMeasure.effect s (hs.symm ▸ hB) by
        exact PosOpValMeasure.effect_congr _ hs.symm _ _,
    E.toFinitePOVM.toPosOpValMeasure_effect s]
  ext ξ k
  have hsum := E.effect_biUnion_finset s (fun i => MeasurableSet.singleton i) hdisj
  have hE : E.effect B hB = ∑ i ∈ s, E.effect {i} (MeasurableSet.singleton i) :=
    (E.effect_congr hbi.symm _ _).trans hsum
  rw [hE, LinearMap.coe_toContinuousLinearMap', map_sum]
  simp only [toFinitePOVM_effect, LinearEquiv.apply_symm_apply, LinearMap.sum_apply,
    sum_apply, ContinuousLinearMap.coe_coe]

end PosOpValMeasure

/-- Bijection between finite-outcome matrix POVMs and `PosOpValMeasure`s on a discrete finite
outcome space. -/
noncomputable def FinitePOVM.equivPosOpValMeasure (ι Ω : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] :
    FinitePOVM ι Ω ≃ PosOpValMeasure Ω (EuclideanSpace ℂ ι) where
  toFun := FinitePOVM.toPosOpValMeasure
  invFun := PosOpValMeasure.toFinitePOVM
  left_inv := PosOpValMeasure.toFinitePOVM_toPosOpValMeasure
  right_inv := PosOpValMeasure.toPosOpValMeasure_toFinitePOVM

/-- Applying `FinitePOVM.equivPosOpValMeasure` converts a `FinitePOVM` to a `PosOpValMeasure`. -/
@[simp]
theorem FinitePOVM.equivPosOpValMeasure_apply {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (M : FinitePOVM ι Ω) :
    FinitePOVM.equivPosOpValMeasure ι Ω M = M.toPosOpValMeasure :=
  (rfl)

/-- Applying `(FinitePOVM.equivPosOpValMeasure).symm` recovers a `FinitePOVM`. -/
@[simp]
theorem FinitePOVM.equivPosOpValMeasure_symm_apply {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (E : PosOpValMeasure Ω (EuclideanSpace ℂ ι)) :
    (FinitePOVM.equivPosOpValMeasure ι Ω).symm E = E.toFinitePOVM :=
  (rfl)

end TauCeti
