/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.FormSpace
import Mathlib.Order.Northcott

/-!
# Minimal integer vectors of positive definite forms

This file defines the arithmetic minimum `PosDefForm.min`, which is zero in rank zero,
and its shell `PosDefForm.minimalVectors`. The standard lattice in `PosDefForm.FormSpace`
gives finite sublevels, and `Northcott.exists_min_image` gives attainment in positive rank.
The shell is finite and stable under negation. The minimum determines the lattice packing
radius, and the shell is used to study perfect forms in Voronoi theory.
-/

public section

namespace TauCeti.PosDefForm

variable {n : ℕ}

/-- The infimum of the values of `A` on nonzero integer vectors.
In rank zero there are none, so the minimum is zero by `Real.sInf_empty`; see `min_fin_zero`. -/
noncomputable def min (A : PosDefForm n) : ℝ :=
  sInf ((A.eval ∘ intCast) '' {v : Fin n → ℤ | v ≠ 0})

/-- The minimum is the infimum of the values on nonzero integer vectors. -/
theorem min_def (A : PosDefForm n) : A.min = sInf ((A.eval ∘ intCast) '' {v : Fin n → ℤ | v ≠ 0}) :=
  min.eq_def A

/-- In rank zero, the minimum is zero because there are no nonzero integer vectors. -/
@[simp]
theorem min_fin_zero (A : PosDefForm 0) : A.min = 0 := by
  have hempty : {v : Fin 0 → ℤ | v ≠ 0} = ∅ := by
    ext v
    simp [Subsingleton.elim v 0]
  rw [min_def, hempty, Set.image_empty, Real.sInf_empty]

/-- The minimum is a lower bound for the value of `A` on any nonzero integer vector. -/
theorem min_le_eval (A : PosDefForm n) {v : Fin n → ℤ} (hv : v ≠ 0) :
    A.min ≤ A.eval (intCast v) := by
  rw [min_def]
  refine csInf_le ⟨0, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact A.eval_nonneg (intCast w)

/-- The minimum of a positive definite form is nonnegative, including in rank zero. -/
theorem min_nonneg (A : PosDefForm n) : 0 ≤ A.min := by
  rw [min_def]
  apply Real.sInf_nonneg
  rintro _ ⟨w, _, rfl⟩
  exact A.eval_nonneg (intCast w)

/-- The nonzero integer vectors at which `A` attains its minimum. -/
def minimalVectors (A : PosDefForm n) : Set (Fin n → ℤ) :=
  {v | v ≠ 0 ∧ A.eval (intCast v) = A.min}

/-- Membership in `A.minimalVectors` means nonzero and attaining `A.min`.
This characterization is not a simp rule: `neg_mem_minimalVectors` normalizes
negated membership without expanding the predicate. -/
theorem mem_minimalVectors_iff (A : PosDefForm n) (v : Fin n → ℤ) :
    v ∈ A.minimalVectors ↔ v ≠ 0 ∧ A.eval (intCast v) = A.min :=
  Iff.rfl

/-- For each real bound `C`, only finitely many integer vectors have value at most `C`. -/
theorem finite_setOf_eval_le (A : PosDefForm n) (C : ℝ) :
    {v : Fin n → ℤ | A.eval (intCast v) ≤ C}.Finite := by
  let embed : (Fin n → ℤ) → FormSpace A := fun v ↦ (stdLatticeEquiv A v : FormSpace A)
  have hembed : Function.Injective embed :=
    Subtype.val_injective.comp (stdLatticeEquiv A).injective
  have hfinite :
      (Metric.closedBall (0 : FormSpace A) (Real.sqrt C) ∩ (A.stdLattice : Set _)).Finite := by
    rw [stdLattice_eq_span]
    exact ZSpan.setFinite_inter (A.stdBasis) Metric.isBounded_closedBall
  refine (hfinite.preimage hembed.injOn).subset ?_
  intro v hv
  have hsq : ‖embed v‖ ^ 2 = A.eval (intCast v) := norm_sq_stdLatticeEquiv A v
  have hle : ‖embed v‖ ^ 2 ≤ C := hsq.trans_le hv
  have hnorm : ‖embed v‖ ≤ Real.sqrt C := by
    rw [← Real.sqrt_sq (norm_nonneg (embed v))]
    exact Real.sqrt_le_sqrt hle
  exact ⟨Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hnorm),
    (stdLatticeEquiv A v).property⟩

/-- The shell of minimal integer vectors of `A` is finite. -/
theorem finite_minimalVectors (A : PosDefForm n) : A.minimalVectors.Finite := by
  refine (A.finite_setOf_eval_le A.min).subset ?_
  intro v hv
  exact ((A.mem_minimalVectors_iff v).mp hv).2.le

/-- A vector is minimal for `A` if and only if its negation is minimal. -/
@[simp]
theorem neg_mem_minimalVectors (A : PosDefForm n) {v : Fin n → ℤ} :
    -v ∈ A.minimalVectors ↔ v ∈ A.minimalVectors := by
  simp only [mem_minimalVectors_iff, neg_ne_zero, intCast_neg, QuadraticMap.map_neg]

/-- In positive rank, `A` attains its minimum at a nonzero integer vector. -/
theorem minimalVectors_nonempty (A : PosDefForm n) [NeZero n] : A.minimalVectors.Nonempty := by
  let : Northcott (A.eval ∘ intCast) := ⟨A.finite_setOf_eval_le⟩
  have hne : ({v : Fin n → ℤ | v ≠ 0} : Set _).Nonempty := by
    refine ⟨1, ?_⟩
    exact one_ne_zero
  obtain ⟨v, hv, hmin⟩ := Northcott.exists_min_image (A.eval ∘ intCast) _ hne
  refine ⟨v, (A.mem_minimalVectors_iff v).mpr ⟨hv, le_antisymm ?_ (A.min_le_eval hv)⟩⟩
  rw [min_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hmin w hw

/-- In positive rank, the minimum is strictly positive by positive definiteness at a minimizer. -/
theorem min_pos (A : PosDefForm n) [NeZero n] : 0 < A.min := by
  obtain ⟨v, hv⟩ := A.minimalVectors_nonempty
  obtain ⟨hv₀, hmin⟩ := (A.mem_minimalVectors_iff v).mp hv
  rw [← hmin]
  exact A.eval_pos (intCast_eq_zero_iff.not.mpr hv₀)

end TauCeti.PosDefForm
