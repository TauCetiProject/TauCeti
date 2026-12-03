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

The standard lattice of `PosDefForm.FormSpace` gives finite sublevels of a form on integer
vectors. This yields the finite shell `PosDefForm.minimalVectors`, which is stable under
negation and nonempty in positive rank.
-/

public section

namespace TauCeti.PosDefForm

variable {n : ℕ}

/-- The infimum of the values of `A` on nonzero integer vectors. -/
noncomputable def min (A : PosDefForm n) : ℝ :=
  sInf ((A.eval ∘ intCast) '' {v : Fin n → ℤ | v ≠ 0})

/-- The minimum is the infimum of the values on nonzero integer vectors. -/
@[simp]
theorem min_def (A : PosDefForm n) :
    A.min = sInf ((A.eval ∘ intCast) '' {v : Fin n → ℤ | v ≠ 0}) := by
  unfold min
  rfl

/-- In rank zero, the minimum is zero because there are no nonzero integer vectors. -/
theorem min_eq_zero (A : PosDefForm 0) : A.min = 0 := by
  have hempty : {v : Fin 0 → ℤ | v ≠ 0} = ∅ := by
    ext v
    simp [Subsingleton.elim v 0]
  rw [min_def, hempty, Set.image_empty, Real.sInf_empty]

/-- The nonzero integer vectors at which `A` attains its minimum. -/
def minimalVectors (A : PosDefForm n) : Set (Fin n → ℤ) :=
  {v | v ≠ 0 ∧ A.eval (intCast v) = A.min}

/-- Membership in `A.minimalVectors` means nonzero and attaining `A.min`. -/
@[simp]
theorem mem_minimalVectors_iff (A : PosDefForm n) (v : Fin n → ℤ) :
    v ∈ A.minimalVectors ↔ v ≠ 0 ∧ A.eval (intCast v) = A.min :=
  Iff.rfl

/-- For each real bound `C`, only finitely many integer vectors have value at most `C`. -/
theorem finite_setOf_eval_le (A : PosDefForm n) (C : ℝ) :
    {v : Fin n → ℤ | A.eval (intCast v) ≤ C}.Finite := by
  let embed : (Fin n → ℤ) → FormSpace A := fun v ↦ (FormSpace.toCoords A).symm (intCast v)
  have hembed : Function.Injective embed :=
    (FormSpace.toCoords A).symm.injective.comp intCast_injective
  have hfinite :
      (Metric.closedBall (0 : FormSpace A) (Real.sqrt C) ∩ (A.stdLattice : Set _)).Finite := by
    rw [stdLattice_eq_span]
    exact ZSpan.setFinite_inter (A.stdBasis) Metric.isBounded_closedBall
  refine (hfinite.preimage hembed.injOn).subset ?_
  intro v hv
  have hsq : ‖embed v‖ ^ 2 = A.eval (intCast v) := by
    rw [FormSpace.norm_sq_eq_eval, LinearEquiv.apply_symm_apply]
  have hle : ‖embed v‖ ^ 2 ≤ C := hsq.trans_le hv
  have hnorm : ‖embed v‖ ≤ Real.sqrt C := by
    rw [← Real.sqrt_sq (norm_nonneg (embed v))]
    exact Real.sqrt_le_sqrt hle
  exact ⟨Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hnorm),
    A.toCoords_symm_intCast_mem_stdLattice v⟩

/-- The shell of minimal integer vectors of `A` is finite. -/
theorem finite_minimalVectors (A : PosDefForm n) : A.minimalVectors.Finite := by
  refine (A.finite_setOf_eval_le A.min).subset ?_
  intro v hv
  exact ((A.mem_minimalVectors_iff v).mp hv).2.le

/-- Negation preserves membership in the shell of minimal vectors of `A`. -/
theorem minimalVectors_neg (A : PosDefForm n) {v : Fin n → ℤ} (hv : v ∈ A.minimalVectors) :
    -v ∈ A.minimalVectors := by
  simpa only [mem_minimalVectors_iff, neg_ne_zero, intCast_neg, QuadraticMap.map_neg] using hv

/-- In positive rank, `A` attains its minimum at a nonzero integer vector. -/
theorem minimalVectors_nonempty (A : PosDefForm n) [NeZero n] : A.minimalVectors.Nonempty := by
  let : Northcott (A.eval ∘ intCast) := ⟨A.finite_setOf_eval_le⟩
  have hne : ({v : Fin n → ℤ | v ≠ 0} : Set _).Nonempty := by
    refine ⟨1, ?_⟩
    exact one_ne_zero
  obtain ⟨v, hv, hmin⟩ := Northcott.exists_min_image (A.eval ∘ intCast) _ hne
  have hleast : IsLeast ((A.eval ∘ intCast) '' {w : Fin n → ℤ | w ≠ 0})
      ((A.eval ∘ intCast) v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hmin w hw
  refine ⟨v, (A.mem_minimalVectors_iff v).mpr ⟨hv, ?_⟩⟩
  rw [min_def]
  exact hleast.csInf_eq.symm

end TauCeti.PosDefForm
