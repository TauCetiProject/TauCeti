/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Barycenter
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Scalar Gromov–Wasserstein barycenters on one-point carriers

For singleton carriers there is only one possible transport plan. The objective reduces to the
weighted scalar distance powers, independently of the entropy coefficient. For two equally weighted
inputs the minimizers are the interval between the inputs at exponent one and its midpoint at
exponent two.
-/

public section

open Set
open scoped ENNReal

namespace TauCeti

/-- On singleton carriers the unique feasible joint plan has mass one in each component, and the
regularized objective is the weighted sum of scalar costs for every entropy coefficient. -/
theorem finiteGromovWassersteinBarycenterObjective_unit {J : Type*} [Fintype J] (p ε : ℝ)
    (w : PMF J) (a : J → ℝ) (z : ℝ) {F : J → Unit × Unit → ℝ}
    (hF : ∀ j, F j ∈ RealPlans (PMF.pure ()) (PMF.pure ())) :
    finiteGromovWassersteinBarycenterObjective p ε w (PMF.pure ()) (fun _ ↦ PMF.pure ())
      (fun j _ ↦ a j) (fun _ ↦ z, F) = ∑ j, (w j).toReal * |z - a j| ^ p := by
  have h (j : J) : F j ((), ()) = 1 := by simpa using (hF j).2.1 ()
  simp [finiteGromovWassersteinBarycenterObjective_def, entropicGromovWassersteinObjective_def,
    gromovWassersteinObjective_def, Matrix.relEntropy_def, Matrix.vecMulVec, h, Real.dist_eq]

local macro "fairLaw" : term =>
  `(PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    norm_num [Fintype.sum_bool, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]))
local macro "pairObjective" : term => `(fun (p ε a b z : ℝ) ↦
  finiteGromovWassersteinBarycenterObjective p ε fairLaw (PMF.pure ()) (fun _ ↦ PMF.pure ())
    (fun j _ ↦ if j then b else a) (fun _ ↦ z, fun _ _ ↦ 1))

/-- The finite objective for two equally weighted singleton inputs, at arbitrary real exponent. -/
theorem finiteGromovWassersteinBarycenterObjective_unit_pair (p ε a b z : ℝ) :
    pairObjective p ε a b z = (|z - a| ^ p + |z - b| ^ p) / 2 := by
  dsimp only
  rw [finiteGromovWassersteinBarycenterObjective_unit (hF := fun _ ↦ by
    refine ⟨by simp, ?_, ?_⟩ <;> simp)]
  simp only [Fintype.sum_bool, PMF.ofFintype_apply, Bool.false_eq_true, ite_false, ite_true]
  norm_num
  ring

/-- At exponent one the objective attains its minimum exactly between the input values. -/
theorem isMinOn_finiteGromovWassersteinBarycenterObjective_unit_pair_one (ε : ℝ) {a b z : ℝ}
    (hab : a ≤ b) : IsMinOn (pairObjective 1 ε a b) univ z ↔ z ∈ Icc a b := by
  simp only [isMinOn_iff, mem_univ, forall_const,
    finiteGromovWassersteinBarycenterObjective_unit_pair, Real.rpow_one, mem_Icc]
  constructor
  · intro h
    specialize h a
    rw [sub_self, abs_zero, zero_add, abs_of_nonpos (sub_nonpos.mpr hab)] at h
    constructor <;> by_contra! hz <;> grind [abs_le.mp, le_abs_self, neg_le_abs]
  · rintro ⟨haz, hzb⟩ y
    rw [abs_of_nonneg (sub_nonneg.mpr haz), abs_of_nonpos (sub_nonpos.mpr hzb)]
    linarith [le_abs_self (y - a), neg_le_abs (y - b)]

/-- The quadratic objective splits into squared displacement from the midpoint and its
minimum value, one quarter of the squared distance between the inputs. -/
theorem finiteGromovWassersteinBarycenterObjective_unit_pair_two (ε a b z : ℝ) :
    pairObjective 2 ε a b z = (z - (a + b) / 2) ^ 2 + ((b - a) / 2) ^ 2 := by
  rw [finiteGromovWassersteinBarycenterObjective_unit_pair]
  simp only [Real.rpow_two, sq_abs]
  ring

/-- At exponent two the scalar midpoint is the unique minimizer of the finite objective. -/
theorem isMinOn_finiteGromovWassersteinBarycenterObjective_unit_pair_two (ε a b z : ℝ) :
    IsMinOn (pairObjective 2 ε a b) univ z ↔ z = (a + b) / 2 := by
  simp only [isMinOn_iff, mem_univ, forall_const,
    finiteGromovWassersteinBarycenterObjective_unit_pair_two]
  constructor
  · intro h
    specialize h ((a + b) / 2)
    nlinarith [sq_nonneg (z - (a + b) / 2)]
  · rintro rfl y
    nlinarith [sq_nonneg (y - (a + b) / 2)]

end TauCeti
