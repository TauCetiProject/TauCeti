/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# The Hodge star of one-forms on an oriented plane

On an oriented Euclidean plane with positive right-angle rotation `J = o.rightAngleRotation`, the
Hodge star of a vector is its rotation, `⋆u = J u` in `⋀¹`, because
`⟪⋆u, w⟫ = vol (u, w) = ⟪J u, w⟫`.
Dually, the Hodge star of a one-form `α` with values in any topological vector space is
`⋆α = -α ∘ J`.

## Main results

* `Orientation.hodgeStar_ιMulti_one_eq_ιMulti_rightAngleRotation`: `⋆u = J u` in `⋀¹`.
* `Orientation.valuedFormHodgeStar_apply_eq_neg_apply_rightAngleRotation`: `(⋆α) v = -α (J v)`
  for a vector-valued one-form `α`.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace Orientation

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2))

/-- **The Hodge star of a vector on an oriented plane is its right-angle rotation**: `⋆u = J u` in
`⋀¹`. -/
theorem hodgeStar_ιMulti_one_eq_ιMulti_rightAngleRotation (hkl : 1 + 1 = finrank ℝ E) (u : E) :
    o.hodgeStar hkl (ιMulti ℝ 1 ![u]) = ιMulti ℝ 1 ![o.rightAngleRotation u] := by
  -- Read the wedge of two vectors in the degree `finrank ℝ E`.
  have key : ∀ {d : ℕ} (hd : d = 2) (f : Fin 2 → E),
      ExteriorAlgebra.ιMulti ℝ d (f ∘ finCongr hd) = ExteriorAlgebra.ιMulti ℝ 2 f := by
    rintro d rfl f
    rfl
  refine ext_inner_ιMulti fun w ↦ ?_
  rw [inner_hodgeStar_apply, wedgePairing_apply_eq_of_coe_mul_eq _ hkl _ _
    (ιMulti ℝ _ (![u, w 0] ∘ finCongr (Fact.out : finrank ℝ E = 2))), volumeEquiv_ιMulti,
    inner_ιMulti_ιMulti]
  · rw [Matrix.det_unique, Matrix.of_apply, Fin.default_eq_zero, Matrix.cons_val_zero,
      inner_rightAngleRotation_left, areaForm_to_volumeForm]
    congr 1
  · simp only [ιMulti_apply_coe, key, ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    ext i
    fin_cases i <;> rfl

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul ℝ F]

/-- **The Hodge star of a one-form on an oriented plane**: `(⋆α) v = -α (J v)` for a one-form `α`
with values in a topological vector space, where `J` is the positive right-angle rotation. -/
theorem valuedFormHodgeStar_apply_eq_neg_apply_rightAngleRotation (hkl : 1 + 1 = finrank ℝ E)
    (α : E [⋀^Fin 1]→L[ℝ] F) (v : Fin 1 → E) :
    o.valuedFormHodgeStar hkl α v = -α (o.rightAngleRotation ∘ v) := by
  have hv : v = ![v 0] := by
    ext i
    fin_cases i
    rfl
  -- Since `⋆ (-J v) = -J (J v) = v`, the inverse star sends `v` to `-J v`.
  have h : (o.hodgeStar hkl).symm (ιMulti ℝ 1 v) = ιMulti ℝ 1 ![-o.rightAngleRotation (v 0)] := by
    rw [LinearEquiv.symm_apply_eq, hodgeStar_ιMulti_one_eq_ιMulti_rightAngleRotation, map_neg,
      rightAngleRotation_rightAngleRotation, neg_neg, ← hv]
  rw [valuedFormHodgeStar_apply, h, continuousAlternatingMapLinearEquiv_apply_ιMulti]
  -- `α` is linear in its single argument, so it changes sign with it.
  have hneg : ![-o.rightAngleRotation (v 0)] =
      Function.update (o.rightAngleRotation ∘ v) 0 (-(o.rightAngleRotation ∘ v) 0) := by
    ext i
    fin_cases i
    simp
  rw [hneg, ← ContinuousAlternatingMap.coe_toAlternatingMap, AlternatingMap.map_update_neg,
    Function.update_eq_self]

end Orientation
