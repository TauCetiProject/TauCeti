/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn
import Mathlib.Algebra.BigOperators.Field

/-!
# The bottom of a cubical cylinder as a retract of a horn inclusion

The bottom inclusion `{0} × Iⁿ → I × Iⁿ` is a retract of the inclusion of the horn
at zero into the `(n + 1)`-simplex. This reduces cube homotopy lifting to a single
horn lifting problem in the Kan-to-Serre comparison. The minimum non-apex weight
recovers the rescaled time coordinate and vanishes on the whole horn.

## References

* M. Hovey, *Model Categories*, pp. 79–80, for the identification of the simplex
  and horn with a cylinder and its bottom face. Here explicit retracts suffice.
-/

public section

noncomputable section

open unitInterval

namespace Convexity.StdSimplex

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- The minimum non-apex weight as a time in the unit interval. -/
def hornReturnTime (a : ι) : C(StdSimplex ℝ ι, I) where
  toFun x := ⟨hornDepth a x, hornDepth_nonneg a x, by
    obtain ⟨i, hi⟩ := exists_ne a
    exact (hornDepth_le a x hi).trans (x.weights_apply_le_one i)⟩
  continuous_toFun := (continuous_hornDepth a).subtype_mk _

/-- The real value of the return time is the horn depth. -/
@[simp]
lemma coe_hornReturnTime (a : ι) (x : StdSimplex ℝ ι) :
    (hornReturnTime a x : ℝ) = hornDepth a x := (rfl)

/-- The return time is zero precisely on the horn. -/
@[simp]
lemma hornReturnTime_eq_zero_iff {a : ι} {x : StdSimplex ℝ ι} :
    hornReturnTime a x = 0 ↔ x ∈ horn a :=
  Subtype.ext_iff.trans hornDepth_eq_zero_iff

variable {n : ℕ}

private def cylinderCoord (z : I × (Fin n → I)) : Fin (n + 1) → ℝ :=
  Fin.cases (z.1 : ℝ) fun i ↦ 1 + (z.2 i : ℝ)

private lemma cylinderCoord_bounds (z : I × (Fin n → I)) (i : Fin (n + 1)) :
    (z.1 : ℝ) ≤ cylinderCoord z i ∧ cylinderCoord z i ≤ 2 := by
  induction i using Fin.cases with
  | zero =>
    simp only [cylinderCoord, Fin.cases_zero]
    exact ⟨le_rfl, z.1.property.2.trans (by norm_num)⟩
  | succ j =>
    simp only [cylinderCoord, Fin.cases_succ]
    exact ⟨z.1.property.2.trans (le_add_of_nonneg_right (z.2 j).property.1),
      by linarith [(z.2 j).property.2]⟩

private lemma continuous_cylinderCoord (i : Fin (n + 1)) :
    Continuous (fun z : I × (Fin n → I) ↦ cylinderCoord z i) := by
  induction i using Fin.cases with
  | zero => exact continuous_subtypeVal.comp continuous_fst
  | succ i =>
    exact continuous_const.add
      (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))

private def cylinderWeights (z : I × (Fin n → I)) (i : Fin (n + 1)) : ℝ :=
  cylinderCoord z i / (2 * (n + 1 : ℝ))

private lemma cylinderWeights_sum_le (z : I × (Fin n → I)) :
    ∑ i, cylinderWeights z i ≤ 1 := by
  unfold cylinderWeights
  rw [← Finset.sum_div]
  apply div_le_one_of_le₀ _ (by positivity)
  have he := Finset.sum_le_card_nsmul Finset.univ (cylinderCoord z) 2
    (fun i _ ↦ (cylinderCoord_bounds z i).2)
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_comm] using he

/-- An inclusion of the cylinder over the `n`-cube into the `(n + 1)`-simplex. -/
def cylinderInclusion (n : ℕ) : C(I × (Fin n → I), StdSimplex ℝ (Fin (n + 2))) := by
  let w (z : I × (Fin n → I)) : Fin (n + 2) → ℝ :=
    Fin.cases (1 - ∑ i, cylinderWeights z i) (cylinderWeights z)
  refine ⟨fun z ↦ ⟨Finsupp.equivFunOnFinite.symm (w z), ?_, ?_⟩, ?_⟩
  · intro j
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    induction j using Fin.cases with
    | zero => exact sub_nonneg.mpr (cylinderWeights_sum_le z)
    | succ i =>
      exact div_nonneg (z.1.property.1.trans (cylinderCoord_bounds z i).1) (by positivity)
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Fin.sum_univ_succ]
    simp [w]
  · have hc (i : Fin (n + 1)) :
        Continuous fun z : I × (Fin n → I) ↦ cylinderWeights z i :=
      (continuous_cylinderCoord i).div_const _
    rw [(isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    induction i using Fin.cases with
    | zero => exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦ hc i)
    | succ i => exact hc i

/-- The apex receives the mass left over after rescaling the cylinder coordinates. -/
@[simp]
lemma cylinderInclusion_weights_zero (z : I × (Fin n → I)) :
    (cylinderInclusion n z).weights 0 =
      1 - ((z.1 : ℝ) / (2 * (n + 1 : ℝ)) +
        ∑ i, (1 + (z.2 i : ℝ)) / (2 * (n + 1 : ℝ))) := by
  simp only [cylinderInclusion, ContinuousMap.coe_mk, Finsupp.equivFunOnFinite_symm_apply_apply,
    Fin.cases_zero, Fin.sum_univ_succ, cylinderWeights, cylinderCoord, Fin.cases_succ]

/-- The other weights record the time followed by the shifted spatial coordinates. -/
@[simp]
lemma cylinderInclusion_weights_succ (z : I × (Fin n → I)) (i : Fin (n + 1)) :
    (cylinderInclusion n z).weights i.succ =
      Fin.cases (motive := fun _ ↦ ℝ) (z.1 : ℝ) (fun j ↦ 1 + (z.2 j : ℝ)) i / (2 * (n + 1 : ℝ)) :=
  (rfl)

/-- The minimum non-apex weight on the cylinder is the rescaled time coordinate. -/
theorem hornDepth_cylinderInclusion (z : I × (Fin n → I)) :
    hornDepth 0 (cylinderInclusion n z) = (z.1 : ℝ) / (2 * (n + 1 : ℝ)) := by
  apply le_antisymm
  · exact (hornDepth_le _ _ (Fin.succ_ne_zero (0 : Fin (n + 1)))).trans_eq
      (cylinderInclusion_weights_succ z 0)
  · rw [hornDepth_def, Finset.le_inf'_iff]
    intro i hi
    induction i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      rw [cylinderInclusion_weights_succ]
      exact div_le_div_of_nonneg_right (cylinderCoord_bounds z i).1 (by positivity)

/-- The cylinder inclusion sends its bottom face into the horn at zero. -/
theorem cylinderInclusion_zero_mem_horn (x : Fin n → I) :
    cylinderInclusion n (0, x) ∈ horn 0 := by
  rw [← hornDepth_eq_zero_iff, hornDepth_cylinderInclusion]
  exact zero_div _

/-- Retract the simplex onto the cylinder by using the horn depth as time and
projecting the remaining coordinates to the unit interval. -/
def cylinderRetraction (n : ℕ) : C(StdSimplex ℝ (Fin (n + 2)), I × (Fin n → I)) where
  toFun x :=
    (Set.projIcc 0 1 zero_le_one (hornDepth 0 x * (2 * (n + 1 : ℝ))),
      fun i ↦ Set.projIcc 0 1 zero_le_one (x.weights i.succ.succ * (2 * (n + 1 : ℝ)) - 1))
  continuous_toFun := by
    refine Continuous.prodMk (continuous_projIcc.comp
      ((continuous_hornDepth 0).mul continuous_const)) (continuous_pi fun i ↦ ?_)
    exact continuous_projIcc.comp
      (((continuous_weights_apply ℝ i.succ.succ).mul continuous_const).sub continuous_const)

/-- The time of a retracted point is its rescaled horn depth, clipped to the interval. -/
@[simp]
lemma cylinderRetraction_fst (x : StdSimplex ℝ (Fin (n + 2))) :
    (cylinderRetraction n x).1 = Set.projIcc 0 1 zero_le_one
      (hornDepth 0 x * (2 * (n + 1 : ℝ))) := (rfl)

/-- Spatial coordinates undo the shift and rescaling before projection to the interval. -/
@[simp]
lemma cylinderRetraction_snd_apply (x : StdSimplex ℝ (Fin (n + 2))) (i : Fin n) :
    (cylinderRetraction n x).2 i = Set.projIcc 0 1 zero_le_one
      (x.weights i.succ.succ * (2 * (n + 1 : ℝ)) - 1) := (rfl)

/-- The cylinder is a retract of the simplex. -/
@[simp]
theorem cylinderRetraction_cylinderInclusion (z : I × (Fin n → I)) :
    cylinderRetraction n (cylinderInclusion n z) = z := by
  have hn : (2 * (n + 1 : ℝ)) ≠ 0 := by positivity
  apply Prod.ext
  · simp only [cylinderRetraction_fst, hornDepth_cylinderInclusion,
      div_mul_cancel₀ _ hn, Set.projIcc_val]
  · funext i
    simp only [cylinderRetraction_snd_apply, cylinderInclusion_weights_succ,
      Fin.cases_succ, div_mul_cancel₀ _ hn,
      add_sub_cancel_left, Set.projIcc_val]

/-- Every point of the horn retracts to the bottom of the cylinder. -/
theorem cylinderRetraction_fst_of_mem_horn {x : StdSimplex ℝ (Fin (n + 2))}
    (hx : x ∈ horn 0) : (cylinderRetraction n x).1 = 0 := by
  simp only [cylinderRetraction_fst, hornDepth_eq_zero_iff.mpr hx, zero_mul]
  exact Set.projIcc_val _ (0 : I)

end Convexity.StdSimplex
