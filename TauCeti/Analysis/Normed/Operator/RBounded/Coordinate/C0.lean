/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Coordinate.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Coordinate functionals on c₀

For a discrete index type `ι`, the space `C₀(ι, 𝕜)` is the supremum-norm space of scalar
families vanishing at infinity. The second-moment family bound of its weighted coordinate
functionals is the extended Euclidean norm of the weights, for uniform signs or phases.
In particular the bound is finite exactly when the weights are square summable, and all
unweighted coordinate functionals on an infinite index set form an unbounded family. For every
centered law with finite second moment, such as a Gaussian law, the extended Euclidean norm of the
weights is still an upper bound, on any topological index space.

Restriction to finitely many coordinates and extension by zero are contractions, so the finite
families have the bounds of the coordinate functionals on finite supremum spaces. Taking the
supremum over finite subsets includes arbitrary repetitions in tests and requires no countability
assumption on the index type.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6.b, pp. 237–240.
* S. Kwapień, M. Veraar and L. Weis, *R-boundedness versus γ-boundedness*, Ark. Mat. 54 (2016),
  125–145.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set ZeroAtInftyContinuousMap
open scoped ENNReal ZeroAtInfty

namespace TauCeti.RBounded

variable {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]

omit [DiscreteTopology ι] in
/-- Finite weighted point evaluations on functions vanishing at infinity satisfy the Euclidean
upper bound for every centered coefficient law with finite second moment. Repetitions are
allowed. -/
theorem familyBound_image_smul_evalCLM_le (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (s : Finset ι) (c : ι → 𝕜) :
    familyBound ν 2 2 ((fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) '' (s : Set ι)) ≤
      ENNReal.ofReal ‖WithLp.toLp 2 (fun i : s ↦ c i)‖ := by
  let R : C₀(ι, 𝕜) →L[𝕜] (s → 𝕜) := ContinuousLinearMap.pi fun i ↦ evalCLM (β := 𝕜) 𝕜 (i : ι)
  have hR : ‖R‖ₑ ≤ 1 := R.opENorm_le_bound fun x ↦ by
    rw [one_mul, eNorm_le_iff_norm_le, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    exact fun i ↦ by simpa [R] using norm_coe_le_norm x (i : ι)
  calc
    _ ≤ familyBound ν 2 2 ((fun T ↦ T ∘L R) '' range fun i : s ↦
        c i • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : s ↦ 𝕜) i) := by
      refine familyBound_mono ?_
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, by ext x; simp [R]⟩
    _ ≤ _ := (familyBound_image_comp_right_le R).trans (mul_le_mul' hR le_rfl)
    _ ≤ _ := by simpa using familyBound_range_smul_proj_le hν h0 (fun i : s ↦ c i)

/-- For a unit law, the weighted coordinate functionals on c₀ indexed by a finite set `s` of
coordinates have second-moment family bound equal to the Euclidean norm of the weights on `s`. -/
theorem familyBound_image_smul_evalCLM (hu : IsUnitLaw ν) (s : Finset ι) (c : ι → 𝕜) :
    familyBound ν 2 2 ((fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) '' (s : Set ι)) =
      ENNReal.ofReal ‖WithLp.toLp 2 (fun i : s ↦ c i)‖ := by
  refine (familyBound_image_smul_evalCLM_le (hu.memLp_id 2) hu.integral_id s c).antisymm ?_
  let E : (s → 𝕜) →ₗᵢ[𝕜] C₀(ι, 𝕜) :=
    (extendZeroₗᵢ 𝕜 (isOpen_discrete (s : Set ι)).isOpenEmbedding_subtypeVal).comp
      (equivFunOnFintype 𝕜 𝕜).symm.toLinearIsometry
  have hE : ‖E.toContinuousLinearMap‖ₑ ≤ 1 :=
    E.toContinuousLinearMap.opENorm_le_bound fun x ↦ by simp
  rw [← familyBound_range_smul_proj hu (fun i : s ↦ c i)]
  calc
    _ ≤ familyBound ν 2 2 ((fun T ↦ T ∘L E.toContinuousLinearMap) ''
        ((fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) '' (s : Set ι))) := by
      refine familyBound_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨i, i.property, rfl⟩, by ext x; simp [E]⟩
    _ ≤ _ := (familyBound_image_comp_right_le _).trans (mul_le_mul' hE le_rfl)
    _ = _ := one_mul _

/-- The supremum of the Euclidean norms of the finite restrictions of a scalar family is its
extended Euclidean norm. -/
private theorem iSup_ofReal_norm_toLp_restrict {κ : Type*} (c : κ → 𝕜) :
    ⨆ s : Finset κ, ENNReal.ofReal ‖WithLp.toLp 2 (fun i : s ↦ c i)‖ =
      (∑' i, ‖c i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos (by norm_num)]
  congr 1
  funext s
  rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact Finset.sum_coe_sort s (fun i ↦ ‖c i‖ₑ ^ 2)

/-- The bound of an arbitrary weighted coordinate family on c₀ is the supremum of the
Euclidean norms of its finite weight restrictions. -/
theorem familyBound_range_smul_evalCLM_eq_iSup (hu : IsUnitLaw ν) (c : ι → 𝕜) :
    familyBound ν 2 2 (range fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) =
      ⨆ s : Finset ι, ENNReal.ofReal ‖WithLp.toLp 2 (fun i : s ↦ c i)‖ := by
  simp_rw [familyBound_range_eq_iSup_finset, familyBound_image_smul_evalCLM hu]

omit [DiscreteTopology ι] in
/-- Weighted point evaluations on functions vanishing at infinity satisfy the extended Euclidean
upper bound for every centered coefficient law with finite second moment, on any topological
index space. The bound may be infinite. -/
theorem familyBound_range_smul_evalCLM_le (hν : MemLp id 2 ν) (h0 : ∫ z, z ∂ν = 0)
    (c : ι → 𝕜) :
    familyBound ν 2 2 (range fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) ≤
      (∑' i, ‖c i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [familyBound_range_eq_iSup_finset, ← iSup_ofReal_norm_toLp_restrict]
  exact iSup_mono fun s ↦ familyBound_image_smul_evalCLM_le hν h0 s c

/-- The exact extended Euclidean formula for the unit-law bound of weighted coordinate
functionals on c₀. It includes infinite bounds and arbitrary discrete index types. -/
theorem familyBound_range_smul_evalCLM (hu : IsUnitLaw ν) (c : ι → 𝕜) :
    familyBound ν 2 2 (range fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) =
      (∑' i, ‖c i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [familyBound_range_smul_evalCLM_eq_iSup hu, iSup_ofReal_norm_toLp_restrict]

/-- Weighted coordinate functionals on c₀ have finite unit-law bound exactly when their
weights are square summable. -/
theorem familyBound_range_smul_evalCLM_lt_top_iff (hu : IsUnitLaw ν) (c : ι → 𝕜) :
    familyBound ν 2 2 (range fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) < ∞ ↔
      Summable (fun i ↦ ‖c i‖ ^ 2) := by
  rw [familyBound_range_smul_evalCLM hu, lt_top_iff_ne_top,
    ne_eq, ENNReal.rpow_eq_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  simp_rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  rw [← ne_eq, ENNReal.tsum_coe_ne_top_iff_summable_coe]
  simp_rw [NNReal.coe_pow, coe_nnNorm]

/-- An infinite unweighted coordinate family on c₀ is not R-bounded. This applies to both
uniform real signs and uniform complex phases. -/
theorem familyBound_range_evalCLM [Infinite ι] (hu : IsUnitLaw ν) :
    familyBound ν 2 2 (range (evalCLM (β := 𝕜) 𝕜 : ι → C₀(ι, 𝕜) →L[𝕜] 𝕜)) = ∞ := by
  have h := familyBound_range_smul_evalCLM hu (fun _ : ι ↦ (1 : 𝕜))
  simpa only [one_smul, eNorm_one, one_pow,
    ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
    ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h

end TauCeti.RBounded
