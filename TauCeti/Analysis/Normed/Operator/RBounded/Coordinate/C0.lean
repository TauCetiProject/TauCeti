/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Coordinate
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero
import TauCeti.Probability.RandomSums.Norm.Map
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Coordinate functionals on c₀

For a discrete index type `ι`, the space `C₀(ι, 𝕜)` is the supremum-norm space of scalar
families vanishing at infinity. The second-moment family bound of its weighted coordinate
functionals is the extended Euclidean norm of the weights, for uniform signs or phases.
In particular the bound is finite exactly when the weights are square summable, and all
unweighted coordinate functionals on an infinite index set form an unbounded family.

Finite coordinate restrictions are contractions, and the coordinate vectors give the sharp
lower bound. Taking the supremum over finite subsets includes arbitrary repetitions in tests
and requires no countability assumption on the index type.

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
  classical
  let R : C₀(ι, 𝕜) →ₗ[𝕜] (s → 𝕜) := LinearMap.pi fun i ↦ (evalCLM (β := 𝕜) 𝕜 (i : ι)).toLinearMap
  have hR (x : C₀(ι, 𝕜)) : ‖R x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i ↦ ?_
    simpa only [R, LinearMap.pi_apply, ContinuousLinearMap.coe_coe, evalCLM_apply] using
      norm_coe_le_norm x i
  have hB := familyBound_range_smul_proj_le hν h0 (fun i : s ↦ c i)
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose σ hσ hTσ using hT
  let τ : Fin k → s := fun j ↦ ⟨σ j, hσ j⟩
  have h := lawNorm_le_familyBound_mul (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB)
    (T := fun j ↦ c (τ j) • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : s ↦ 𝕜) (τ j))
    (fun j ↦ mem_range_self (τ j)) (hν.lawNorm_ne_top (fun j ↦ R (x j)))
  have hout : (fun j ↦ (c (τ j) • ContinuousLinearMap.proj (R := 𝕜)
      (φ := fun _ : s ↦ 𝕜) (τ j)) (R (x j))) = fun j ↦ T j (x j) := by
    ext j
    simp [R, τ, ← hTσ j, evalCLM_apply]
  rw [hout] at h
  exact h.trans (mul_le_mul' hB (by simpa using R.lawNorm_comp_le (ν := ν) (s := 2) hR x))

/-- The weighted coordinate functionals on any finite subset of c₀ have unit-law bound equal
to the Euclidean norm of their weights. -/
theorem familyBound_image_smul_evalCLM (hu : IsUnitLaw ν) (s : Finset ι) (c : ι → 𝕜) :
    familyBound ν 2 2 ((fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) '' (s : Set ι)) =
      ENNReal.ofReal ‖WithLp.toLp 2 (fun i : s ↦ c i)‖ := by
  classical
  have hB := familyBound_image_smul_evalCLM_le (hu.memLp_id 2) hu.integral_id s c
  refine hB.antisymm ?_
  have hC := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  let E : (s → 𝕜) →ₗᵢ[𝕜] C₀(ι, 𝕜) :=
    (extendZeroₗᵢ 𝕜 (isOpen_discrete (s : Set ι)).isOpenEmbedding_subtypeVal).comp
      (equivFunOnFintype 𝕜 𝕜).symm.toLinearIsometry
  have hE (x : s → 𝕜) (i : s) : E x i = x i := by simp [E]
  rw [← familyBound_range_smul_proj hu (fun i : s ↦ c i)]
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  choose σ hσ using hT
  have hmem (j) : c (σ j) • evalCLM (β := 𝕜) 𝕜 (σ j : ι) ∈
      (fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) '' (s : Set ι) := ⟨σ j, (σ j).property, rfl⟩
  have h := lawNorm_le_familyBound_mul hC hmem
    ((hu.memLp_id 2).lawNorm_ne_top (fun j ↦ E (x j)))
  rw [E.lawNorm_comp] at h
  have hout : (fun j ↦ (c (σ j) • evalCLM (β := 𝕜) 𝕜 (σ j : ι)) (E (x j))) =
      fun j ↦ T j (x j) := by
    ext j
    simp [← hσ j, hE, evalCLM_apply]
  rwa [hout] at h

/-- The bound of an arbitrary weighted coordinate family on c₀ is the supremum of the
Euclidean norms of its finite weight restrictions. -/
theorem familyBound_range_smul_evalCLM_eq_iSup (hu : IsUnitLaw ν) (c : ι → 𝕜) :
    familyBound ν 2 2 (range fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) =
      ⨆ s : Finset ι, ENNReal.ofReal ‖WithLp.toLp 2 (fun i : s ↦ c i)‖ := by
  classical
  refine le_antisymm ?_ (iSup_le fun s ↦ ?_)
  · rw [familyBound_def]
    refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
    choose σ hσ using hT
    let s : Finset ι := Finset.univ.image σ
    have hTs (j) : T j ∈ (fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) '' (s : Set ι) :=
      ⟨σ j, Finset.mem_image_of_mem σ (Finset.mem_univ j), hσ j⟩
    exact (div_le_familyBound hTs x).trans ((familyBound_image_smul_evalCLM hu s c).le.trans
      (le_iSup (fun s : Finset ι ↦ ENNReal.ofReal ‖WithLp.toLp 2 (fun i : s ↦ c i)‖) s))
  · rw [← familyBound_image_smul_evalCLM hu s c]
    exact familyBound_mono (image_subset_range _ _)

/-- The exact extended Euclidean formula for the unit-law bound of weighted coordinate
functionals on c₀. It includes infinite bounds and arbitrary discrete index types. -/
theorem familyBound_range_smul_evalCLM (hu : IsUnitLaw ν) (c : ι → 𝕜) :
    familyBound ν 2 2 (range fun i ↦ c i • evalCLM (β := 𝕜) 𝕜 i) =
      (∑' i, ‖c i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [familyBound_range_smul_evalCLM_eq_iSup hu, tsum_eq_iSup_sum,
    ENNReal.iSup_rpow_of_pos (by norm_num)]
  congr 1
  funext s
  rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact Finset.sum_coe_sort s (fun i ↦ ‖c i‖ₑ ^ 2)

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
