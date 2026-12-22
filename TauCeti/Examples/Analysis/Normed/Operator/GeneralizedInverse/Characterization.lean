/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Characterization
public import TauCeti.Analysis.Normed.Lp.Finsupp
public import TauCeti.Examples.Analysis.Normed.Lp.Diagonal.HarmonicDiagonal

/-!
# Checks of the characterizations of operators with a generalized inverse

Two operators test the hypotheses of `ContinuousLinearMap.hasGeneralizedInverse_iff` and of the
injective case `ContinuousLinearMap.hasGeneralizedInverse_and_injective_iff`.

* **Injectivity is not enough.** The diagonal map `j = diag(1/(n + 1))` of `ℓ²(ℕ, 𝕜)`
  (`TauCeti.Examples.HarmonicDiagonal.j`) is injective with dense range. Its range is not
  closed, so it has no generalized inverse and no continuous left inverse
  (`TauCeti.Examples.HarmonicDiagonal.not_hasGeneralizedInverse_j`,
  `TauCeti.Examples.HarmonicDiagonal.not_hasLeftInverse_j`).
* **Strictness is needed without completeness.** On the finitely supported sequences, the
  identity from the `ℓ¹` norm to the sup norm (`TauCeti.Examples.GeneralizedInverse.toSup`) is a
  continuous bijection, so its kernel and range are closed complemented. It has no generalized
  inverse, since its inverse is unbounded, so it is not a strict map
  (`TauCeti.Examples.GeneralizedInverse.not_isStrictMap_toSup`).

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), §2.1.
-/

public section

noncomputable section

open Function Topology
open scoped ENNReal lp

namespace TauCeti.Examples.HarmonicDiagonal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `j` has no generalized inverse, although it is injective (`injective_j`). -/
theorem not_hasGeneralizedInverse_j : ¬ (j 𝕜).HasGeneralizedInverse :=
  fun h ↦ not_isClosed_range_j h.closedComplemented_range.isClosed

end TauCeti.Examples.HarmonicDiagonal

namespace TauCeti.Examples.GeneralizedInverse

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- The identity of the finitely supported sequences, from the `ℓ¹` norm to the sup norm. -/
def toSup : lp.finiteSupport 𝕜 ℕ 𝕜 1 →L[𝕜] lp.finiteSupport 𝕜 ℕ 𝕜 ∞ :=
  LinearMap.mkContinuous
    { toFun u :=
        have hu : (⇑(u : ℓ^1(ℕ, 𝕜))).HasFiniteSupport := lp.mem_finiteSupport.mp u.property
        ⟨⟨u, hu.memℓp ∞⟩, lp.mem_finiteSupport.mpr hu⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun u ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg _)
        fun n ↦ lp.norm_apply_le_norm one_ne_zero (u : ℓ^1(ℕ, 𝕜)) n

variable {𝕜}

/-- `toSup` does not change the terms of a sequence. -/
@[simp]
theorem toSup_apply (u : lp.finiteSupport 𝕜 ℕ 𝕜 1) (n : ℕ) :
    (toSup 𝕜 u : ℓ^∞(ℕ, 𝕜)) n = (u : ℓ^1(ℕ, 𝕜)) n :=
  (rfl)

/-- `toSup` is a bijection. -/
theorem bijective_toSup : Bijective (toSup 𝕜) := by
  refine ⟨fun u v huv ↦ Subtype.ext <| lp.ext <| funext fun n ↦ ?_, fun w ↦ ?_⟩
  · simpa using congr(($huv : ℓ^∞(ℕ, 𝕜)) n)
  · have hw : (⇑(w : ℓ^∞(ℕ, 𝕜))).HasFiniteSupport := lp.mem_finiteSupport.mp w.property
    exact ⟨⟨⟨w, hw.memℓp 1⟩, lp.mem_finiteSupport.mpr hw⟩, rfl⟩

/-- `toSup` has no continuous left inverse: the indicator of `{0, …, n - 1}` has `ℓ¹` norm `n`
and sup norm `1`. -/
theorem not_hasLeftInverse_toSup : ¬ (toSup 𝕜).HasLeftInverse := by
  rintro ⟨g, hg⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖g‖
  have hfin : (fun k : ℕ ↦ if k < n then (1 : 𝕜) else 0).HasFiniteSupport :=
    (Set.finite_lt_nat n).subset fun k hk ↦ by by_contra h; simp_all
  let u : lp.finiteSupport 𝕜 ℕ 𝕜 1 := ⟨⟨_, hfin.memℓp 1⟩, lp.mem_finiteSupport.mpr hfin⟩
  have hu_apply (k : ℕ) : (u : ℓ^1(ℕ, 𝕜)) k = if k < n then 1 else 0 := rfl
  have hu : (n : ℝ) ≤ ‖u‖ := by
    have h := lp.sum_rpow_le_norm_rpow (p := 1) (by simp) (u : ℓ^1(ℕ, 𝕜)) (Finset.range n)
    have h1 (k : ℕ) (hk : k ∈ Finset.range n) : ‖(u : ℓ^1(ℕ, 𝕜)) k‖ ^ (1 : ℝ≥0∞).toReal = 1 := by
      simp [hu_apply, Finset.mem_range.mp hk]
    rw [Finset.sum_congr rfl h1] at h
    simpa using h
  have hTu : ‖toSup 𝕜 u‖ ≤ 1 := by
    rw [← Submodule.norm_coe]
    refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    rw [toSup_apply, hu_apply]
    split_ifs <;> simp
  have h := g.le_opNorm (toSup 𝕜 u)
  rw [hg] at h
  nlinarith [norm_nonneg g]

/-- `toSup` has no generalized inverse. -/
theorem not_hasGeneralizedInverse_toSup : ¬ (toSup 𝕜).HasGeneralizedInverse := fun h ↦
  not_hasLeftInverse_toSup <|
    ContinuousLinearMap.hasGeneralizedInverse_and_injective_iff.mp ⟨h, bijective_toSup.injective⟩

/-- The kernel of `toSup` is closed complemented, since it is `⊥`. -/
theorem closedComplemented_ker_toSup : (toSup 𝕜).ker.ClosedComplemented := by
  rw [LinearMap.ker_eq_bot.mpr bijective_toSup.injective]
  exact Submodule.closedComplemented_bot

/-- The range of `toSup` is closed complemented, since it is `⊤`. -/
theorem closedComplemented_range_toSup : (toSup 𝕜).range.ClosedComplemented := by
  rw [LinearMap.range_eq_top.mpr bijective_toSup.surjective]
  exact Submodule.closedComplemented_top

/-- `toSup` is not a strict map, so strictness cannot be dropped from
`ContinuousLinearMap.hasGeneralizedInverse_iff` when the spaces are not complete. -/
theorem not_isStrictMap_toSup : ¬ IsStrictMap (toSup 𝕜) := fun h ↦
  not_hasGeneralizedInverse_toSup <| ContinuousLinearMap.hasGeneralizedInverse_iff.mpr
    ⟨h, closedComplemented_ker_toSup, closedComplemented_range_toSup⟩

end TauCeti.Examples.GeneralizedInverse
