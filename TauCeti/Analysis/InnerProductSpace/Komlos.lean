/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The diagonal Komlós lemma in Hilbert spaces

A bounded sequence in a Hilbert space has forward convex combinations that converge in norm
(`TauCeti.exists_tendsto_mem_convexHull_image_Ici`). This file proves that countably many bounded
sequences, possibly in different Hilbert spaces, have convergent forward convex combinations *with
the same weights*: there are probability vectors `η n : StdSimplex ℝ ℕ`, with `η n` vanishing below
`n`, such that `∑ m, η n m • x i m` converges as `n → ∞` for every `i`.

A common choice of weights is what allows convexity arguments to be carried out simultaneously for
all the truncations of a sequence of random variables, which is how the Komlós lemma in `L¹` is
deduced from the Hilbert space `L²`.

The usual proof extracts weights for one sequence after the other and takes a diagonal. Here the
sequences are rescaled and combined into a single bounded sequence of the Hilbert sum
`lp E 2` of the spaces, to which the one-sequence statement applies.

## Main result

* `TauCeti.komlos_convex_weights_diagonal`: the diagonal Komlós lemma.

## References

* J. Komlós, *A generalization of a problem of Steinhaus*, Acta Math. Acad. Sci. Hungar. 18
  (1967), 217–229.
* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.
-/

public section

open Convexity Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- **Diagonal Komlós lemma in Hilbert spaces.** For countably many bounded sequences
`x i : ℕ → E i` in real Hilbert spaces, there is one sequence `η` of forward convex weights, `η n`
vanishing below `n`, such that `∑ m, η n m • x i m` converges as `n → ∞` for every `i`. -/
theorem komlos_convex_weights_diagonal {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {x : ∀ i, ℕ → E i} (hx : ∀ i, Bornology.IsBounded (range (x i))) :
    ∃ η : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ m < n, (η n).weights m = 0) ∧
      ∀ i, ∃ y, Tendsto (fun n ↦ (η n).weights.sum fun m c ↦ c • x i m) atTop (𝓝 y) := by
  -- positive factors `a i` such that `∑ i, ‖a i • x i m‖ ^ 2` is bounded uniformly in `m`
  obtain ⟨ε, hε, t, hεt, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ι
  choose C hC_pos hC using fun i ↦ (hx i).exists_pos_norm_le
  let a : ι → ℝ := fun i ↦ √(ε i) / C i
  have ha (i : ι) : a i ≠ 0 := by have := hε i; have := hC_pos i; positivity
  have ha_sum (m : ℕ) (s : Finset ι) :
      ∑ i ∈ s, ‖a i • x i m‖ ^ (2 : ℝ≥0∞).toReal ≤ t := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (sum_le_hasSum s (fun i _ ↦ (ε i).coe_nonneg) (NNReal.hasSum_coe.2 hεt))
    have h : ‖a i • x i m‖ ≤ √(ε i) := by
      rw [norm_smul, Real.norm_of_nonneg (by have := hC_pos i; positivity)]
      calc √(ε i) / C i * ‖x i m‖ ≤ √(ε i) / C i * C i := by
            gcongr
            exacts [div_nonneg (Real.sqrt_nonneg _) (hC_pos i).le, hC i _ (mem_range_self m)]
        _ = √(ε i) := div_mul_cancel₀ _ (hC_pos i).ne'
    simpa using (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 h
  -- the rescaled sequences form one bounded sequence `X` of the Hilbert sum `lp E 2`
  let X : ℕ → lp E 2 := fun m ↦ ⟨fun i ↦ a i • x i m, memℓp_gen' (ha_sum m)⟩
  have hX_apply (m : ℕ) (i : ι) : X m i = a i • x i m := rfl
  have hX : Bornology.IsBounded (range X) := by
    refine isBounded_iff_forall_norm_le.2 ⟨√t, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact lp.norm_le_of_forall_sum_le (by simp) (Real.sqrt_nonneg _) fun s ↦
      (ha_sum m s).trans (by simp)
  obtain ⟨v, w, hw, hwv⟩ := exists_tendsto_mem_convexHull_image_Ici hX
  choose η hη hηw using fun n ↦ mem_convexHull_image_iff_exists_stdSimplex.1 (hw n)
  refine ⟨η, fun n m hm ↦ of_not_not fun h ↦ (hη n m h).not_gt hm, fun i ↦ ⟨(a i)⁻¹ • v i, ?_⟩⟩
  -- evaluate at the coordinate `i` and undo the rescaling
  refine ((((lp.evalCLM ℝ E 2 i).continuous.tendsto v).comp hwv).const_smul (a i)⁻¹).congr
    fun n ↦ ?_
  rw [Function.comp_apply, ← hηw n, map_finsuppSum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [map_smul, smul_comm, lp.evalCLM_apply, hX_apply, inv_smul_smul₀ (ha i)]

end TauCeti
