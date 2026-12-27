/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Schwartz space is complete

For real normed spaces `E` and `F` with `F` complete, the Schwartz space `𝓢(E, F)` is complete
(`SchwartzMap.instCompleteSpace`). Mathlib provides that it is locally convex and first countable,
so it is a Fréchet space, and the open mapping, closed graph and Banach–Steinhaus theorems apply to
it.

The derivatives of every order of a Cauchy sequence of Schwartz functions are uniformly Cauchy on
all of `E`, so they converge uniformly to the derivatives of one smooth function, and the weighted
estimates of the differences pass to the limit. No finite-dimensionality of `E` is needed.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 7.4 (a).
-/

public section

open Filter Set Topology
open scoped ContDiff SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivatives of a sequence of Schwartz functions that is Cauchy for every seminorm converge
pointwise to those of a smooth map. -/
private theorem exists_contDiff_tendsto_iteratedFDeriv [CompleteSpace F] {u : ℕ → 𝓢(E, F)}
    (hu : ∀ i : ℕ × ℕ, ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ l ≥ N,
      schwartzSeminormFamily ℝ E F i (u j - u l) < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ (k : ℕ) (x : E),
      Tendsto (fun j ↦ iteratedFDeriv ℝ k (u j) x) atTop (𝓝 (iteratedFDeriv ℝ k g x)) := by
  have hc (k : ℕ) : UniformCauchySeqOn (fun j ↦ iteratedFDeriv ℝ k (u j)) atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hu (0, k) ε hε
    refine ⟨N, fun i hi j hj x _ ↦ lt_of_le_of_lt ?_ (hN i hi j hj)⟩
    rw [dist_eq_norm, ← iteratedFDeriv_sub_apply ((u i).contDiffAt k) ((u j).contDiffAt k),
      ← FunLike.coe_sub]
    exact norm_iteratedFDeriv_le_seminorm ℝ (u i - u j) k x
  choose G hG using fun (k : ℕ) (x : E) ↦
    cauchySeq_tendsto_of_complete ((hc k).cauchy_map (mem_univ x))
  obtain ⟨g, hg, hgG⟩ := isOpen_univ.exists_smooth_of_locallyUniform_jet_limits
    (fun j ↦ ⇑(u j)) (fun j ↦ ((u j).smooth ⊤).contDiffOn) G fun k ↦
      ((hc k).tendstoUniformlyOn_of_tendsto fun x _ ↦ hG k x).tendstoLocallyUniformlyOn
  exact ⟨g, contDiffOn_univ.1 hg, fun k x ↦ hgG k (mem_univ x) ▸ hG k x⟩

/-- **Schwartz space is complete.** For a complete `F`, the Schwartz functions `𝓢(E, F)` form a
complete space, hence a Fréchet space. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace 𝓢(E, F) := by
  refine (schwartz_withSeminorms ℝ E F).completeSpace_iff.2 fun u hu ↦ ?_
  obtain ⟨g, hg, hlim⟩ := exists_contDiff_tendsto_iteratedFDeriv hu
  have hgk (k : ℕ) (x : E) : ContDiffAt ℝ k g x := (contDiff_infty.1 hg k).contDiffAt
  -- The estimates of the differences `u i - u j` pass to the limit `i → ∞`.
  have key (k l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ j ≥ N, ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ l g x - iteratedFDeriv ℝ l (u j) x‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hu (k, l) ε hε
    refine ⟨N, fun j hj x ↦ le_of_tendsto (((hlim l x).sub_const _).norm.const_mul _)
      (eventually_atTop.2 ⟨N, fun i hi ↦ ?_⟩)⟩
    rw [← iteratedFDeriv_sub_apply ((u i).contDiffAt l) ((u j).contDiffAt l), ← FunLike.coe_sub]
    exact (le_seminorm ℝ k l (u i - u j) x).trans (hN i hi j hj).le
  let v : 𝓢(E, F) := ⟨g, hg, fun k l ↦ by
    obtain ⟨N, hN⟩ := key k l one_pos
    refine ⟨1 + SchwartzMap.seminorm ℝ k l (u N), fun x ↦ ?_⟩
    refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (iteratedFDeriv ℝ l (u N) x))
      (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hN N le_rfl x) (le_seminorm ℝ k l (u N) x)⟩
  refine ⟨v, ((schwartz_withSeminorms ℝ E F).tendsto_nhds _ _).2 fun ⟨k, l⟩ ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := key k l (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [map_sub_rev]
  refine (seminorm_le_bound ℝ k l (v - u j) (half_pos hε).le fun x ↦ ?_).trans_lt
    (half_lt_self hε)
  have hv : ⇑v = g := rfl
  rw [FunLike.coe_sub, hv, iteratedFDeriv_sub_apply (hgk l x) ((u j).contDiffAt l)]
  exact hN j hj x

end SchwartzMap
