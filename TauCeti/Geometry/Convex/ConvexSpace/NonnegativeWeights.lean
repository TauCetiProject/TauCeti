/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.NNReal

/-!
# Normalizing and scaling nonnegative simplex weights

Normalize a nonnegative vector of nonzero total to a point of the real standard simplex.
Conversely, scaling the simplex by a nonnegative height gives a quotient map onto the orthant
when the finite vertex type is nonempty.
-/

public section

open Topology

namespace Convexity.StdSimplex

/-- Scaling simplex weights by a nonnegative height is a quotient map onto the orthant. -/
theorem isQuotientMap_mul_toNNReal_weights {ι : Type*} [Finite ι] [Nonempty ι] :
    IsQuotientMap (fun wr : StdSimplex ℝ ι × NNReal ↦
      fun i ↦ wr.2 * Real.toNNReal (wr.1.weights i)) := by
  classical
  let := Fintype.ofFinite ι
  let g : StdSimplex ℝ ι × NNReal → (ι → NNReal) :=
    fun wr i ↦ wr.2 * Real.toNNReal (wr.1.weights i)
  have hg_cont : Continuous g := continuous_pi fun i ↦ continuous_snd.mul
    (continuous_real_toNNReal.comp ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst))
  have hg_surj : Function.Surjective g := fun v ↦ by
    by_cases hs : ∑ i, v i = 0
    · refine ⟨(StdSimplex.single (Classical.choice ‹Nonempty ι›), 0), ?_⟩
      ext i
      have hv0 : v i = 0 := (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_univ i)
      simp [g, hv0]
    · have hsum : ∑ i, (v i : ℝ) ≠ 0 := by exact_mod_cast hs
      let p := StdSimplex.normalize (fun i ↦ (v i : ℝ)) (fun _ ↦ NNReal.coe_nonneg _) hsum
      refine ⟨(p, ∑ i, v i), ?_⟩
      funext i
      apply NNReal.eq
      dsimp only [g]
      rw [NNReal.coe_mul, NNReal.coe_sum, Real.coe_toNNReal _ (p.nonneg i)]
      simp only [p, weights_normalize, mul_div_cancel₀ _ hsum]
  have hcomp : (fun v : ι → NNReal ↦ ∑ i, v i) ∘ g = Prod.snd := by
    funext ⟨w, r⟩
    have hw (i : ι) : Real.toNNReal (w.weights i) = w.toNNReal.weights i := by
      rw [← w.coe_weights_toNNReal i, Real.toNNReal_coe]
    simp only [Function.comp_apply, g, hw]
    rw [← Finset.mul_sum, w.toNNReal.total_of_fintype, mul_one]
  have hproper : IsProperMap ((fun v : ι → NNReal ↦ ∑ i, v i) ∘ g) := by
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace
  have hg_proper : IsProperMap g := isProperMap_of_comp_of_t2 hg_cont
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i) hproper
  exact hg_proper.isClosedMap.isQuotientMap hg_cont hg_surj

end Convexity.StdSimplex
