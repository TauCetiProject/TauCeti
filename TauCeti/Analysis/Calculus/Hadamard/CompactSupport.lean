/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Hadamard's lemma for compactly supported functions

A compactly supported `C^(k + 1)` function `f` on a real normed space that vanishes at a point `x`
factors as `f y = G y (y - x)` through a compactly supported `C^k` family `G` of continuous linear
maps (`HasCompactSupport.exists_contDiff_eq_apply_sub`). This is the Hadamard factorization
`ContDiff.sub_eq_hadamardFactor_apply` multiplied by a cutoff equal to one on the support of `f`
(in infinite dimension such an `f` is zero). It is the form of Hadamard's lemma that applies to
test functions: expanding `y - x` in a basis writes a test function vanishing at `x` as a sum of
test functions multiplied by affine functions vanishing at `x`.
-/

public section

noncomputable section

open Metric
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Hadamard's lemma for compactly supported functions.** A compactly supported `C^(k + 1)`
function `f` with `f x = 0` is `f y = G y (y - x)` for a compactly supported `C^k` family `G` of
continuous linear maps. -/
theorem HasCompactSupport.exists_contDiff_eq_apply_sub {k : ℕ∞} {f : E → F}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ (k + 1 : ℕ∞) f) {x : E} (hx : f x = 0) :
    ∃ G : E → E →L[ℝ] F, ContDiff ℝ k G ∧ HasCompactSupport G ∧ ∀ y, f y = G y (y - x) := by
  -- in infinite dimension a continuous compactly supported function vanishes
  rcases hc.eq_zero_or_finiteDimensional ℝ hf.continuous with rfl | hE
  · exact ⟨0, contDiff_const, .zero, fun _ ↦ rfl⟩
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall x
  let ρ : ContDiffBump x := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  have hH : ∀ y, f y = hadamardFactor f x y (y - x) := fun y ↦ by
    simpa [hx] using ContDiff.sub_eq_hadamardFactor_apply f
      (hf.of_le (by exact_mod_cast le_add_self)) x y
  refine ⟨fun y ↦ ρ y • hadamardFactor f x y,
    ρ.contDiff.smul (ContDiff.contDiff_hadamardFactor_of_succ k f hf x),
    ρ.hasCompactSupport.smul_right, fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport f
  · simp [ρ.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left _ _) (hR hy)),
      ← hH]
  · simp [← hH, image_eq_zero_of_notMem_tsupport hy]

open Set Filter Topology

/-- A compactly supported real-variable function of class `C^(k + 1)` vanishing at `a` has
a `C^k` linear factorization whose quotient is supported in the original support. -/
theorem HasCompactSupport.exists_contDiff_eq_sub_smul {k : ℕ∞} {f : ℝ → F}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ (k + 1 : ℕ∞) f) {a : ℝ} (ha : f a = 0) :
    ∃ g : ℝ → F, ContDiff ℝ k g ∧ tsupport g ⊆ tsupport f ∧ ∀ r, f r = (r - a) • g r := by
  obtain ⟨G, hG, -, he⟩ := hc.exists_contDiff_eq_apply_sub hf ha
  let g (r : ℝ) := G r 1
  have hg : ContDiff ℝ k g := hG.clm_apply contDiff_const
  have h (r : ℝ) : f r = (r - a) • g r := by
    simpa [g] using (he r).trans (show G r (r - a) = (r - a) • G r 1 by
      simpa using (G r).map_smul (r - a) (1 : ℝ))
  refine ⟨g, hg, closure_minimal ?_ (isClosed_tsupport f), h⟩
  intro r hr
  by_contra hn
  have hu := hg.continuous.isOpen_support.inter (isClosed_tsupport f).isOpen_compl
  have he : ∀ᶠ x in 𝓝[>] r, x ∈ Function.support g ∩ (tsupport f)ᶜ :=
    mem_nhdsWithin_of_mem_nhds (hu.mem_nhds ⟨hr, hn⟩)
  have hne : ∀ᶠ x in 𝓝[>] r, x ≠ a := by
    by_cases e : r = a
    · subst a
      filter_upwards [self_mem_nhdsWithin] with x hx using (mem_Ioi.mp hx).ne'
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e)
  obtain ⟨x, ⟨hx, hx'⟩, hxa⟩ := (he.and hne).exists
  apply hx'
  apply subset_tsupport
  rw [Function.mem_support, h]
  exact smul_ne_zero (sub_ne_zero.mpr hxa) hx
