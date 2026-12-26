/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Approximation

/-!
# Orthonormal approximation by simple functions

Every finite orthonormal family in `L²(μ; E)` admits arbitrarily close simple-function
approximants that remain exactly orthonormal. The measure is arbitrary, and `E` can be a
real or complex inner product space. In particular this applies to scalar orthonormal systems,
allowing estimates for simple orthonormal systems to pass to arbitrary finite systems.

The result combines density of simple functions with orthonormal approximation in a dense
linear subspace. This is the simple-system approximation used in Hytönen–van Neerven–Veraar–Weis,
*Analysis in Banach Spaces II*, §7.1, pp. 69–71.
-/

public section

open MeasureTheory

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module
  Lp.simpleFunc.isBoundedSMul Lp.simpleFunc.normedSpace

variable {α 𝕜 E ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Finite ι]

/-- Approximate a finite orthonormal family in `L²` by square-integrable simple functions
whose `L²` classes are exactly orthonormal. No finiteness assumption on the measure is needed. -/
theorem Orthonormal.exists_simpleFunc_norm_sub_lt {e : ι → Lp E 2 μ}
    (he : Orthonormal 𝕜 e) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ι → SimpleFunc α E, ∃ hf : ∀ i, MemLp (f i) 2 μ,
      Orthonormal 𝕜 (fun i ↦ (hf i).toLp (f i)) ∧
        ∀ i, ‖(hf i).toLp (f i) - e i‖ < ε := by
  let T := Lp.simpleFunc.coeToLp α E 𝕜 (p := 2) (μ := μ)
  have hT : Dense (T.range : Set (Lp E 2 μ)) := by
    exact Lp.simpleFunc.denseRange (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨g, hg, hgT, hgε⟩ := he.exists_orthonormal_mem_submodule_norm_sub_lt hT hε
  choose s hs using hgT
  have hrep (i) : (Lp.simpleFunc.memLp (s i)).toLp
      (Lp.simpleFunc.toSimpleFunc (s i)) = g i := by
    rw [← Lp.simpleFunc.toLp_eq_toLp, Lp.simpleFunc.toLp_toSimpleFunc]
    -- The map `T` is the inclusion of simple-function classes into `L²`.
    exact hs i
  refine ⟨fun i ↦ Lp.simpleFunc.toSimpleFunc (s i), fun i ↦ Lp.simpleFunc.memLp (s i), ?_, ?_⟩
  · simpa only [hrep] using hg
  · simpa only [hrep] using hgε
