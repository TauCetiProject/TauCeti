/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Closed spans in `Lᵖ` in terms of functions

Let `v i` be a family of functions in `Lᵖ(μ)`, `1 ≤ p`. The class of a function `f` lies in the
closed span of the classes of the `v i` exactly when `f` is approximated in the `Lᵖ` seminorm by
finite linear combinations `∑ i ∈ s, c i • v i`, and the span is dense exactly when this holds for
every `f` in `Lᵖ(μ)`. These criteria translate between density theorems stated for functions and
the closed submodules of `Lᵖ(μ)`.

## Main results

* `MeasureTheory.MemLp.toLp_mem_topologicalClosure_span_range_iff`: the criterion for one function.
* `MeasureTheory.Lp.topologicalClosure_span_range_toLp_eq_top_iff`: the criterion for density.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α ι 𝕜 E : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {v : ι → α → E}

/-- The class of `f` lies in the closed span of the classes of the `v i` if and only if `f` is
within every `ε > 0` of a finite linear combination of the `v i` in the `Lᵖ` seminorm. -/
theorem MemLp.toLp_mem_topologicalClosure_span_range_iff {f : α → E} (hf : MemLp f p μ)
    (hv : ∀ i, MemLp (v i) p μ) :
    hf.toLp f ∈ (Submodule.span 𝕜 (range fun i ↦ (hv i).toLp (v i))).topologicalClosure ↔
      ∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → 𝕜,
        eLpNorm (fun x ↦ f x - ∑ i ∈ s, c i • v i x) p μ < ENNReal.ofReal ε := by
  have hdist (s : Finset ι) (c : ι → 𝕜) (ε : ℝ) :
      dist (hf.toLp f) (∑ i ∈ s, c i • (hv i).toLp (v i)) < ε ↔
        eLpNorm (fun x ↦ f x - ∑ i ∈ s, c i • v i x) p μ < ENNReal.ofReal ε := by
    have hsum := memLp_finsetSum s fun i _ ↦ (hv i).const_smul (c i)
    have h : ∑ i ∈ s, c i • (hv i).toLp (v i) = hsum.toLp _ :=
      (Finset.sum_congr rfl fun i _ ↦ (MemLp.toLp_const_smul (c i) (hv i)).symm).trans
        (hsum.toLp_finsetSum fun i ↦ (hv i).const_smul (c i)).symm
    rw [h, ← edist_lt_ofReal, Lp.edist_toLp_toLp]
    simp only [Pi.sub_def, Pi.smul_apply]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  refine forall₂_congr fun ε _ ↦ ⟨?_, fun ⟨s, c, h⟩ ↦ ⟨_, Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (c i) (Submodule.subset_span (mem_range_self i)), (hdist s c ε).2 h⟩⟩
  rintro ⟨_, hg, h⟩
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
  exact ⟨c.support, c, (hdist _ _ ε).1 h⟩

/-- The span of the classes of the `v i` is dense in `Lᵖ(μ)` if and only if every function in
`Lᵖ(μ)` is within every `ε > 0` of a finite linear combination of the `v i` in the `Lᵖ`
seminorm. -/
theorem Lp.topologicalClosure_span_range_toLp_eq_top_iff (hv : ∀ i, MemLp (v i) p μ) :
    (Submodule.span 𝕜 (range fun i ↦ (hv i).toLp (v i))).topologicalClosure = ⊤ ↔
      ∀ f : α → E, MemLp f p μ → ∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → 𝕜,
        eLpNorm (fun x ↦ f x - ∑ i ∈ s, c i • v i x) p μ < ENNReal.ofReal ε := by
  refine ⟨fun h f hf ↦ (hf.toLp_mem_topologicalClosure_span_range_iff (𝕜 := 𝕜) hv).1
    (h ▸ Submodule.mem_top), fun h ↦ Submodule.eq_top_iff'.2 fun f ↦ ?_⟩
  rw [← Lp.toLp_coeFn f (Lp.memLp f), MemLp.toLp_mem_topologicalClosure_span_range_iff]
  exact h f (Lp.memLp f)

end MeasureTheory
