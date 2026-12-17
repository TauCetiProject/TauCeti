/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Local upper bounds of extended-real convex functions in finite dimension

Let `E` be a finite-dimensional real normed space and `f : E → EReal` a function with convex real
epigraph and effective domain `D = {x | f x ≠ ⊤}`. Then `f` is bounded above by a real number near
every interior point of `D`: a small simplex around the point lies in `D`, and by convexity `f` is
at most the largest of its values at the vertices there. No hypothesis on the value `⊥` is needed.

## Main results

* `Convex.exists_eventually_le_real_of_mem_interior`: in finite dimension a convex function is
  bounded above by a real number near every interior point of its domain.
-/

public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → EReal} {x : E}

/-- **Convex functions are locally bounded above in finite dimension.** A function `f : E → EReal`
with convex real epigraph on a finite-dimensional real normed space is bounded above by a real
number near every interior point of its effective domain. No hypothesis on the value `⊥` is
needed. -/
theorem Convex.exists_eventually_le_real_of_mem_interior
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hx : x ∈ interior {x | f x ≠ ⊤}) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ M := by
  -- A simplex `convexHull ℝ (range b)` around `x` lies in the domain.
  obtain ⟨b, hxb, hbD⟩ :=
    exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.1 hx)
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f (b i)).toReal
  refine ⟨M, mem_of_superset (mem_interior_iff_mem_nhds.1 hxb) (convexHull_min ?_ ?_)⟩
  · -- `f` is at most `M` at the vertices,
    rintro _ ⟨i, rfl⟩
    exact (EReal.le_coe_toReal (hbD (subset_convexHull ℝ _ ⟨i, rfl⟩))).trans
      (EReal.coe_le_coe_iff.2 (Finset.le_sup' (fun i ↦ (f (b i)).toReal) (Finset.mem_univ i)))
  · -- and the sublevel set `{y | f y ≤ M}` is convex.
    intro y₁ h₁ y₂ h₂ a c ha hc hac
    simpa [← add_mul, hac] using hf (x := (y₁, M)) (y := (y₂, M)) h₁ h₂ ha hc hac
