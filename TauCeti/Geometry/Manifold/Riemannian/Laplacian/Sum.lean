/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The Laplace–Beltrami operator of a finite sum

The Laplace–Beltrami operator commutes with finite sums of functions which are `C²` at the point.
This is the finite form of `TauCeti.Manifold.laplaceBeltrami_add_of_contMDiffAt`.

## Main results

* `TauCeti.Manifold.laplaceBeltrami_fun_sum_of_contMDiffAt`: the Laplacian of a finite sum at a
  point where every summand is `C²`.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The Laplace–Beltrami operator of a finite sum of functions which are `C²` at a point. -/
theorem laplaceBeltrami_fun_sum_of_contMDiffAt {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (f i) x) :
    laplaceBeltrami I (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, laplaceBeltrami I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (f i) x := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ∑ i ∈ s, f i y) x := contMDiffAt_finsetSum hs
    simp only [Finset.sum_insert ha]
    rw [← ih hs, ← laplaceBeltrami_add_of_contMDiffAt I (hf a (Finset.mem_insert_self a s)) hsum]
    rfl

end TauCeti.Manifold
