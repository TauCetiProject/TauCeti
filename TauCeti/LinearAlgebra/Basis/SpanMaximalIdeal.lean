/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# A basis is independent modulo the maximal ideal of a local subring

Let `O` be a local ring with maximal ideal `𝔪`, `K` a nontrivial `O`-algebra, and `b` a `K`-basis of
`V`. The members of `b` are independent modulo `𝔪` times their `O`-span: a combination of them with
coefficients in `O` lies in `𝔪 • span O (range b)` only if all coefficients lie in `𝔪`. No
injectivity of `O → K` is needed, since the kernel lies in `𝔪`.

## Main result

* `Module.Basis.mem_maximalIdeal_of_sum_mem_smul_span_range`: the independence.
-/

public section

open IsLocalRing

namespace Module.Basis

variable {ι O K V : Type*} [CommRing K] [Nontrivial K] [AddCommGroup V] [Module K V] [CommRing O]
  [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]

/-- A combination of members of a `K`-basis with coefficients in `O` lies in `𝔪` times the `O`-span
of the basis only if all its coefficients lie in `𝔪`. -/
theorem mem_maximalIdeal_of_sum_mem_smul_span_range (b : Basis ι K V) (c : ι →₀ O)
    (hc : (c.sum fun i a => a • b i) ∈ maximalIdeal O • Submodule.span O (Set.range b)) (i : ι) :
    c i ∈ maximalIdeal O := by
  obtain ⟨a, ha, hac⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (maximalIdeal O) b _).mp hc
  have hac' : a.mapRange (algebraMap O K) (map_zero _) =
      c.mapRange (algebraMap O K) (map_zero _) := b.linearIndependent <| by
    rw [Finsupp.linearCombination_mapRange_algebraMap,
      Finsupp.linearCombination_mapRange_algebraMap, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, hac]
  have hker : a i - c i ∈ RingHom.ker (algebraMap O K) := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    simpa using DFunLike.congr_fun hac' i
  simpa using sub_mem (ha i) (le_maximalIdeal (RingHom.ker_ne_top _) hker)

end Module.Basis
