/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Ideal multiples of the span of a basis over a smaller ring

Let `S` be an algebra over a commutative semiring `R`, and let `b` be a basis of an `S`-module `M`
with `R`-span `L`. For an ideal `I` of `R`, the submodule `I L` consists of the vectors whose
coordinates with respect to `b` lie in the image of `I`. For `I = R` and a torsion-free algebra over
a domain this is Mathlib's `Module.Basis.mem_span_iff_repr_mem`.

## Main results

* `Module.Basis.mem_smul_span_iff_repr_mem`: membership in `I L` is read off the coordinates.
-/

public section

namespace Module.Basis

variable {ι R S M : Type*} [CommSemiring R] [Semiring S] [AddCommMonoid M] [Algebra R S]
  [Module S M] [Module R M] [IsScalarTower R S M] (b : Basis ι S M)

/-- Let `b` be an `S`-basis of `M` and `I` an ideal of `R`. Then `m : M` lies in `I` times the
`R`-span of `b` if and only if all coordinates of `m` with respect to `b` lie in the image of
`I`. -/
theorem mem_smul_span_iff_repr_mem (I : Ideal R) (m : M) :
    m ∈ I • Submodule.span R (Set.range b) ↔ ∀ i, b.repr m i ∈ algebraMap R S '' I := by
  constructor
  · intro hm i
    obtain ⟨a, ha, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I b m).mp hm
    refine ⟨a i, ha i, ?_⟩
    have hsum : (a.sum fun i c => c • b i) =
        Finsupp.linearCombination S b (a.mapRange (algebraMap R S) (map_zero _)) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index fun i => by rw [zero_smul]]
      simp only [algebraMap_smul]
    rw [hsum, b.repr_linearCombination, Finsupp.mapRange_apply]
  · intro hm
    rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨a, ha, hai⟩ := hm i
    simpa only [← hai, algebraMap_smul] using
      Submodule.smul_mem_smul ha (Submodule.subset_span (Set.mem_range_self i))

end Module.Basis
