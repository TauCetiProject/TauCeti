/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Ideals and the span of a basis over a smaller ring

Let `S` be an algebra over a commutative semiring `R`, and let `b` be a basis of an `S`-module `M`
with `R`-span `L`. For an ideal `I` of `R`, the submodule `I L` consists of the vectors whose
coordinates with respect to `b` lie in the image of `I`. For `I = R` and a torsion-free algebra over
a domain this is Mathlib's `Module.Basis.mem_span_iff_repr_mem`.

In the other direction, when `S` itself has an `R`-basis `ω`, an `R`-submodule of `S` is (the
restriction of scalars of) an ideal of `S` as soon as it is stable under multiplication by the
finitely many basis vectors `ω i`. This is how a lattice in the ring of integers of a number field,
given by a matrix in an integral basis, is recognised as an ideal.

## Main results

* `Module.Basis.mem_smul_span_iff_repr_mem`: membership in `I L` is read off the coordinates.
* `Module.Basis.exists_ideal_restrictScalars_eq_iff`: an `R`-submodule of `S` is an ideal if and
  only if it is stable under multiplication by each vector of an `R`-basis of `S`.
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
    rw [← Finsupp.linearCombination_apply, ← Finsupp.linearCombination_mapRange_algebraMap (A := S),
      b.repr_linearCombination, Finsupp.mapRange_apply]
  · intro hm
    rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨a, ha, hai⟩ := hm i
    simpa only [← hai, algebraMap_smul] using
      Submodule.smul_mem_smul ha (Submodule.subset_span (Set.mem_range_self i))

end Module.Basis

namespace Module.Basis

/-- **Ideals among submodules over a smaller ring.** Let `ω` be an `R`-basis of an `R`-algebra `S`.
An `R`-submodule `N` of `S` is the restriction of scalars of an ideal of `S` if and only if it is
stable under left multiplication by every basis vector `ω i`. -/
theorem exists_ideal_restrictScalars_eq_iff {ι R S : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] (ω : Basis ι R S) {N : Submodule R S} :
    (∃ I : Ideal S, I.restrictScalars R = N) ↔ ∀ i, ∀ x ∈ N, ω i * x ∈ N := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨I, rfl⟩ i x hx
    exact I.mul_mem_left (ω i) hx
  -- Every element of `S` is an `R`-combination of the `ω i`, so `N` is stable under all of `S`.
  have hmul (r : S) {x : S} (hx : x ∈ N) : r * x ∈ N := by
    induction ω.mem_span r using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i x hx
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact N.add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact N.smul_mem c hy
  exact ⟨{ N.toAddSubmonoid with smul_mem' := fun r x hx ↦ hmul r hx }, rfl⟩

end Module.Basis
