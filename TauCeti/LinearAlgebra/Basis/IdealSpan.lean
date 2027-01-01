/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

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

variable {R A ι γ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Over the base semiring, an ideal is spanned by the products of its generators with the
elements of an algebra basis. -/
theorem span_range_mul_eq_restrictScalars_idealSpan (b : Basis ι R A) (f : γ → A) :
    Submodule.span R (Set.range fun ji : γ × ι ↦ b ji.2 * f ji.1) =
      (Ideal.span (Set.range f)).restrictScalars R := by
  classical
  let S := Submodule.span R (Set.range fun ji : γ × ι ↦ b ji.2 * f ji.1)
  have hm (a : A) (j : γ) : a * f j ∈ S := by
    have hrepr : (∑ i ∈ (b.repr a).support, (b.repr a i) • b i) = a := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr a
    rw [← hrepr, Finset.sum_mul]
    refine S.sum_mem ?_
    intro i _
    rw [smul_mul_assoc]
    exact S.smul_mem _ (Submodule.subset_span ⟨(j, i), rfl⟩)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, i⟩, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))
  · intro y hy
    have hmem : y ∈ Ideal.span (Set.range f) := hy
    have h : ∀ a : A, a * y ∈ S := by
      refine Submodule.span_induction
        (p := fun z _ ↦ ∀ a : A, a * z ∈ S) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩ a
        exact hm a j
      · intro a
        simpa only [mul_zero] using S.zero_mem
      · intro y z _ _ hy hz a
        rw [mul_add]
        exact S.add_mem (hy a) (hz a)
      · intro c y _ hy a
        exact (mul_assoc a c y) ▸ hy (a * c)
    simpa only [one_mul] using h 1

end Module.Basis
