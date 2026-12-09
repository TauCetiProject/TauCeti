/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

/-!
# Finite families in Hilbert C⋆-modules

For a family `E i` of Hilbert C⋆-modules over `A`, a finite set `s` of indices and two families
of vectors `x i, y i : E i`, the finite sums of inner products satisfy the Cauchy–Schwarz
inequality
`‖∑ i ∈ s, ⟪x i, y i⟫_A‖ ≤ √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ * √‖∑ i ∈ s, ⟪y i, y i⟫_A‖`
and the triangle inequality
`√‖∑ i ∈ s, ⟪x i + y i, x i + y i⟫_A‖ ≤ √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ + √‖∑ i ∈ s, ⟪y i, y i⟫_A‖`.
These are the Cauchy–Schwarz and triangle inequalities of Mathlib's finite orthogonal sum
`C⋆ᵐᵒᵈ(A, Π i : s, E i)`, read off for families indexed by an arbitrary type and restricted to
a finite set. They are the estimates behind infinite orthogonal sums of Hilbert C⋆-modules, whose
elements are controlled through their finite partial sums.

## Main declarations

* `CStarModule.norm_sum_inner_le`: the Cauchy–Schwarz inequality for finite families.
* `CStarModule.sqrt_norm_sum_inner_add_self_le`: the triangle inequality for finite families.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open scoped InnerProductSpace WithCStarModule

namespace CStarModule

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, Norm (E i)] [∀ i, CStarModule A (E i)]

/-- The Cauchy–Schwarz inequality for finite families in Hilbert C⋆-modules:
`‖∑ i ∈ s, ⟪x i, y i⟫_A‖ ≤ √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ * √‖∑ i ∈ s, ⟪y i, y i⟫_A‖`. -/
theorem norm_sum_inner_le (s : Finset ι) (x y : ∀ i, E i) :
    ‖∑ i ∈ s, ⟪x i, y i⟫_A‖ ≤
      √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ * √‖∑ i ∈ s, ⟪y i, y i⟫_A‖ := by
  let _ (i : ι) : NormedAddCommGroup (E i) := normedAddCommGroup A
  have h := norm_inner_le (A := A) C⋆ᵐᵒᵈ(A, Π i : s, E i)
    (x := (WithCStarModule.equiv A _).symm fun i ↦ x i)
    (y := (WithCStarModule.equiv A _).symm fun i ↦ y i)
  simpa only [WithCStarModule.pi_inner, WithCStarModule.pi_norm,
    WithCStarModule.equiv_symm_pi_apply, Finset.sum_coe_sort s fun i ↦ ⟪x i, y i⟫_A,
    Finset.sum_coe_sort s fun i ↦ ⟪x i, x i⟫_A, Finset.sum_coe_sort s fun i ↦ ⟪y i, y i⟫_A]
    using h

/-- The triangle inequality for finite families in Hilbert C⋆-modules:
`√‖∑ i ∈ s, ⟪x i + y i, x i + y i⟫_A‖ ≤ √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ + √‖∑ i ∈ s, ⟪y i, y i⟫_A‖`. -/
theorem sqrt_norm_sum_inner_add_self_le (s : Finset ι) (x y : ∀ i, E i) :
    √‖∑ i ∈ s, ⟪x i + y i, x i + y i⟫_A‖ ≤
      √‖∑ i ∈ s, ⟪x i, x i⟫_A‖ + √‖∑ i ∈ s, ⟪y i, y i⟫_A‖ := by
  let _ (i : ι) : NormedAddCommGroup (E i) := normedAddCommGroup A
  have h := norm_add_le ((WithCStarModule.equiv A (Π i : s, E i)).symm fun i ↦ x i)
    ((WithCStarModule.equiv A (Π i : s, E i)).symm fun i ↦ y i)
  simpa only [WithCStarModule.pi_norm, WithCStarModule.add_apply,
    WithCStarModule.equiv_symm_pi_apply, Finset.sum_coe_sort s fun i ↦ ⟪x i, x i⟫_A,
    Finset.sum_coe_sort s fun i ↦ ⟪y i, y i⟫_A,
    Finset.sum_coe_sort s fun i ↦ ⟪x i + y i, x i + y i⟫_A] using h

end CStarModule
