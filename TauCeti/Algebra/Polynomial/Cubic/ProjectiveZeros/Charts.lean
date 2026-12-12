/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros.Basic
import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Affine roots and the point at infinity of a binary cubic

The rational projective zeros of a nonzero binary cubic consist of the distinct roots of its
dehomogenization, together with the point at infinity exactly when its leading coefficient
vanishes. This description gives a finite set of at most three points over any field, including
finite fields and fields of characteristic two or three. The zero form is excluded from the
finite-root description: it vanishes on the whole projective line.

These are the rational points in the support of the zero divisor used to describe splitting
types of binary cubics. Multiplicities are not counted by `Cubic.projectiveZeros`.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. **193** (2013), 439–499, §4.
-/

public section

open scoped LinearAlgebra.Projectivization
open OnePoint

namespace Cubic

variable {K : Type*} [Field K] (P : Cubic K)

section
variable [DecidableEq K]

/-- A finite point of the projective line is a zero of the binary cubic exactly when its
affine coordinate is a root of the dehomogenization. This includes the zero form.
Use this lemma explicitly: `simp` first expands the projective-line equivalence. -/
theorem coe_mem_projectiveZeros_iff (t : K) :
    OnePoint.equivProjectivization K (t : OnePoint K) ∈ P.projectiveZeros ↔
      P.toPoly.eval t = 0 := by
  simp [toPoly]

/-- The point at infinity is a zero precisely when the leading binary coefficient vanishes.
Use this lemma explicitly: `simp` first expands the projective-line equivalence. -/
theorem infinity_mem_projectiveZeros_iff :
    OnePoint.equivProjectivization K ∞ ∈ P.projectiveZeros ↔ P.a = 0 := by
  simp [homogenize_toPoly]

/-- For a nonzero binary cubic, its projective zero set in affine coordinates is the root set
and, when the leading coefficient vanishes, the additional point at infinity. -/
theorem preimage_projectiveZeros (hP : P ≠ 0) :
    OnePoint.equivProjectivization K ⁻¹' P.projectiveZeros =
      ((↑) : K → OnePoint K) '' P.toPoly.rootSet K ∪
        if P.a = 0 then {∞} else ∅ := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    rw [Set.mem_preimage, infinity_mem_projectiveZeros_iff]
    split_ifs <;> simp_all
  | coe t =>
    have hp : P.toPoly ≠ 0 := mt P.toPoly_eq_zero_iff.mp hP
    rw [Set.mem_preimage, coe_mem_projectiveZeros_iff]
    by_cases ha : P.a = 0 <;> simp [ha, Polynomial.mem_rootSet_of_ne hp]

end

/-- The projective zeros of a nonzero binary cubic form a finite set over any field. -/
theorem finite_projectiveZeros (hP : P ≠ 0) : P.projectiveZeros.Finite := by
  classical
  have h : (OnePoint.equivProjectivization K ⁻¹' P.projectiveZeros).Finite := by
    rw [preimage_projectiveZeros P hP]
    refine (P.toPoly.rootSet_finite K).image _ |>.union ?_
    split_ifs <;> simp
  exact h.of_preimage (OnePoint.equivProjectivization K).surjective

/-- Count the distinct rational projective zeros, retaining the point at infinity when the
affine polynomial has degree less than three. -/
theorem ncard_projectiveZeros [Decidable (P.a = 0)] (hP : P ≠ 0) :
    P.projectiveZeros.ncard = (P.toPoly.rootSet K).ncard + if P.a = 0 then 1 else 0 := by
  classical
  rw [← Set.ncard_preimage_of_injective_subset_range
    (OnePoint.equivProjectivization K).injective (by simp),
    preimage_projectiveZeros P hP]
  have hf := (P.toPoly.rootSet_finite K).image ((↑) : K → OnePoint K)
  by_cases ha : P.a = 0 <;>
    simp [ha, Set.union_singleton,
      Set.ncard_insert_of_notMem OnePoint.infty_notMem_image_coe hf,
      Set.ncard_image_of_injective _ OnePoint.coe_injective]

/-- A nonzero binary cubic has at most three distinct rational projective zeros, even when
the leading coefficient vanishes. -/
theorem ncard_projectiveZeros_le_three (hP : P ≠ 0) : P.projectiveZeros.ncard ≤ 3 := by
  classical
  rw [ncard_projectiveZeros P hP]
  have hroots := P.toPoly.ncard_rootSet_le K
  by_cases ha : P.a = 0
  · simp only [ha, ↓reduceIte]
    have hdeg := P.natDegree_of_a_eq_zero ha
    omega
  · simp only [ha, ↓reduceIte, add_zero]
    exact hroots.trans (P.natDegree_of_a_ne_zero ha).le

end Cubic
