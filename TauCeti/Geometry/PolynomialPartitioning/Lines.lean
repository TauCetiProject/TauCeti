/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.MvPolynomial.SignSets
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.RingTheory.MvPolynomial.Line.Restriction
import TauCeti.Topology.Algebra.MvPolynomial.SignSets

/-!
# Lines against the sign classes of a family of polynomials

A line meets at most `∑ j, deg (f j) + 1` sign classes of a finite family of real polynomials `f j`
(`MvPolynomial.encard_setOf_line_inter_signClass_nonempty_le`). In the polynomial partitioning
method the sign classes are the cells, so a line meets few of them. The counts for the
partitioning zero set, of the points in which a line meets it and of the lines that it contains, are
`MvPolynomial.encard_line_inter_zeroSet_le` and `MvPolynomial.card_lines_le_totalDegree` in
`TauCeti.RingTheory.MvPolynomial.Bezout.LineIntersection`. Together these three counts control the
incidences of points with lines.

## Implementation notes

A line is an affine subspace `ℓ` whose direction has dimension `1`, of any real affine space `P`,
and a polynomial is evaluated at a point of `P` through an affine map `φ : P →ᵃ[ℝ] (σ → ℝ)`, the
coordinates of the point. So the statement applies to lines of `σ → ℝ`, with `φ` the identity, and
to lines of `EuclideanSpace ℝ σ`, with `φ` the map to the coordinate function.

## References

* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517, Lemma 2.1, for the points in which a line meets a zero set, from which the count follows.
-/

public section

open Module Set

namespace MvPolynomial

variable {V P σ ι : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] [Fintype ι]

/-- A line meets at most `∑ j, deg (f j) + 1` sign classes of a finite family `f` of real
polynomials. The line is a line `ℓ` of a real affine space with coordinates `φ`. A line that is
contained in the zero set of a member of the family meets no sign class. -/
theorem encard_setOf_line_inter_signClass_nonempty_le (φ : P →ᵃ[ℝ] (σ → ℝ))
    {ℓ : AffineSubspace ℝ P} (hℓ : finrank ℝ ℓ.direction = 1) (f : ι → MvPolynomial σ ℝ) :
    {ε | ((ℓ : Set P) ∩ φ ⁻¹' signClass f ε).Nonempty}.encard ≤
      (∑ j, (f j).totalDegree + 1 : ℕ) := by
  classical
  obtain ⟨p, v, -, rfl⟩ := AffineSubspace.exists_eq_mk'_span_singleton hℓ
  choose g hgdeg hg using fun j => exists_polynomial_eval_eq_eval_line φ p v (f j)
  by_cases h0 : ∀ j, g j ≠ 0
  · -- The parameters at which some `f j` vanishes are the roots of the polynomials `g j`.
    have hγ : Continuous fun t : ℝ => φ (t • v +ᵥ p) := by
      simp only [AffineMap.map_vadd, map_smul, vadd_eq_add]
      fun_prop
    have key := encard_setOf_exists_mem_signClass_le ordConnected_univ hγ.continuousOn f
      (Finset.univ.biUnion fun j => (g j).roots.toFinset) fun t _ j ht =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
          Multiset.mem_toFinset.2 ((Polynomial.mem_roots (h0 j)).2 ((hg j t).trans ht))⟩
    refine (encard_le_encard ?_).trans (key.trans (Nat.cast_le.2 (Nat.add_le_add_right ?_ 1)))
    · rintro ε ⟨q, hq, hqε⟩
      obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hq
      exact ⟨t, mem_univ t, hqε⟩
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (g j)).trans (hgdeg j)))
  · push Not at h0
    obtain ⟨j, hj⟩ := h0
    suffices h :
        {ε | ((AffineSubspace.mk' p (ℝ ∙ v) : Set P) ∩ φ ⁻¹' signClass f ε).Nonempty} = ∅ by
      simp [h]
    refine eq_empty_of_forall_notMem fun ε ⟨q, hq, hqε⟩ => ?_
    obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hq
    exact Set.disjoint_left.1 (disjoint_signClass_zeroSet f ε j) hqε
      (mem_zeroSet.2 ((hg j t).symm.trans (by rw [hj, Polynomial.eval_zero])))

end MvPolynomial
