/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.BasePointFree

/-!
# Separation of places and local parameters by linear systems

Let `D` be a divisor of a function field with exact constants. If
`deg D ≥ 2g + deg Q`, a section of `L(D)` can vanish at `Q` without vanishing at any
specified distinct place `P`. Vanishing here is measured relative to the local frame of
`D`: the section has order strictly greater than `-D(Q)`, and nonvanishing at `P` means
order exactly `-D(P)`. If `deg D ≥ 2g + deg P`, there are two sections whose ratio is a
uniformizer at `P`, with the denominator nonvanishing in the local frame.

These are the point and tangent separation properties used to embed a regular curve by
a complete linear system. The weighted bounds allow places of arbitrary residue degree
over arbitrary exact constant fields. Over algebraically closed constants all places
have degree one. In genus at least two the tricanonical divisor `3W` satisfies both bounds,
in every characteristic, with no condition on Weierstrass gaps. The last two theorems give
the corresponding sections of `L(3W)`. They concern sections and orders; constructing the
associated morphism to projective space requires the scheme interpretation of the linear
system.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary IV.3.2.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  Section 2, first lemma (the tricanonical model).
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- A high-degree complete linear system separates distinct places: there is a nonzero
section attaining the allowed pole order at `P` and vanishing in the local frame at `Q`.
Only the degree of `Q` enters the bound; neither place has to be rational. -/
theorem exists_mem_ord_eq_and_lt_ord_of_ne (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} {P Q : Place k F}
    (hPQ : P ≠ Q) (hD : 2 * (genus k F : ℤ) + Q.degree ≤ degree D) :
    ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ P.ord f = -D.coeff P ∧ -D.coeff Q < Q.ord f := by
  have hfree : IsBasePointFree (D - WeilDivisor.ofPoint Q) :=
    isBasePointFree_of_two_mul_genus_le hF hex (by
      rw [degree_sub, degree_ofPoint]
      omega)
  obtain ⟨f, hf, hf0, hfP⟩ := (isBasePointFree_iff_forall_exists_ord_eq hF).mp hfree P
  refine ⟨f, riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg Q)) hf,
    hf0, ?_, ?_⟩
  · simpa [hPQ] using hfP
  · have hfQ := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf Q
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hfQ
    omega

/-- A high-degree complete linear system separates the tangent direction at a place:
two nonzero sections have ratio of order one, and the denominator attains the allowed
pole order. The bound uses the full residue degree of the place. -/
theorem exists_mem_ord_eq_and_ord_div_eq_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (P : Place k F)
    (hD : 2 * (genus k F : ℤ) + P.degree ≤ degree D) :
    ∃ f ∈ riemannRochSpace D, ∃ s ∈ riemannRochSpace D,
      f ≠ 0 ∧ s ≠ 0 ∧ P.ord s = -D.coeff P ∧ P.ord (f / s) = 1 := by
  have hfree : IsBasePointFree (D - WeilDivisor.ofPoint P) :=
    isBasePointFree_of_two_mul_genus_le hF hex (by
      rw [degree_sub, degree_ofPoint]
      omega)
  have hfreeD : IsBasePointFree D := isBasePointFree_of_two_mul_genus_le hF hex
    (by have := P.one_le_degree_of_isFunctionField hF; omega)
  obtain ⟨f, hf, hf0, hfP⟩ := (isBasePointFree_iff_forall_exists_ord_eq hF).mp hfree P
  obtain ⟨s, hs, hs0, hsP⟩ := (isBasePointFree_iff_forall_exists_ord_eq hF).mp hfreeD P
  refine ⟨f, riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg P)) hf,
    s, hs, hf0, hs0, hsP, ?_⟩
  rw [P.ord_div hf0 hs0, hsP]
  simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hfP
  omega

/-- Over algebraically closed constants, the tricanonical linear system in genus at least
two separates distinct places, in every characteristic. Its section vanishes at `Q` and
is nonvanishing at `P`, relative to the local frames of `3W`. -/
theorem IsRiemannRochDivisor.exists_mem_three_nsmul_ord_eq_and_lt_ord_of_ne
    [IsAlgClosed k] (hF : IsFunctionField k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hg : 2 ≤ genus k F)
    {P Q : Place k F} (hPQ : P ≠ Q) :
    ∃ f ∈ riemannRochSpace (3 • W), f ≠ 0 ∧
      P.ord f = -(3 • W).coeff P ∧ -(3 • W).coeff Q < Q.ord f := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hdeg := hW.degree_eq hF hex
  apply exists_mem_ord_eq_and_lt_ord_of_ne hF hex hPQ
  rw [map_nsmul, nsmul_eq_mul, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
  omega

/-- Over algebraically closed constants, a ratio of tricanonical sections gives a local
parameter at every place of a genus-at-least-two function field. The denominator does not
vanish in the local frame, so this is tangent separation by the complete linear system. -/
theorem IsRiemannRochDivisor.exists_mem_three_nsmul_ord_eq_and_ord_div_eq_one
    [IsAlgClosed k] (hF : IsFunctionField k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) (hg : 2 ≤ genus k F) (P : Place k F) :
    ∃ f ∈ riemannRochSpace (3 • W), ∃ s ∈ riemannRochSpace (3 • W),
      f ≠ 0 ∧ s ≠ 0 ∧ P.ord s = -(3 • W).coeff P ∧ P.ord (f / s) = 1 := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hdeg := hW.degree_eq hF hex
  apply exists_mem_ord_eq_and_ord_div_eq_one hF hex P
  rw [map_nsmul, nsmul_eq_mul, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
  omega

end Divisor

end TauCeti
