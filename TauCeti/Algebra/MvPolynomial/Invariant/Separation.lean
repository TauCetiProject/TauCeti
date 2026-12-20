/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.UnipotentCharacter
public import TauCeti.Algebra.MvPolynomial.SeparatingDeterminant
public import TauCeti.Algebra.MvPolynomial.FiniteEquations

/-!
# Polynomial separation for an algebraic unipotent subgroup

A polynomial whose right translates are scalar multiples of itself is
invariant under the subgroup because its character is trivial. Translate
the polynomial on the left to distinguish two different cosets. A finite
family of invariant polynomials suffices for all pairs of points.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti MvPolynomial Set

namespace TauCeti

variable {G ι K : Type*} [Field K] [CharZero K] [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix.GeneralLinearGroup ι K} {U : Subgroup G}
  (hU : IsAlgebraicSet (matrixCoordinates ρ) (U : Set G))
  (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1))

include hU hn

/-- Separate a point from an algebraic unipotent subgroup. The polynomial
equals one at the identity, vanishes at the point and is invariant under
right multiplication by the subgroup. -/
theorem exists_separating_invariant_polynomial {g : G} (hg : g ∉ U) :
    ∃ p : MvPolynomial (ι × ι) K,
      eval (matrixCoordinates ρ 1) p = 1 ∧ eval (matrixCoordinates ρ g) p = 0 ∧
      ∀ x : G, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p = eval (matrixCoordinates ρ x) p := by
  obtain ⟨p, h1, hg', hp⟩ := exists_separating_semiInvariant hU hg
  refine ⟨p, h1, hg', fun x u hu ↦ ?_⟩
  rw [hp _ _ hu, eval_eq_one_of_unipotent_character hn h1 (fun z _ ↦ hp z) hu, mul_one]

/-- Separate two cosets by a polynomial invariant under right translation
by the subgroup. -/
theorem exists_separating_invariant_polynomial_of_inv_mul_notMem
    {x y : G} (hxy : x⁻¹ * y ∉ U) :
    ∃ p : MvPolynomial (ι × ι) K,
      eval (matrixCoordinates ρ x) p = 1 ∧ eval (matrixCoordinates ρ y) p = 0 ∧
      ∀ z : G, ∀ u ∈ U, eval (matrixCoordinates ρ (z * u)) p = eval (matrixCoordinates ρ z) p := by
  obtain ⟨p, h1, h0, hp⟩ := exists_separating_invariant_polynomial hU hn hxy
  obtain ⟨q, hq⟩ := exists_polynomial_translate ρ p x⁻¹ 1
  simp only [mul_one] at hq
  exact ⟨q, by rw [hq, inv_mul_cancel, h1], by rw [hq, h0],
    fun z u hu ↦ by rw [hq, hq, ← mul_assoc, hp _ _ hu]⟩

/-- A finite family of invariant polynomials distinguishes all cosets
of the algebraic unipotent subgroup. -/
theorem exists_finite_separating_invariant_polynomials :
    ∃ s : Finset (MvPolynomial (ι × ι) K),
      (∀ p ∈ s, ∀ x : G, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p =
        eval (matrixCoordinates ρ x) p) ∧
      ∀ x y : G, (∀ p ∈ s, eval (matrixCoordinates ρ x) p =
        eval (matrixCoordinates ρ y) p) ↔ x⁻¹ * y ∈ U := by
  classical
  let A := {p : MvPolynomial (ι × ι) K | ∀ x : G, ∀ u ∈ U,
    eval (matrixCoordinates ρ (x * u)) p = eval (matrixCoordinates ρ x) p}
  obtain ⟨s, hs⟩ := exists_finite_separating_subfamily (Subtype.val : A → _)
  refine ⟨s.image Subtype.val, ?_, fun x y ↦ ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  constructor
  · intro he
    have he' := (hs (matrixCoordinates ρ x) (matrixCoordinates ρ y)).mp
      (fun q hq ↦ he _ (Finset.mem_image_of_mem Subtype.val hq))
    by_contra hxy
    obtain ⟨q, hx, hy, hq⟩ :=
      exists_separating_invariant_polynomial_of_inv_mul_notMem hU hn hxy
    exact one_ne_zero (hx.symm.trans ((he' ⟨q, hq⟩).trans hy))
  · intro hxy p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    simpa only [mul_inv_cancel_left] using (q.property x _ hxy).symm

/-- The common level set through the identity of finitely many invariant
polynomials is exactly the subgroup. -/
theorem exists_finite_invariant_polynomials_eq_subgroup :
    ∃ s : Finset (MvPolynomial (ι × ι) K),
      (∀ p ∈ s, ∀ x : G, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p =
        eval (matrixCoordinates ρ x) p) ∧
      ∀ g : G, g ∈ U ↔ ∀ p ∈ s,
        eval (matrixCoordinates ρ g) p = eval (matrixCoordinates ρ 1) p := by
  obtain ⟨s, hi, hs⟩ := exists_finite_separating_invariant_polynomials hU hn
  refine ⟨s, hi, fun g ↦ ?_⟩
  simpa only [mul_one, U.inv_mem_iff] using (hs g 1).symm

end TauCeti
