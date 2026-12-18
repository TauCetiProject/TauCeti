/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AbelRuffini
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic

/-!
# Rational polynomials of prime degree with no radical roots

Let `p ∈ ℚ[X]` be irreducible of prime degree at least `5`, with exactly two nonreal complex
roots. Complex conjugation then acts on the roots as a transposition, and an irreducible
polynomial of prime degree whose Galois group contains a transposition has the full symmetric
group on its roots as Galois group (`Polynomial.Gal.galActionHom_bijective_of_prime_degree'`),
that is, `p.HasFullSymmetricGaloisGroup`; this part holds for every prime degree.
The symmetric group on at least five points is not solvable, so by Mathlib's direction of the
Abel–Ruffini theorem (`isSolvable_gal_of_irreducible`) no root of `p` in any extension
field of `ℚ` is solvable by radicals over `ℚ`. In particular no root of `p` lies in the
radical closure `solvableByRad ℚ (AlgebraicClosure ℚ)`.

The hypothesis on the nonreal roots is stated as Mathlib states it for
`Polynomial.Gal.galActionHom_bijective_of_prime_degree'`: between one and three nonreal roots.
Nonreal roots come in conjugate pairs, so this means exactly two, but the inequalities are what a
count of real roots by Rolle's theorem and the intermediate value theorem provides.

The degree bound is needed: `X ^ 3 - 2` is irreducible of prime degree `3` with two nonreal roots,
and its roots are radicals.

## Main results

* `Irreducible.hasFullSymmetricGaloisGroup_of_prime_degree`: such a polynomial has the full
  symmetric group on its roots as Galois group, for every prime degree.
* `Irreducible.not_isSolvable_gal_of_prime_degree`: the Galois group of such a polynomial is not
  solvable.
* `Irreducible.notMem_solvableByRad_of_prime_degree`: no root of such a polynomial is solvable by
  radicals over `ℚ`.

## References

* The argument generalizes T. Browning's proof, in Mathlib's `Archive` (the Abel–Ruffini entry of
  Freek Wiedijk's list of 100 theorems), that the roots of `X ^ 5 - 4 * X + 2` are not solvable by
  radicals.
-/

public section

open Polynomial

namespace Irreducible

variable {p : ℚ[X]}

attribute [local instance] Gal.splits_ℚ_ℂ

/-- An irreducible rational polynomial of prime degree with between one and three nonreal complex
roots (hence exactly two) has full symmetric Galois group. -/
theorem hasFullSymmetricGaloisGroup_of_prime_degree (hirr : Irreducible p)
    (hdeg : p.natDegree.Prime)
    (hroots₁ : Fintype.card (p.rootSet ℝ) + 1 ≤ Fintype.card (p.rootSet ℂ))
    (hroots₂ : Fintype.card (p.rootSet ℂ) ≤ Fintype.card (p.rootSet ℝ) + 3) :
    p.HasFullSymmetricGaloisGroup :=
  (hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ).2
    ⟨hirr.separable, (Gal.galActionHom_bijective_of_prime_degree' hirr hdeg hroots₁ hroots₂).2⟩

/-- An irreducible rational polynomial of prime degree at least `5` with between one and three
nonreal complex roots (hence exactly two) has a Galois group that is not solvable: it is the full
symmetric group on at least five roots. -/
theorem not_isSolvable_gal_of_prime_degree (hirr : Irreducible p) (hdeg : p.natDegree.Prime)
    (h5 : 5 ≤ p.natDegree)
    (hroots₁ : Fintype.card (p.rootSet ℝ) + 1 ≤ Fintype.card (p.rootSet ℂ))
    (hroots₂ : Fintype.card (p.rootSet ℂ) ≤ Fintype.card (p.rootSet ℝ) + 3) :
    ¬ Group.IsSolvable p.Gal := by
  intro h
  have hcard : Fintype.card (p.rootSet ℂ) = p.natDegree :=
    card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _)
  refine Equiv.Perm.not_isSolvable (p.rootSet ℂ) ?_ <| Group.isSolvable_of_surjective
    (Gal.galActionHom_bijective_of_prime_degree' hirr hdeg hroots₁ hroots₂).2
  rw [Cardinal.mk_fintype, hcard]
  exact_mod_cast h5

/-- **Rational polynomials of prime degree with no radical roots.** Let `p ∈ ℚ[X]` be irreducible
of prime degree at least `5`, with between one and three nonreal complex roots (hence exactly
two). Then no root of `p` in any extension field of `ℚ` is solvable by radicals over `ℚ`;
for instance, no root of `p` lies in `solvableByRad ℚ (AlgebraicClosure ℚ)`. -/
theorem notMem_solvableByRad_of_prime_degree (hirr : Irreducible p) (hdeg : p.natDegree.Prime)
    (h5 : 5 ≤ p.natDegree)
    (hroots₁ : Fintype.card (p.rootSet ℝ) + 1 ≤ Fintype.card (p.rootSet ℂ))
    (hroots₂ : Fintype.card (p.rootSet ℂ) ≤ Fintype.card (p.rootSet ℝ) + 3)
    {E : Type*} [Field E] [Algebra ℚ E] {x : E} (hx : aeval x p = 0) :
    x ∉ solvableByRad ℚ E := fun hxR ↦
  hirr.not_isSolvable_gal_of_prime_degree hdeg h5 hroots₁ hroots₂ <|
    isSolvable_gal_of_irreducible hxR hirr hx

end Irreducible
