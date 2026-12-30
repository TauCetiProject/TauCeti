/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.Rep.DirectSum.Decomposition

/-!
# Multiplicities in a rational representation are coordinates of its torus character

Let `Z i` be pairwise non-isomorphic simple rational representations of `GL n ℂ`. If the character
of a rational representation `ρ` on the diagonal torus is a combination `∑ i, c i * χ_{Z i}` with
natural coefficients, then `c i` is the multiplicity of `Z i` in `ρ`, that is, the dimension of the
space of intertwining maps `Z i → ρ`
(`TauCeti.IsRationalRep.finrank_intertwiningMap_eq_of_character_diagonal_eq_sum`).

The proof compares `ρ` with the direct sum of `c i` copies of each `Z i`. The two have the same
torus character, so they are equivalent
(`TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`), and in a direct sum of
irreducible representations the multiplicity is the number of summands of the given class.

The formulas for the rational Weyl modules and the Schur modules are in
`TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Constituents`.

## References

* Colin Defant, `EnumerativeCombinatorics/GLRepresentation/Multiplicity.lean` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The result here adapts its
  `multiplicity_eq_schurScalarProduct`, which states the multiplicities through a scalar product on
  symmetric polynomials.
-/

public section

open CategoryTheory Matrix Representation

namespace TauCeti

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **Multiplicities are coordinates of the torus character.** Let `Z i` be pairwise non-isomorphic
simple rational representations of `GL n ℂ`. If the character of a rational representation `ρ` is
`∑ i, c i * χ_{Z i}` on the diagonal torus, with natural coefficients `c`, then `Z i` has
multiplicity `c i` in `ρ`. -/
theorem IsRationalRep.finrank_intertwiningMap_eq_of_character_diagonal_eq_sum (hρ : IsRationalRep ρ)
    {κ : Type*} (Z : κ → FDRep ℂ (GL (Fin n) ℂ)) [∀ i, Simple (Z i)]
    (hZ : ∀ i, IsRationalRep (Z i).ρ) (hne : ∀ i j, Nonempty (Z i ≅ Z j) → i = j) (c : κ →₀ ℕ)
    (hc : ∀ t : Fin n → ℂˣ, ρ.character (GeneralLinearGroup.diagonal t) =
      c.sum fun i m ↦ (m : ℂ) * (Z i).character (GeneralLinearGroup.diagonal t)) (i : κ) :
    Module.finrank ℂ (IntertwiningMap (Z i).ρ ρ) = c i := by
  classical
  have (i : κ) : Representation.IsIrreducible (Z i).ρ := FDRep.isIrreducible_of_simple _
  -- `ρ` has the character of the direct sum of `c i` copies of each `Z i`.
  obtain ⟨e⟩ : Nonempty (ρ.Equiv
      (Representation.directSum fun p : Σ i : c.support, Fin (c i) ↦ (Z p.1).ρ)) := by
    refine hρ.nonempty_equiv_of_forall_character_diagGL_eq
      (IsRationalRep.directSum fun p ↦ hZ p.1) fun t ↦ ?_
    simp only [hc, char_directSum, Fintype.sum_sigma, FDRep.character_ρ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (Finset.sum_coe_sort c.support fun i ↦
      (c i : ℂ) * (Z i).character (GeneralLinearGroup.diagonal t)).symm
  have hiff (j : κ) : Nonempty (Representation.Equiv (Z i).ρ (Z j).ρ) ↔ i = j := by
    rw [← nonempty_fdRepIso_iff]
    exact ⟨hne i j, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩
  -- Count the summands isomorphic to `Z i`.
  simp only [e.finrank_intertwiningMap_eq_natCard, hiff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  trans ∑ j : c.support, ∑ _x : Fin (c j), if i = j then 1 else 0
  · exact Fintype.sum_sigma _
  simp only [Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, mul_zero]
  rw [Finset.sum_coe_sort c.support fun j ↦ if i = j then c j else 0]
  exact Finsupp.sum_ite_self_eq c i

end TauCeti
