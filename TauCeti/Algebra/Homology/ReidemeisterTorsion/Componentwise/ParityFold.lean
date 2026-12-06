/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Fold

/-!
# The componentwise torsion of the parity fold of a bounded complex

Let `C` be a `ℤ`-graded chain complex of modules over a commutative ring `A`, based by `c` and
vanishing outside a finite set `S` of degrees, and let `ChainComplex.parityFold C S` be its parity
fold, based by the bases `c j` of the degrees of each parity in some order
(`ChainComplex.parityFoldBasis`). Over a field the torsion of the based fold is, up to sign, the
Reidemeister torsion of `C`
(`ChainComplex.homologicalComplex_parityTorsion_parityFold_eq_reidemeisterTorsion_or_eq_neg`).

The torsions of Floer–Novikov and Morse–Novikov complexes are read componentwise in a reduced
Artinian ring `Q`, such as the total ring of fractions of a Novikov ring, along a ring homomorphism
`f : A →+* Q` (`HomologicalComplex.componentwiseReidemeisterTorsion`,
`HomologicalComplex.componentwiseParityTorsion`): `Q` is the product of its residue fields, and the
component in each of them is the torsion of the coordinate base change of the complex to that
field. The coordinate base change of the based fold has the matrices of the parity fold of the
coordinate base change of `C` (`ChainComplex.toMatrix_parityFold_d`), so the statement over a field
applies in each residue field. The sign may differ from one residue field to another, since it
depends on the ranks of the differentials there. So the componentwise torsion of the based fold is
`ε` times the componentwise Reidemeister torsion of `C`, for an element `ε` of `Q` with
`ε * ε = 1` whose component in each residue field is `1` or `-1`
(`ChainComplex.exists_componentwiseParityTorsion_parityFold_eq_mul`). In particular the two
componentwise torsions vanish in the same residue fields: the fold of `C` is acyclic over a residue
field of `Q` exactly when `C` is.

## Main results

* `ChainComplex.exists_componentwiseParityTorsion_parityFold_eq_mul`: the componentwise torsion of
  the based parity fold is the componentwise Reidemeister torsion of `C`, up to an element `ε`
  with `ε * ε = 1`.

## References

* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic
  tori, I*, J. Symplectic Geom. 3 (2005), §2.
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.2 and §I.3.
-/

public section

open CategoryTheory Module HomologicalComplex

namespace ChainComplex

attribute [local instance] Ideal.Quotient.field

variable {A : Type*} [CommRing A] {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {C : ChainComplex (ModuleCat A) ℤ} {S : Finset ℤ} {n : ℤ → ℕ}
  (c : ∀ i, Basis (Fin (n i)) A (C.X i)) {m : ZMod 2 → ℕ}
  (e : ∀ r, (Σ j : parityFoldDegrees S r, Fin (n j)) ≃ Fin (m r)) (f : A →+* Q)

/-- The coordinate base change of the based parity fold of `C` along a homomorphism into a field
has the torsion of the based parity fold of the coordinate base change of `C`: the two complexes
have the same differential matrices. -/
theorem parityTorsion_matrixBaseChange_parityFold {K : Type*} [Field K] (φ : A →+* K) :
    ((C.parityFold S).matrixBaseChange (parityFoldBasis S c e) φ).parityTorsion
        ((C.parityFold S).matrixBaseChangeBasis (parityFoldBasis S c e) φ) =
      (parityFold (C.matrixBaseChange c φ) S).parityTorsion
        (parityFoldBasis S (C.matrixBaseChangeBasis c φ) e) :=
  map_parityTorsion (C := (C.parityFold S).matrixBaseChange (parityFoldBasis S c e) φ)
    (D := parityFold (C.matrixBaseChange c φ) S) (RingHom.id K) fun r s ↦ by
    ext u t
    simp only [toMatrix_parityFold_d, toMatrix_matrixBaseChange_d, Matrix.map_apply,
      RingHom.id_apply]

/-- **The componentwise torsion of the parity fold.** Let `C` be a chain complex of modules over
`A`, based by `c` and vanishing outside the finite set of degrees `S`, and give each term of its
parity fold the basis made of the bases of the terms of `C` of that parity, in any order `e`. Then
along every ring homomorphism `f` into a reduced Artinian ring `Q`, the componentwise torsion of
the based parity fold is `ε` times the componentwise Reidemeister torsion of `C`, for some `ε` with
`ε * ε = 1`: in each residue field of `Q` the two components agree up to sign. -/
theorem exists_componentwiseParityTorsion_parityFold_eq_mul (hS : ∀ j ∉ S, n j = 0) :
    ∃ ε : Q, ε * ε = 1 ∧
      (C.parityFold S).componentwiseParityTorsion (parityFoldBasis S c e) f =
        ε * C.componentwiseReidemeisterTorsion c f := by
  -- In each residue field, the component of the torsion of the fold is `±` that of `C`.
  have hsign (p : MaximalSpectrum Q) : ∃ σ : Q ⧸ p.asIdeal, σ * σ = 1 ∧
      Ideal.Quotient.mk p.asIdeal
          ((C.parityFold S).componentwiseParityTorsion (parityFoldBasis S c e) f) =
        σ * Ideal.Quotient.mk p.asIdeal (C.componentwiseReidemeisterTorsion c f) := by
    rw [mk_componentwiseParityTorsion, mk_componentwiseReidemeisterTorsion,
      parityTorsion_matrixBaseChange_parityFold]
    rcases homologicalComplex_parityTorsion_parityFold_eq_reidemeisterTorsion_or_eq_neg
        (C.matrixBaseChangeBasis c ((Ideal.Quotient.mk p.asIdeal).comp f)) e hS
        with h | h
    · exact ⟨1, one_mul 1, by rw [h, one_mul]⟩
    · exact ⟨-1, by rw [neg_mul_neg, one_mul], by rw [h, neg_one_mul]⟩
  -- Collect the signs of the residue fields into one element of `Q`.
  choose σ hσ hσf using hsign
  refine ⟨(IsArtinianRing.equivPi Q).symm σ, (IsArtinianRing.equivPi Q).injective ?_,
    (IsArtinianRing.equivPi Q).injective ?_⟩ <;>
  · funext p
    simp [IsArtinianRing.equivPi_apply, hσ, hσf]

end ChainComplex
