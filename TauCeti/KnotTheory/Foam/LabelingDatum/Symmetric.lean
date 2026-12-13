/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.LabelingDatum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.BaseChange
public import Mathlib.Data.PNat.Basic

/-!
# Symmetric-polynomial labelling data

The natural-label datum assigns `R[x₁, …, xₐ]` invariant under permutations to label `a`.
There is no bound on the label: the evaluation rank is not part of this datum. Its
positive-label version is the restriction along `PNat.coeAddHom`. Label zero has only
scalar decorations, and extension of coefficients gives the same datum as constructing
symmetric decorations directly over the new ring.

In particular, taking `R = ℤ` gives integral decorations, and taking
`R = MvPolynomial (Fin N) ℤ` gives equivariant decorations. The comparison uses
`TauCeti.symmetricBaseChangeEquiv`, with no flatness assumption.

The instances follow H. Goertz, L. Marino and P. Wedrich,
*Monoidal 2-categories from foam evaluation*, arXiv:2602.11120v1,
Examples 2.10–2.11. Elementary-symmetric coordinates use Mathlib's fundamental theorem
of symmetric polynomials.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.LabelingDatum

variable (R : Type*) [CommRing R]

/-- Natural labels with symmetric-polynomial decorations over `R`. Labels are unbounded. -/
abbrev symmetric : LabelingDatum R where
  Label := ℕ
  Decoration a := symmetricSubalgebra (Fin a) R

/-- Strictly positive natural labels, with the same decoration algebra at each retained label. -/
abbrev positiveSymmetric : LabelingDatum R := (symmetric R).comap PNat.coeAddHom

/-- The positive-label inclusion preserves decorations as well as ordered label sums. -/
abbrev positiveSymmetricInclusion : (positiveSymmetric R).Hom (symmetric R) :=
  (symmetric R).comapHom PNat.coeAddHom

/-- The zero label is neutral and its decorations identify canonically with scalars. -/
def symmetricNeutralLabel : (symmetric R).NeutralLabel where
  label := 0
  zero_add := zero_add
  add_zero := add_zero
  decorationEquiv := (esymmAlgEquiv (Fin 0) R (Fintype.card_fin 0)).symm.trans
    (isEmptyAlgEquiv R (Fin 0))

@[simp] theorem symmetricNeutralLabel_label : (symmetricNeutralLabel R).label = 0 := (rfl)

variable (S : Type*) [CommRing S] [Algebra R S]

/-- Extending the coefficients of the symmetric labelling datum agrees with constructing
symmetric decorations over the new coefficient ring. -/
abbrev symmetricBaseChangeHom : ((symmetric R).baseChange S).Hom (symmetric S) where
  label := AddHom.id _
  decoration a := (symmetricBaseChangeEquiv (Fin a) R S).toAlgHom

/-- The inverse comparison of the symmetric labelling data after scalar extension. -/
abbrev symmetricBaseChangeInv : (symmetric S).Hom ((symmetric R).baseChange S) where
  label := AddHom.id _
  decoration a := (symmetricBaseChangeEquiv (Fin a) R S).symm.toAlgHom

/-- The two comparisons are inverse as changes of labelling data. -/
@[simp] theorem symmetricBaseChangeInv_comp_hom :
    (symmetricBaseChangeInv R S).comp (symmetricBaseChangeHom R S) =
      Hom.id ((symmetric R).baseChange S) := by
  apply Hom.ext
  · rfl
  · exact heq_of_eq (funext fun a ↦ (symmetricBaseChangeEquiv (Fin a) R S).symm_comp)

/-- The two comparisons are inverse in the other direction as well. -/
@[simp] theorem symmetricBaseChangeHom_comp_inv :
    (symmetricBaseChangeHom R S).comp (symmetricBaseChangeInv R S) = Hom.id (symmetric S) := by
  apply Hom.ext
  · rfl
  · exact heq_of_eq (funext fun a ↦ (symmetricBaseChangeEquiv (Fin a) R S).comp_symm)

end TauCeti.LabelingDatum
