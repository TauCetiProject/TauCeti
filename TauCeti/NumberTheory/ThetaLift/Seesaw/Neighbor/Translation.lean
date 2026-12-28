/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue.OverN
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Lattice

/-!
# The residue translation of a pair of edges

Fix a CM field `E`, a prime `N`, a finite set `P` of places of `E` holding one place of each
conjugate pair above `N`, and a finite adele `ν`. For a double lift `X → X' → X''` the sum
`X⁻ ⊕ X''` of the two outer definite spaces has basis `PairIndex X X''`, with marked last
vectors `PairIndex.lastSource` and `PairIndex.lastTarget`, and a matrix on `Hom(X', X⁻ ⊕ X'')`
has rows indexed by `PairIndex X X''` and columns by `X'`.

For a family of residues `y : X' → P → ZMod N`, the **residue translation**
`TauCeti.ThetaLift.neighborTranslation X X'' ν y` is the such matrix whose column `j` has
`ν · conj (y_j / N)` in the row of the last source vector, `- conj (y_j / N)` in the row of the
last target vector and `0` in every other row (`y_j / N = TauCeti.residueOverN P N (y j)` is the
finite adele that is `(y_j)_w / N` at each place `w` of `P` and `0` elsewhere). The entries of a
column are thus supported at the places conjugate to those of `P`, that is, above `N`.

These translations represent the neighbour lattice of
`TauCeti.ThetaLift.neighborMatrix` modulo its integral points; here only the matrix, its entries
and the support of its columns are treated. In the application `ν` is a unit of norm `-1`, so that
`neighborTranslation X X'' ν y` is a difference of translates of the standard lattice, but the
matrix and the lemmas below do not need that condition.

## Main definitions

* `TauCeti.ThetaLift.neighborTranslation`: the residue translation matrix.

## Main results

* `TauCeti.ThetaLift.neighborTranslation_apply_lastSource`,
  `TauCeti.ThetaLift.neighborTranslation_apply_lastTarget`: its two nonzero rows.
* `TauCeti.ThetaLift.neighborTranslation_apply_eq_zero_of_conjPlace_notMem`: each entry vanishes
  at the places that are not conjugate to a place of `P`, that is, away from `N`.
* `TauCeti.ThetaLift.star_neighborTranslation_dotProduct_eq_zero`: the conjugate of a column is
  orthogonal to every vector that vanishes at the places of `P`.

## Provenance

Adapted from `New.Seesaw.neighbourTranslation` and
`New.Seesaw.star_neighbourTranslation_dotProduct_eq_zero` in
`grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean` and
`grh/src/New/UpperBound/Seesaw/NeighbourVacuum.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the translation is built with the chosen unit
`New.Weil.normNegOne` of norm `-1` and its support is phrased through the idempotent adele of the
conjugate places; here it is built with an arbitrary finite adele `ν`, and the support is stated
place by place.
-/

public section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.ThetaLift

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {X' : Type*} {P : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ}

/-- The residue translation matrix of a double lift `X → X' → X''` attached to a finite adele `ν`
and residues `y : X' → P → ZMod N`. Its entry in row `r` and column `j` is `ν · conj (y_j / N)`
when `r` is the last source vector, `- conj (y_j / N)` when `r` is the last target vector, and `0`
otherwise, where `y_j / N = residueOverN P N (y j)`. -/
noncomputable def neighborTranslation (X X'' : Type*) (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N) :
    PairIndex X X'' × X' → 𝔸ᶠ[E] :=
  fun i ↦ i.1.elim
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ ν * star (residueOverN P N (y i.2))))
    (Sum.elim (fun _ ↦ 0) (fun _ ↦ -star (residueOverN P N (y i.2))))

variable (X X'' : Type*)

/-- The entry of `neighborTranslation X X'' ν y` in the row of the last source vector and column
`j` is `ν · conj (y_j / N)`. -/
theorem neighborTranslation_apply_lastSource (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation X X'' ν y (PairIndex.lastSource, j) =
      ν * star (residueOverN P N (y j)) :=
  (rfl)

/-- The entry of `neighborTranslation X X'' ν y` in the row of the last target vector and column
`j` is `- conj (y_j / N)`. -/
theorem neighborTranslation_apply_lastTarget (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation X X'' ν y (PairIndex.lastTarget, j) =
      -star (residueOverN P N (y j)) :=
  (rfl)

/-- The entries of `neighborTranslation X X'' ν y` in the rows of the first space other than its
last vector vanish. -/
@[simp]
theorem neighborTranslation_apply_inl_inl (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (x : X) (j : X') :
    neighborTranslation X X'' ν y (Sum.inl (Sum.inl x), j) = 0 :=
  (rfl)

/-- The entries of `neighborTranslation X X'' ν y` in the rows of the second space other than its
last vector vanish. -/
@[simp]
theorem neighborTranslation_apply_inr_inl (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (x : X'') (j : X') :
    neighborTranslation X X'' ν y (Sum.inr (Sum.inl x), j) = 0 :=
  (rfl)

variable {X X''}

/-- Every entry of `neighborTranslation X X'' ν y` vanishes at a place `w` whose conjugate is not
in `P`: the nonzero entries are multiples of `conj (y_j / N)`, which is supported at the places
conjugate to those of `P`. -/
theorem neighborTranslation_apply_eq_zero_of_conjPlace_notMem (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N)
    (i : PairIndex X X'' × X') {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ∉ P) :
    neighborTranslation X X'' ν y i w = 0 := by
  obtain ⟨i₁, j⟩ := i
  rcases i₁ with (x | u) | (x | u)
  · rw [neighborTranslation_apply_inl_inl, FiniteAdeleRing.zero_apply]
  · rw [neighborTranslation_apply_lastSource, FiniteAdeleRing.mul_apply,
      star_residueOverN_apply_of_notMem _ hw, mul_zero]
  · rw [neighborTranslation_apply_inr_inl, FiniteAdeleRing.zero_apply]
  · rw [neighborTranslation_apply_lastTarget, FiniteAdeleRing.neg_apply,
      star_residueOverN_apply_of_notMem _ hw, neg_zero]

/-- The conjugate of each entry of `neighborTranslation X X'' ν y` vanishes at a place `w` outside
`P`: conjugation sends `conj (y_j / N)`, supported at the conjugates of `P`, back to `y_j / N`,
supported at `P`. -/
theorem star_neighborTranslation_apply_eq_zero_of_notMem (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N)
    (i : PairIndex X X'' × X') {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ P) :
    star (neighborTranslation X X'' ν y i) w = 0 := by
  obtain ⟨i₁, j⟩ := i
  rcases i₁ with (x | u) | (x | u)
  · rw [neighborTranslation_apply_inl_inl, star_zero, FiniteAdeleRing.zero_apply]
  · rw [neighborTranslation_apply_lastSource, star_mul, star_star, FiniteAdeleRing.mul_apply,
      residueOverN_apply_of_notMem _ hw, zero_mul]
  · rw [neighborTranslation_apply_inr_inl, star_zero, FiniteAdeleRing.zero_apply]
  · rw [neighborTranslation_apply_lastTarget, star_neg, star_star, FiniteAdeleRing.neg_apply,
      residueOverN_apply_of_notMem _ hw, neg_zero]

variable [Fintype X] [Fintype X'] [Fintype X'']

/-- The conjugate of a column of `neighborTranslation X X'' ν y` is orthogonal to every vector `x`
that vanishes at the places of `P`: the conjugate entries are supported at `P`, where `x`
vanishes. -/
theorem star_neighborTranslation_dotProduct_eq_zero (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N)
    {x : PairIndex X X'' × X' → 𝔸ᶠ[E]} (hx : ∀ i, ∀ w ∈ P, x i w = 0) :
    star (neighborTranslation X X'' ν y) ⬝ᵥ x = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Pi.star_apply]
  refine FiniteAdeleRing.ext E fun w ↦ ?_
  rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.zero_apply]
  by_cases hw : w ∈ P
  · rw [hx i w hw, mul_zero]
  · rw [star_neighborTranslation_apply_eq_zero_of_notMem ν y i hw, zero_mul]

end TauCeti.ThetaLift
