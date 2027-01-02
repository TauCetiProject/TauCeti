/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue.OverN
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Lattice
import Mathlib.Tactic.LinearCombination

/-!
# The residue translation of a pair of edges

Fix a CM field `E`, a natural number `N`, a finite set `P` of finite places of `E`, and a finite
adele `ν`. For a double lift `X → X' → X''` the sum `X⁻ ⊕ X''` of the two outer definite spaces
has basis `PairIndex X X''`, with marked last vectors `PairIndex.lastSource` and
`PairIndex.lastTarget`, and a matrix on `Hom(X', X⁻ ⊕ X'')` has rows indexed by `PairIndex X X''`
and columns by `X'`.

For a family of residues `y : X' → P → ZMod N`, the **residue translation**
`TauCeti.ThetaLift.neighborTranslation X X'' ν y` is the matrix whose column `j` has
`ν · conj (y_j / N)` in the row of the last source vector, `- conj (y_j / N)` in the row of the
last target vector and `0` in every other row (`y_j / N = TauCeti.residueOverN P N (y j)` is the
finite adele that is `(y_j)_w / N` at each place `w` of `P` and `0` elsewhere). The entries of a
column are thus supported within the places conjugate to those of `P`.

In the intended application — a split prime `N` with `P` holding one place of each conjugate pair
above `N`, and `ν` a unit of norm `-1` — these translation vectors represent the neighbour lattice
of `TauCeti.ThetaLift.neighborMatrix` modulo integral matrices at the places of `P ∪ conj P`
(`TauCeti.ThetaLift.existsUnique_add_neighborTranslation_mem` in
`TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Cosets`), for row factors integral there; full
coset representatives modulo all integral matrices also include an away-from-`N` part
(`TauCeti.ThetaLift.neighborCosetRep`,
`TauCeti.ThetaLift.existsUnique_sub_neighborCosetRep_mem`). Here the axis description of the columns
(`TauCeti.ThetaLift.neighborTranslation_eq_smul_neighborAxis`) requires `ν` of norm `-1`, while
the other declarations below do not need those conditions.

## Main definitions

* `TauCeti.ThetaLift.neighborTranslation`: the residue translation matrix.

## Main results

* `TauCeti.ThetaLift.neighborTranslation_apply_lastSource`,
  `TauCeti.ThetaLift.neighborTranslation_apply_lastTarget`: its two marked, potentially nonzero
  rows.
* `TauCeti.ThetaLift.neighborTranslation_apply_eq_zero_of_conjPlace_notMem`: each entry vanishes
  at a place whose conjugate is not in `P`.
* `TauCeti.ThetaLift.star_neighborTranslation_dotProduct_eq_zero`: the conjugate of the matrix,
  viewed as a vector indexed by row-column pairs, is orthogonal to every such vector that vanishes
  at the places of `P`.
* `TauCeti.ThetaLift.neighborTranslation_eq_smul_neighborAxis`: when `star η * η = -1`, each
  column of `neighborTranslation X X'' η y` is a scalar multiple of `neighborAxis`.
* `TauCeti.ThetaLift.indicatorOne_smul_neighborTranslation`: multiplying by the indicator of any
  set of places containing `conj P` leaves `neighborTranslation X X'' ν y` unchanged.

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
@[simp]
theorem neighborTranslation_apply_lastSource (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation X X'' ν y (PairIndex.lastSource, j) =
      ν * star (residueOverN P N (y j)) :=
  (rfl)

/-- The entry of `neighborTranslation X X'' ν y` in the row of the last target vector and column
`j` is `- conj (y_j / N)`. -/
@[simp]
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

/-- Every entry of `neighborTranslation X X'' ν y` vanishes at every place `w` whose conjugate is
not in `P`. -/
@[simp]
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

/-- The conjugate of each entry of `neighborTranslation X X'' ν y` vanishes at every place `w`
outside `P`. -/
@[simp]
theorem star_neighborTranslation_apply_eq_zero_of_notMem (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N)
    (i : PairIndex X X'' × X') {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ P) :
    star (neighborTranslation X X'' ν y i) w = 0 := by
  rw [FiniteAdeleRing.star_apply_eq_adicCompletionCongr (w := w.conjPlace)
      (HeightOneSpectrum.valuation_complexConj w),
    neighborTranslation_apply_eq_zero_of_conjPlace_notMem ν y i
      (by rwa [HeightOneSpectrum.conjPlace_conjPlace]), map_zero]

variable [Fintype X] [Fintype X'] [Fintype X'']

/-- The conjugate of `neighborTranslation X X'' ν y`, viewed as a vector indexed by row-column
pairs, is orthogonal to every such vector `x` that vanishes at the places of `P`. -/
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

omit [Fintype X] [Fintype X'] [Fintype X''] in
/-- Each column `a` of `neighborTranslation X X'' η y` is a scalar multiple of the neighbour axis
`neighborAxis`, provided `star η * η = -1`. -/
theorem neighborTranslation_eq_smul_neighborAxis [DecidableEq X] [DecidableEq X'']
    {η : 𝔸ᶠ[E]} (hη : star η * η = -1) (y : X' → P → ZMod N) (a : X') :
    (fun l : PairIndex X X'' ↦ neighborTranslation X X'' η y (l, a)) =
      (η * star (residueOverN P N (y a))) •
        neighborAxis PairIndex.lastSource PairIndex.lastTarget
          (FiniteAdeleRing.indicatorOne (K := E) (P : Set _)) η := by
  funext l
  rcases l with (b | ⟨⟩) | (b | ⟨⟩)
  · simp
  · rw [Pi.smul_apply, smul_eq_mul, neighborTranslation_apply_lastSource,
      neighborAxis_apply_left PairIndex.lastSource_ne_lastTarget, mul_one]
  · simp
  · rw [Pi.smul_apply, smul_eq_mul, neighborTranslation_apply_lastTarget,
      neighborAxis_apply_right PairIndex.lastSource_ne_lastTarget, star_mul']
    linear_combination -star η * η * star_indicatorOne_mul_star_residueOverN (y a) -
      star (residueOverN P N (y a)) * hη

omit [Fintype X] [Fintype X'] [Fintype X''] in
/-- The residue translation `neighborTranslation X X'' ν y` is supported on `conj P`, so
multiplying by the indicator of any set `S` containing `conj P` leaves it unchanged. -/
theorem indicatorOne_smul_neighborTranslation {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : HeightOneSpectrum.conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))) ⊆ S)
    (ν : 𝔸ᶠ[E]) (y : X' → P → ZMod N) :
    FiniteAdeleRing.indicatorOne (K := E) S • neighborTranslation X X'' ν y =
      neighborTranslation X X'' ν y := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  exact FiniteAdeleRing.indicatorOne_mul_eq_of_forall fun _ hw ↦
    neighborTranslation_apply_eq_zero_of_conjPlace_notMem ν y i fun h ↦ hw (hS h)

end TauCeti.ThetaLift
