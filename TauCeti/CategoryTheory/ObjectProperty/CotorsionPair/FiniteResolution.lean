/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Perpendicular
public import TauCeti.CategoryTheory.ObjectProperty.CotorsionPair.Basic
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.OrthogonalDimension

/-!
# Cotorsion pairs from bounded relative resolutions

Write `Y` for the positive right Ext orthogonal of `W` and `X` for the positive left Ext
orthogonal of `Y`. Suppose every object of `Y` is a quotient of an object of `W` with
kernel in `Y`. We prove two results and their duals.

* If every object admits a finite `Y`-coresolution, then `(X, Y)` is a complete hereditary
  cotorsion pair (`isCompleteHereditaryCotorsionPair_of_hasFiniteCoresolution`).
* If the relative generator `W` is retract-closed, has projective dimension at most `n`
  and every object embeds in an object of `Y`, then `X` consists of the objects with a
  length-`n` coresolution by `W`
  (`hasFiniteCoresolutionOfLength_eq_positiveExtLeftOrthogonal_positiveExtRightOrthogonal`).

The dual results `isCompleteHereditaryCotorsionPair_of_hasFiniteResolution` and
`hasFiniteResolutionOfLength_eq_positiveExtRightOrthogonal_positiveExtLeftOrthogonal`
use a relative cogenerator of the positive left Ext orthogonal, with retract closure and
an injective dimension bound for the length assertion.

## Related results

* `Approximation/Perpendicular.lean` gives the unbounded identification
  `hasFiniteCoresolution_eq_positiveExtLeftOrthogonal_positiveExtRightOrthogonal`.
* `Approximation/Special.lean` gives the intersection formula for a self-orthogonal,
  retract-closed relative generator
  (`positiveExtLeftOrthogonal_positiveExtRightOrthogonal_inf_positiveExtRightOrthogonal_eq`).
* In `HasFiniteResolution/OrthogonalDimension.lean`, the dimension and embedding hypotheses
  alone give `hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal`. Applying
  `hasProjectiveDimensionLE_of_hasFiniteCoresolutionOfLength` to those coresolutions
  bounds the projective dimensions in `X` by `n`.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Theorem 5.5.
* O. Iyama and X. Zhang, *Tilting modules over Auslander–Gorenstein algebras*,
  Pacific Journal of Mathematics 298 (2019), 399–419, Theorem 2.1.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (W : ObjectProperty C) {n : ℕ}

section Generator

variable (hstep : ∀ ⦃Y⦄, W.positiveExtRightOrthogonal.{w} Y →
  ∃ (B : C) (p : B ⟶ Y), W B ∧ Epi p ∧ W.positiveExtRightOrthogonal.{w} (kernel p))

include hstep

/-- If every object admits a finite coresolution by the right orthogonal of `W` and
`W` generates that orthogonal, it is the right class of a complete hereditary cotorsion pair. -/
theorem isCompleteHereditaryCotorsionPair_of_hasFiniteCoresolution
    (hfin : ∀ M, W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolution (op M)) :
    W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal.IsCompleteHereditaryCotorsionPair
      W.positiveExtRightOrthogonal.{w} where
  positiveExtLeftOrthogonal_eq := rfl
  positiveExtRightOrthogonal_eq :=
    gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.l_u_l_eq_l W
  exists_shortExact_isRightApproximation M :=
    W.exists_shortExact_isRightApproximation_of_hasFiniteCoresolution hstep (hfin M)
  exists_shortExact_isLeftApproximation M :=
    W.exists_shortExact_isLeftApproximation_of_hasFiniteCoresolution hstep (hfin M)

variable [W.IsStableUnderRetracts]

/-- Suppose `W` is a retract-closed relative generator of its positive right Ext orthogonal,
every object embeds in an object of that orthogonal, and each object of `W` has projective
dimension at most `n`. Then the double orthogonal consists exactly of the objects admitting
a length-`n` coresolution by `W`. -/
theorem hasFiniteCoresolutionOfLength_eq_positiveExtLeftOrthogonal_positiveExtRightOrthogonal
    (hmono : ∀ M : C, ∃ (Y : C) (i : M ⟶ Y), W.positiveExtRightOrthogonal.{w} Y ∧ Mono i)
    (hd : ∀ X, W X → HasProjectiveDimensionLE X n) :
    (W.op.hasFiniteResolutionOfLength n).unop =
      W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal := by
  refine le_antisymm (fun _ ↦
    W.positiveExtLeftOrthogonal_positiveExtRightOrthogonal_of_hasFiniteCoresolutionOfLength) ?_
  exact fun M hX ↦
    W.hasFiniteCoresolutionOfLength_of_extLeftOrthogonal_one_positiveExtRightOrthogonal hstep
      (positiveExtLeftOrthogonal_iff.1 hX 0)
      (W.hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal hmono hd M)

end Generator

section Cogenerator

variable (hstep : ∀ ⦃Y⦄, W.positiveExtLeftOrthogonal.{w} Y →
  ∃ (B : C) (i : Y ⟶ B), W B ∧ Mono i ∧ W.positiveExtLeftOrthogonal.{w} (cokernel i))

include hstep

/-- If every object admits a finite resolution by the left orthogonal of `W` and
`W` cogenerates that orthogonal, it is the left class of a complete hereditary cotorsion pair. -/
theorem isCompleteHereditaryCotorsionPair_of_hasFiniteResolution
    (hfin : ∀ M, W.positiveExtLeftOrthogonal.{w}.hasFiniteResolution M) :
    W.positiveExtLeftOrthogonal.{w}.IsCompleteHereditaryCotorsionPair
      W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal where
  positiveExtLeftOrthogonal_eq :=
    gc_positiveExtRightOrthogonal_positiveExtLeftOrthogonal.u_l_u_eq_u (OrderDual.toDual W)
  positiveExtRightOrthogonal_eq := rfl
  exists_shortExact_isRightApproximation M :=
    W.exists_shortExact_isRightApproximation_of_hasFiniteResolution hstep (hfin M)
  exists_shortExact_isLeftApproximation M :=
    W.exists_shortExact_isLeftApproximation_of_hasFiniteResolution hstep (hfin M)

variable [W.IsStableUnderRetracts]

/-- Suppose `W` is a retract-closed relative cogenerator of its positive left Ext orthogonal,
every object is a quotient of an object of that orthogonal, and each object of `W` has
injective dimension at most `n`. Then the double orthogonal consists exactly of the objects
admitting a length-`n` resolution by `W`. -/
theorem hasFiniteResolutionOfLength_eq_positiveExtRightOrthogonal_positiveExtLeftOrthogonal
    (hepi : ∀ M : C, ∃ (Y : C) (p : Y ⟶ M), W.positiveExtLeftOrthogonal.{w} Y ∧ Epi p)
    (hd : ∀ X, W X → HasInjectiveDimensionLE X n) :
    W.hasFiniteResolutionOfLength n =
      W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal := by
  refine le_antisymm (fun _ ↦
    W.positiveExtRightOrthogonal_positiveExtLeftOrthogonal_of_hasFiniteResolutionOfLength) ?_
  exact fun M hX ↦
    W.hasFiniteResolutionOfLength_of_extRightOrthogonal_one_positiveExtLeftOrthogonal hstep
      (positiveExtRightOrthogonal_iff.1 hX 0)
      (W.hasFiniteResolutionOfLength_positiveExtLeftOrthogonal hepi hd M)

end Cogenerator

end CategoryTheory.ObjectProperty
