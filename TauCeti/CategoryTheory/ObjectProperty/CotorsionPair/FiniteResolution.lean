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

For a class `W`, let `Y` be its positive right Ext orthogonal and `X` the positive left
Ext orthogonal of `Y`. Suppose every object of `Y` admits an epimorphism from an object of
`W` with kernel in `Y`. If every object admits a finite `Y`-coresolution, then `(X, Y)` is a
complete hereditary cotorsion pair. If `W` is closed under retracts, then `X` consists of
the objects admitting finite `W`-coresolutions. Self-orthogonality gives `X ⊓ Y = W`.

For a bound `n` on the projective dimension of objects in `W`, it suffices that each object
embeds in an object of `Y`, as happens when there are enough injectives. In this case
`hasFiniteCoresolutionOfLength_positiveExtRightOrthogonal` gives a length-`n` coresolution by
`Y` for every object. The same bound works for the projective dimensions in `X` and for
the lengths of the `W`-coresolutions in `X`. The dual results use injective dimension.

These statements apply to the additive closure of a classical tilting module once it is
known to generate its right orthogonal in the indicated sense. No global dimension bound
on the ambient category is required.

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

/-- The double orthogonal and the right orthogonal intersect in a retract-closed,
self-orthogonal relative generator, independently of any dimension bound. -/
theorem positiveExtLeftOrthogonal_inf_positiveExtRightOrthogonal_eq
    (hW : W ≤ W.positiveExtRightOrthogonal.{w}) :
    W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal ⊓
      W.positiveExtRightOrthogonal = W := by
  refine le_antisymm ?_ (le_inf W.le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal hW)
  rintro M ⟨hX, hY⟩
  exact W.extLeftOrthogonal_one_inf_le_of_exists_epi hstep M
    ⟨positiveExtLeftOrthogonal_iff.1 hX 0, hY⟩

/-- If objects of the double orthogonal have finite coresolutions by the right
orthogonal, then finite coresolutions by its retract-closed relative generator describe
the double orthogonal. -/
theorem hasFiniteCoresolution_eq_positiveExtLeftOrthogonal
    (hfin : W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal ≤
      W.positiveExtRightOrthogonal.{w}.op.hasFiniteResolution.unop) :
    W.op.hasFiniteResolution.unop = W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal := by
  refine le_antisymm W.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal
    fun M hX ↦ ?_
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 (hfin M hX)
  exact hasFiniteResolutionOfLength.le_hasFiniteResolution _
    (W.hasFiniteCoresolutionOfLength_of_positiveExtLeftOrthogonal hstep hX h)

/-- A projective dimension bound on `W` bounds the length of the coresolutions giving
the double orthogonal when the right orthogonal is cogenerating. -/
theorem hasFiniteCoresolutionOfLength_eq_positiveExtLeftOrthogonal
    (hmono : ∀ M : C, ∃ (Y : C) (i : M ⟶ Y), W.positiveExtRightOrthogonal.{w} Y ∧ Mono i)
    (hd : ∀ X, W X → HasProjectiveDimensionLE X n) :
    (W.op.hasFiniteResolutionOfLength n).unop =
      W.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal := by
  refine le_antisymm ((unop_monotone hasFiniteResolutionOfLength.le_hasFiniteResolution).trans
    W.hasFiniteCoresolution_le_positiveExtLeftOrthogonal_positiveExtRightOrthogonal) ?_
  exact fun M hX ↦ W.hasFiniteCoresolutionOfLength_of_positiveExtLeftOrthogonal hstep hX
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

/-- The double orthogonal and the left orthogonal intersect in a retract-closed,
self-orthogonal relative cogenerator, independently of any dimension bound. -/
theorem positiveExtRightOrthogonal_inf_positiveExtLeftOrthogonal_eq
    (hW : W ≤ W.positiveExtLeftOrthogonal.{w}) :
    W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal ⊓
      W.positiveExtLeftOrthogonal = W := by
  refine le_antisymm ?_ (le_inf W.le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal hW)
  rintro M ⟨hX, hY⟩
  exact W.extRightOrthogonal_one_inf_le_of_exists_mono hstep M
    ⟨positiveExtRightOrthogonal_iff.1 hX 0, hY⟩

/-- If objects of the double orthogonal have finite resolutions by the left
orthogonal, then finite resolutions by its retract-closed relative cogenerator describe
the double orthogonal. -/
theorem hasFiniteResolution_eq_positiveExtRightOrthogonal
    (hfin : W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal ≤
      W.positiveExtLeftOrthogonal.{w}.hasFiniteResolution) :
    W.hasFiniteResolution = W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal := by
  refine le_antisymm W.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal
    fun M hX ↦ ?_
  obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 (hfin M hX)
  exact hasFiniteResolutionOfLength.le_hasFiniteResolution _
    (W.hasFiniteResolutionOfLength_of_positiveExtRightOrthogonal hstep hX h)

/-- An injective dimension bound on `W` bounds the length of the resolutions giving
the double orthogonal when the left orthogonal is generating. -/
theorem hasFiniteResolutionOfLength_eq_positiveExtRightOrthogonal
    (hepi : ∀ M : C, ∃ (Y : C) (p : Y ⟶ M), W.positiveExtLeftOrthogonal.{w} Y ∧ Epi p)
    (hd : ∀ X, W X → HasInjectiveDimensionLE X n) :
    W.hasFiniteResolutionOfLength n =
      W.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal := by
  refine le_antisymm (hasFiniteResolutionOfLength.le_hasFiniteResolution.trans
    W.hasFiniteResolution_le_positiveExtRightOrthogonal_positiveExtLeftOrthogonal) ?_
  exact fun M hX ↦ W.hasFiniteResolutionOfLength_of_positiveExtRightOrthogonal hstep hX
    (W.hasFiniteResolutionOfLength_positiveExtLeftOrthogonal hepi hd M)

end Cogenerator

end CategoryTheory.ObjectProperty
