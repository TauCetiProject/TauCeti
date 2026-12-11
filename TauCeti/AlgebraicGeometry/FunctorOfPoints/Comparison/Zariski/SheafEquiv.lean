/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Zariski.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
public import TauCeti.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense

/-!
# Zariski sheaves on LRS-schemes are Zariski sheaves on affines

For a commutative ring `R`, restriction along Mathlib's relative spectrum functor `algSpec` is an
equivalence between sheaves of sets on LRS-schemes over `Spec R` with the Zariski topology and
sheaves of sets on the algebraic Zariski site `(CommAlgCat R)ᵒᵖ`. It sends the sheaf represented by
an LRS-scheme `X` to the points functor of `X`. The comparison is not an input to the native
theory.

The algebraic Zariski site is a fully faithful dense subsite of LRS-schemes over `Spec R`, which
have pullbacks, and every LRS-scheme has a `u`-small Zariski cover by affines. So `algSpec` is
`1`-hypercover dense for `u`, and Mathlib's comparison lemma
`CategoryTheory.Functor.isEquivalence_of_isOneHypercoverDense` applies to sheaves with values in
`Type u`, although the objects of both sites live in `Type (u + 1)`.

## Main declarations

* `TauCeti.CommAlgCat.zariskiSheafEquiv`: Zariski sheaves of sets on LRS-schemes over `Spec R` are
  equivalent to algebraic Zariski sheaves of sets, by restriction along `algSpec`.
* `CategoryTheory.Over.zariskiSheafEquiv_yoneda`: the restriction of the sheaf represented by `X` is
  the points functor of `X`.

## References

* P. T. Johnstone, *Sketches of an Elephant*, C2.2, the comparison lemma for dense subsites.
* [The Stacks Project, Tag 020W](https://stacks.math.columbia.edu/tag/020W), the big Zariski site.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

variable (R : Type u) [CommRing R]

/-- Restriction along `algSpec` of Zariski sheaves on LRS-schemes over `Spec R` to algebraic
Zariski sheaves is an equivalence, for sheaves with values in any category with `u`-small limits,
such as `Type u`. -/
instance isEquivalence_sheafPushforwardContinuous_algSpec_zariskiTopology (A : Type*)
    [Category* A] [Limits.HasLimitsOfSize.{u, u} A] :
    ((algSpec (CommRingCat.of R)).sheafPushforwardContinuous A (zariskiTopology R)
      (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))).IsEquivalence :=
  -- Instance search does not find Mathlib's `Full` and `Faithful` instances of `algSpec` at
  -- `algSpec (CommRingCat.of R)`, so they are provided from `algSpec.fullyFaithful`.
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  have := Functor.isOneHypercoverDense_of_hasCofinalSmallCovers.{u} (algSpec (CommRingCat.of R))
    (zariskiTopology R) (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
  Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _

/-- **Zariski sheaves on LRS-schemes are Zariski sheaves on affines.** Restriction along `algSpec`
is an equivalence between Zariski sheaves of sets on LRS-schemes over `Spec R` and algebraic
Zariski sheaves of sets on `(CommAlgCat R)ᵒᵖ`. -/
noncomputable def zariskiSheafEquiv :
    Sheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) (Type u) ≌
      Sheaf (zariskiTopology R) (Type u) :=
  ((algSpec (CommRingCat.of R)).sheafPushforwardContinuous (Type u) (zariskiTopology R)
    (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))).asEquivalence

/-- The functor of `zariskiSheafEquiv` is restriction along `algSpec`. -/
@[simp]
theorem zariskiSheafEquiv_functor :
    (zariskiSheafEquiv R).functor =
      (algSpec (CommRingCat.of R)).sheafPushforwardContinuous (Type u) (zariskiTopology R)
        (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))) :=
  (rfl)

end TauCeti.CommAlgCat

namespace CategoryTheory.Over

open TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- **The points functor is the restriction of the represented sheaf.** Restricting the Zariski
sheaf represented by an LRS-scheme `X` over `Spec R` to affines gives the points functor of `X`. -/
theorem zariskiSheafEquiv_yoneda (X : Over (Spec (CommRingCat.of R))) :
    ((zariskiSheafEquiv R).functor.obj
        ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj X)).obj =
      (pointsFunctor R).obj X :=
  (rfl)

end CategoryTheory.Over
