/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Regularity at closed points

If `x ⤳ y` is a specialization in a scheme `X`, then the local ring `𝒪_{X,x}` is a localization
of `𝒪_{X,y}` at a prime (`TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes`). By
Serre's theorem a localization of a regular local ring at a prime is regular
(`TauCeti.isRegularRing_of_isRegularLocalRing`), so regularity of local rings passes to
generizations (`TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_specializes`). Every point
of a locally Noetherian scheme specializes to a closed point
(`AlgebraicGeometry.Scheme.exists_specializes_closedPoint`), so such a scheme is regular as soon as
its local rings at closed points are (`TauCeti.AlgebraicGeometry.IsRegular.of_forall_isClosed`).

## Main results

* `TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_specializes`: regularity of local rings
  passes to generizations.
* `TauCeti.AlgebraicGeometry.IsRegular.of_forall_isClosed`: a locally Noetherian scheme whose local
  rings at closed points are regular is regular.

## References

* [Stacks Project, Lemma 28.9.2 (02IT)](https://stacks.math.columbia.edu/tag/02IT), regularity at
  closed points.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- **Regularity passes to generizations.** If `x ⤳ y` and the local ring of `X` at `y` is regular,
then so is the local ring at `x`: it is a localization of `𝒪_{X,y}` at a prime. -/
theorem isRegularLocalRing_stalk_of_specializes {x y : X} (h : x ⤳ y)
    [IsRegularLocalRing (X.presheaf.stalk y)] : IsRegularLocalRing (X.presheaf.stalk x) := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := Scheme.isLocalization_stalkSpecializes h
  let p := (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom
  exact .of_ringEquiv (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
    (X.presheaf.stalk x)).toRingEquiv

/-- **Regularity is checked at closed points.** A locally Noetherian scheme whose local rings at
closed points are regular is regular (Stacks, Lemma 28.9.2 (02IT)). -/
@[stacks 02IT "condition (3)"]
theorem IsRegular.of_forall_isClosed [IsLocallyNoetherian X]
    (h : ∀ x : X, IsClosed ({x} : Set X) → IsRegularLocalRing (X.presheaf.stalk x)) :
    IsRegular X where
  isRegularLocalRing_stalk x := by
    obtain ⟨y, hxy, hy⟩ := Scheme.exists_specializes_closedPoint x
    have := h y hy
    exact isRegularLocalRing_stalk_of_specializes hxy

end TauCeti.AlgebraicGeometry
