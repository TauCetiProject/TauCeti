/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Pullback
import TauCeti.CategoryTheory.Yoneda

/-!
# Finite flat pullback between Picard components

For a finite flat map of constant rank `n` to a proper family with geometrically integral
fibres of dimension at most one, pullback takes degree `d` to degree `n * d`.
When those components are represented, their representing morphism pulls back the universal
class. No marked point or trivialization of a Picard component is required.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X Y : Over S}
  [IsProper Y.hom] [GeometricallyIntegral Y.hom] [RelativeDimensionLE 1 Y.hom]
  (h : X ⟶ Y) [IsFinite h.left] [Flat h.left] {n : ℕ} (hn : ∀ y, h.left.finrank y = n)

/-- The pullback morphism from the degree-`d` Picard component to degree `n * d`. -/
def picardComponentPullback (d : ℤ)
    [HasPicardComponent Y.hom d] [HasPicardComponent X.hom (n * d)] :
    picardComponent Y.hom d ⟶ picardComponent X.hom (n * d) :=
  (picardComponentRepresentableBy Y.hom d).homOfNatTrans
    (picardComponentRepresentableBy X.hom (n * d))
    (relativePicardDegreeFppfSubfunctorPullback h hn d)

/-- On every test scheme, the morphism between represented components computes line-bundle
pullback under their representing equivalences. -/
@[simp↓]
theorem picardComponentRepresentableBy_homEquiv_comp_pullback {d : ℤ}
    [HasPicardComponent Y.hom d] [HasPicardComponent X.hom (n * d)]
    {T : Over S} (a : T ⟶ picardComponent Y.hom d) :
    ((picardComponentRepresentableBy X.hom (n * d)).homEquiv
        (a ≫ picardComponentPullback h hn d)).val =
      (relativePicardFppfSheafPullback h).hom.app (op T)
        ((picardComponentRepresentableBy Y.hom d).homEquiv a).val := by
  rw [picardComponentPullback, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans,
    relativePicardDegreeFppfSubfunctorPullback_app_val]

end TauCeti.AlgebraicGeometry
