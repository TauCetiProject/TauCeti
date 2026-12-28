/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Perfect
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# The points of a perfect scheme over perfect algebras

Let `p` be a prime and `R` a commutative ring. A scheme `X` over `R` has a functor of points on the
perfect `R`-algebras of characteristic `p`. If `X` itself is perfect, the ring of functions on an
open `U` of `X` is an object of the category of perfect `R`-algebras, and if `U` is affine, its
inclusion is a point of `X` with values in this ring. These points are compatible with restriction
to smaller affine opens, so an isomorphism of the functor of points of `X` with another functor `F`
gives compatible elements of `F(Γ(X, U))`: the restrictions of the universal element of `F`.

## Main definitions

* `TauCeti.CommAlgCat.perfectPointsFunctor p R`: the functor of points of schemes over `R`, on
  perfect `R`-algebras.
* `CategoryTheory.Over.perfectSectionsAlg X U`: the ring `Γ(X, U)` as a perfect `R`-algebra.
* `CategoryTheory.Over.perfectSectionsAlgMap X h`: restriction of functions for `V ≤ U`, as a
  map of perfect `R`-algebras.
* `CategoryTheory.Over.perfectAffineOpenPoint X hU`: the inclusion of `U`, as a point of `X`
  with values in `Γ(X, U)`.

## Main results

* `CategoryTheory.Over.map_perfectSectionsAlgMap_perfectAffineOpenPoint`: these points are
  compatible with restriction.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §3.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite CommAlgCat TauCeti.CommAlgCat

universe u

namespace TauCeti.CommAlgCat

variable (p : ℕ) (R : Type u) [CommRing R]

/-- The functor sending a scheme over `R` to its functor of points on perfect `R`-algebras of
characteristic `p`. -/
noncomputable abbrev perfectPointsFunctor :
    Over (Spec (CommRingCat.of R)) ⥤ PerfectFpAlgCat.{u} p R ⥤ Type u :=
  algebraPointsFunctor R ⋙ (Functor.whiskeringLeft _ _ _).obj (isPerfectFpAlgebra p).ι

end TauCeti.CommAlgCat

namespace CategoryTheory.Over

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (X : Over (Spec (CommRingCat.of R)))
  [Scheme.IsPerfect X.left p]

/-- The ring of functions on an open of a perfect scheme over `R`, as a perfect `R`-algebra. -/
noncomputable abbrev perfectSectionsAlg (U : X.left.Opens) : PerfectFpAlgCat.{u} p R :=
  letI := X.hom.sectionsAlgebra U
  ⟨.of R Γ(X.left, U), isPerfectFpAlgebra_iff.2 ⟨inferInstanceAs (PerfectRing Γ(X.left, U) p),
    Scheme.natCast_app_eq_zero (Scheme.IsPerfect.natCast_eq_zero (X := X.left)) U⟩⟩

/-- Restriction of functions between opens of a perfect scheme over `R`, as a map of perfect
`R`-algebras. -/
noncomputable def perfectSectionsAlgMap {U V : X.left.Opens} (h : V ≤ U) :
    perfectSectionsAlg (p := p) X U ⟶ perfectSectionsAlg X V :=
  letI := X.hom.sectionsAlgebra U
  letI := X.hom.sectionsAlgebra V
  ObjectProperty.homMk (ofHom (X.hom.resₐ h))

/-- The ring map underlying `perfectSectionsAlgMap X h` is restriction of functions. -/
@[simp]
theorem perfectSectionsAlgMap_hom_hom {U V : X.left.Opens} (h : V ≤ U) :
    ((perfectSectionsAlgMap (p := p) X h).hom.hom : Γ(X.left, U) →+* Γ(X.left, V)) =
      (X.left.presheaf.map (homOfLE h).op).hom :=
  X.hom.resₐ_toRingHom h

/-- The inclusion of an affine open `U`, as a point of `X` with values in `Γ(X, U)`. -/
noncomputable def perfectAffineOpenPoint {U : X.left.Opens} (hU : IsAffineOpen U) :
    ((perfectPointsFunctor p R).obj X).obj (perfectSectionsAlg X U) :=
  Over.homMk hU.fromSpec (X.hom.fromSpec_toSpec hU)

/-- The morphism of schemes underlying `perfectAffineOpenPoint X hU`. -/
@[simp]
theorem perfectAffineOpenPoint_left {U : X.left.Opens} (hU : IsAffineOpen U) :
    Over.Hom.left (perfectAffineOpenPoint (p := p) X hU) = hU.fromSpec :=
  (rfl)

/-- Restriction to `V ≤ U` sends the inclusion of `U` to the inclusion of `V`. -/
theorem map_perfectSectionsAlgMap_perfectAffineOpenPoint {U V : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) :
    ((perfectPointsFunctor p R).obj X).map (X.perfectSectionsAlgMap h)
        (X.perfectAffineOpenPoint hU) =
      X.perfectAffineOpenPoint hV :=
  -- By definition the functor of points acts by precomposition with maps of spectra.
  Over.OverMorphism.ext <|
    (congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec)
      (perfectSectionsAlgMap_hom_hom (p := p) X h)).trans (hU.map_fromSpec hV (homOfLE h).op)

end CategoryTheory.Over
