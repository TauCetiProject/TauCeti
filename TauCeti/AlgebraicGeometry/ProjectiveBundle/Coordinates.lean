/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.LinearCombination
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying

/-!
# Points of projective space with given homogeneous coordinates

For a finite type `I`, the projective bundle `P(𝒪_S^I)` of the free module on `I` over a scheme
`S` is projective space over `S` with homogeneous coordinates indexed by `I`; it is projective
over `S` (`TauCeti.AlgebraicGeometry.ProjectiveBundles.isProjective_projection_free`).

For a morphism `f : T ⟶ S` and global functions `v : I → Γ(T, ⊤)` with no common zero
(`⨆ i, T.basicOpen (v i) = ⊤`), the map `f^* 𝒪_S^I ≅ 𝒪_T^I ⟶ 𝒪_T` sending the `i`-th basis
section to `v i`, main's `Scheme.Modules.linearCombination v`, is an epimorphism onto the trivial
line bundle `𝟙_ (InvertibleSheaf T)` (main's `Scheme.Modules.epi_linearCombination`, in
`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.epi_coordQuotient`), so main's
`projectiveBundle.classifyingMap` gives the point `projectiveBundle.ofCoords f v hv : T ⟶ P(𝒪_S^I)`
over `f` with homogeneous coordinates `v` (`projectiveBundle.ofCoords_projection`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.coordQuotient f v`: the map
  `f^* 𝒪_S^I ⟶ 𝒪_T` with coordinates `v`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.ofCoords f v hv`: the point of
  `P(𝒪_S^I)` over `f` with homogeneous coordinates `v`.

## Attribution

`ofCoords` plays the role of `New.Variety.exists_isHomogeneousCoords` for `ProjSpace` in
`src/Lib/General/Geometry/ProjectiveSpace.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where projective space is a scheme over `ℤ`
with a chosen hyperplane bundle and points are given by homogeneous coordinates for it.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

namespace ProjectiveBundles

open projectiveBundle

variable (S : Scheme.{u}) (I : Type u) [Finite I]

/-- Projective space `P(𝒪_S^I)` over `S` is projective over `S`. Main's instance for the
projective bundle of a finite-type module is not found here by instance search, as the
quasi-coherence of `𝒪_S^I` comes from `QuasicoherentSheaf.free`. -/
instance isProjective_projection_free :
    IsProjective (projection S (QuasicoherentSheaf.free S I).obj) :=
  ⟨⟨QuasicoherentSheaf.free S I, inferInstance, 𝟙 _, inferInstance, Category.id_comp _⟩⟩

namespace projectiveBundle

variable {S I} {T : Scheme.{u}} (f : T ⟶ S)

/-- The map `f^* 𝒪_S^I ≅ 𝒪_T^I ⟶ 𝒪_T` sending the `i`-th basis section to the function `v i`:
main's `Scheme.Modules.linearCombination v` after the identification of `f^* 𝒪_S^I` with
`𝒪_T^I`. Its target is the trivial line bundle `𝟙_ (InvertibleSheaf T)`, whose underlying sheaf is
`𝒪_T`. -/
def coordQuotient (v : I → Γ(T, ⊤)) :
    ((QuasicoherentSheaf.pullback f).obj (QuasicoherentSheaf.free S I)).obj ⟶
      (𝟙_ (InvertibleSheaf T)).obj :=
  eqToHom (QuasicoherentSheaf.pullback_obj_obj f _) ≫
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom ≫
    Scheme.Modules.linearCombination v

/-- If the functions `v i` have no common zero, `coordQuotient f v` is an epimorphism. -/
theorem epi_coordQuotient {v : I → Γ(T, ⊤)} (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    Epi (coordQuotient f v) := by
  have := Scheme.Modules.epi_linearCombination v hv
  -- The composite is taken in `T.Modules`; its first two factors are isomorphisms.
  change @Epi T.Modules _ _ _ _
  exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom
    (eqToIso (QuasicoherentSheaf.pullback_obj_obj f _))))
    (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)) this)

/-- **The point of projective space with homogeneous coordinates `v`.** For functions
`v : I → Γ(T, ⊤)` with no common zero, the morphism `T ⟶ P(𝒪_S^I)` over `f` classifying the
invertible quotient `coordQuotient f v` of `f^* 𝒪_S^I`. -/
def ofCoords (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    T ⟶ projectiveBundle S (QuasicoherentSheaf.free S I).obj :=
  @classifyingMap _ _ f _ (𝟙_ (InvertibleSheaf T)) (coordQuotient f v)
    (epi_coordQuotient f hv)

/-- The point with homogeneous coordinates `v` lies over `f`. -/
@[reassoc (attr := simp)]
theorem ofCoords_projection (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    ofCoords f v hv ≫ projection S _ = f :=
  @classifyingMap_projection _ _ f _ (𝟙_ (InvertibleSheaf T)) (coordQuotient f v)
    (epi_coordQuotient f hv)

end projectiveBundle

end ProjectiveBundles

end TauCeti.AlgebraicGeometry
