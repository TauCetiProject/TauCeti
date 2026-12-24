/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying

/-!
# Points of projective space with given homogeneous coordinates

For a finite type `I`, the projective bundle `P(𝒪_S^I)` of the free module on `I` over a scheme
`S` is projective space over `S` with homogeneous coordinates indexed by `I`; it is projective
over `S` (`TauCeti.AlgebraicGeometry.ProjectiveBundles.isProjective_projection_free`).

For a morphism `f : T ⟶ S` and global functions `v : I → Γ(T, ⊤)` with no common zero
(`⨆ i, T.basicOpen (v i) = ⊤`), the map `f^* 𝒪_S^I ≅ 𝒪_T^I ⟶ 𝒪_T` sending the `i`-th basis
section to `v i` is an epimorphism onto the structure sheaf
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.epi_coordQuotient`), so main's
`projectiveBundle.classifyingMap` gives the point `projectiveBundle.ofCoords f v hv : T ⟶ P(𝒪_S^I)`
over `f` with homogeneous coordinates `v` (`projectiveBundle.ofCoords_projection`).

## Main definitions

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.structureSheaf X`: the structure sheaf `𝒪_X` as an
  invertible sheaf.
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

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry

universe u

/-- The structure sheaf `𝒪_X`, as an invertible sheaf. -/
def InvertibleSheaf.structureSheaf (X : Scheme.{u}) : InvertibleSheaf X :=
  ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩

/-- The underlying module of `InvertibleSheaf.structureSheaf X` is `𝒪_X`. -/
@[simp]
lemma InvertibleSheaf.structureSheaf_obj (X : Scheme.{u}) :
    (InvertibleSheaf.structureSheaf X).obj = SheafOfModules.unit X.ringCatSheaf :=
  -- the definition of `structureSheaf`
  (rfl)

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

/-- The map `f^* 𝒪_S^I ≅ 𝒪_T^I ⟶ 𝒪_T` sending the `i`-th basis section to the function `v i`. -/
def coordQuotient (v : I → Γ(T, ⊤)) :
    ((QuasicoherentSheaf.pullback f).obj (QuasicoherentSheaf.free S I)).obj ⟶
      (InvertibleSheaf.structureSheaf T).obj :=
  eqToHom (QuasicoherentSheaf.pullback_obj_obj f _) ≫
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom ≫
    (SheafOfModules.freeHomEquiv _).symm fun i ↦
      (InvertibleSheaf.structureSheaf T).obj.sectionsEquivTop.symm
        (show Γ(SheafOfModules.unit T.ringCatSheaf, ⊤) from v i)

/-- If the functions `v i` have no common zero, `coordQuotient f v` is an epimorphism. -/
theorem epi_coordQuotient {v : I → Γ(T, ⊤)} (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    Epi (coordQuotient f v) := by
  have : Epi ((SheafOfModules.freeHomEquiv _).symm fun i ↦
      (InvertibleSheaf.structureSheaf T).obj.sectionsEquivTop.symm
        (show Γ(SheafOfModules.unit T.ringCatSheaf, ⊤) from v i)) := by
    refine epi_freeHomEquiv_symm_of_iSup_nonvanishingLocus_eq_top _ ?_
    simpa only [InvertibleSheaf.structureSheaf, Scheme.Modules.nonvanishingLocus_unit]
      using hv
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
  @classifyingMap _ _ f _ (InvertibleSheaf.structureSheaf T) (coordQuotient f v)
    (epi_coordQuotient f hv)

/-- The point with homogeneous coordinates `v` lies over `f`. -/
@[reassoc (attr := simp)]
theorem ofCoords_projection (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    ofCoords f v hv ≫ projection S _ = f :=
  @classifyingMap_projection _ _ f _ (InvertibleSheaf.structureSheaf T) (coordQuotient f v)
    (epi_coordQuotient f hv)

end projectiveBundle

end ProjectiveBundles

end TauCeti.AlgebraicGeometry
