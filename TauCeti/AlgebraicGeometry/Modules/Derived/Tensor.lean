/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.DerivedTensor
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# The derived tensor product on `D(𝒪_X)`

For a scheme `X`, the K-flat complexes of `𝒪_X`-modules form a left derivability structure
(`TauCeti.AlgebraicGeometry.Coherent.isLeftDerivabilityStructure_kFlat_localizerMorphism`), so
the derived tensor product `TauCeti.derivedTensor X.Modules` exists on the unbounded derived
category `D(𝒪_X)`, stated on `X.Modules` itself rather than on the unfolded category of sheaves of
modules over `X.ringCatSheaf`.

Pullback along a flat morphism `f : X ⟶ Y`, for instance an open immersion, is exact, and the
functor `f^* : D(𝒪_Y) ⥤ D(𝒪_X)` it induces commutes with derived tensor products
(`AlgebraicGeometry.Scheme.Modules.pullbackDerivedTensorIso`). No quasi-coherence or boundedness is
assumed.

## References

* [Stacks Project, Lemma 20.27.3](https://stacks.math.columbia.edu/tag/079U)
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe w₁ w₂ u

namespace TauCeti.AlgebraicGeometry.Coherent

variable (X : Scheme.{u})

/-- K-flat complexes of `𝒪_X`-modules form a left derivability structure, so the derived tensor
product exists on `D(𝒪_X)`. This is the site-level instance for the structure sheaf of `X`. -/
instance isLeftDerivabilityStructure_kFlat_localizerMorphism :
    (CochainComplex.KFlat.localizerMorphism X.Modules).IsLeftDerivabilityStructure :=
  CochainComplex.KFlat.instIsLeftDerivabilityStructureLocalizerMorphismSheafOfModules
    (R := X.sheaf)

/-- Every `𝒪_X`-module has a flat, K-flat resolution in nonpositive degrees. This is the site-level
instance for the structure sheaf of `X`. -/
instance hasFlatResolutions_modules : HasFlatResolutions X.Modules :=
  hasFlatResolutions_sheafOfModules (R := X.sheaf)

end TauCeti.AlgebraicGeometry.Coherent

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [dX : HasDerivedCategory.{w₁} X.Modules]
  [dY : HasDerivedCategory.{w₂} Y.Modules] (f : X ⟶ Y) [Flat f]

/-- For a flat morphism `f`, the canonical comparison `f^* K ⊗ᴸ f^* L ⟶ f^* (K ⊗ᴸ L)` is an
isomorphism. -/
instance isIso_mapDerivedTensorComparison_pullback :
    IsIso ((pullback f).mapDerivedTensorComparison (pullback f).mapCochainTensorCurriedIso.hom) :=
  -- `X.Modules` is by definition the category of sheaves of modules over `X.sheaf`, so this is the
  -- instance for ringed spaces.
  @TauCeti.SheafOfModules.isIso_mapDerivedTensorComparison_pullback _ _ Y.sheaf X.sheaf _
    f.toRingCatSheafHom (preservesFiniteLimits_pullback_of_flat f) dY dX

/-- **Flat pullback commutes with derived tensor products**: the isomorphism
`f^* K ⊗ᴸ f^* L ≅ f^* (K ⊗ᴸ L)`, natural in the objects `K` and `L` of `D(𝒪_Y)`. -/
def pullbackDerivedTensorIso :
    (pullback f).derivedTensorOfMap ≅ (pullback f).mapDerivedTensor :=
  asIso ((pullback f).mapDerivedTensorComparison (pullback f).mapCochainTensorCurriedIso.hom)

/-- The isomorphism `f^* K ⊗ᴸ f^* L ≅ f^* (K ⊗ᴸ L)` is the canonical derived tensor comparison. -/
@[simp]
lemma pullbackDerivedTensorIso_hom :
    (pullbackDerivedTensorIso f).hom =
      (pullback f).mapDerivedTensorComparison (pullback f).mapCochainTensorCurriedIso.hom :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules
