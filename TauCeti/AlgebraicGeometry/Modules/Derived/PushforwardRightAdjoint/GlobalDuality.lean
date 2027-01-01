/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom.RightDerivedFunctor
public import TauCeti.AlgebraicGeometry.Modules.Derived.PushforwardRightAdjoint

/-!
# Global duality for the right adjoint of total direct image

For a quasi-compact quasi-separated morphism `f : X ⟶ Y` with quasi-compact quasi-separated
source, let `a_f` be the right adjoint of `Rf_*` on `D_QCoh`
(`AlgebraicGeometry.Scheme.Hom.pushforwardRightAdjoint`). Global duality upgrades the adjunction
bijection `Hom(L, a_f K) ≃ Hom(Rf_* L, K)` to an isomorphism of derived Hom complexes

`RHom_X(L, a_f K) ≅ RHom_Y(Rf_* L, K)` in `D(R)`,

`AlgebraicGeometry.Scheme.Hom.globalDuality`, for any ring `R` over which the categories of
`𝒪`-modules and the pushforward `f_*` are linear; for `R = ℤ` it is an isomorphism of complexes of
abelian groups. The map applies the pushforward `f_*` to the Hom complex between K-injective
replacements and composes with the trace `Rf_* a_f K ⟶ K`. On `n`-th cohomology it is the
adjunction bijection `Hom(L, (a_f K)[n]) ≃ Hom(Rf_* L, K[n])`
(`AlgebraicGeometry.Scheme.Hom.derivedHomHomologyLinearEquiv_globalDuality_hom`), and it is
natural in `L` and `K` (`AlgebraicGeometry.Scheme.Hom.globalDuality_hom_naturality_left`,
`AlgebraicGeometry.Scheme.Hom.globalDuality_hom_naturality_right`).

## References

* [Stacks Project, Lemma 48.3.6](https://stacks.math.columbia.edu/tag/0A9Q), of which global
  duality is the form on global sections.
-/

public section

noncomputable section

open CategoryTheory Opposite DerivedCategory TauCeti TauCeti.AlgebraicGeometry.Coherent

universe w w' u

namespace AlgebraicGeometry.Scheme.Hom

variable (R : Type w') [Ring R] {X Y : Scheme.{u}} [Linear R X.Modules] [Linear R Y.Modules]
  [HasDerivedCategory.{u} X.Modules] [HasDerivedCategory.{u} Y.Modules]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (f : X ⟶ Y) [(Scheme.Modules.pushforward f).Linear R] [QuasiCompact f] [QuasiSeparated f]
  [CompactSpace X] [QuasiSeparatedSpace X]

/-- **Global duality.** For `L ∈ D_QCoh(𝒪_X)` and `K ∈ D_QCoh(𝒪_Y)`, the trace
`Rf_* a_f K ⟶ K` induces an isomorphism of derived Hom complexes
`RHom_X(L, a_f K) ≅ RHom_Y(Rf_* L, K)` in `D(R)`. -/
def globalDuality (L : (DQCoh X).FullSubcategory) (K : (DQCoh Y).FullSubcategory) :
    ((derivedHom R X.Modules).obj (op L.obj)).obj (f.pushforwardRightAdjoint.obj K).obj ≅
      ((derivedHom R Y.Modules).obj (op (f.totalDirectImage.obj L.obj))).obj K.obj :=
  derivedHomAdjunctionIso R (Scheme.Modules.pushforward f) f.pushforwardRightAdjointAdjunction L K

/-- Global duality is the map `RHom_X(L, a_f K) ⟶ RHom_Y(Rf_* L, Rf_* a_f K)` induced by `Rf_*`,
followed by the trace `Rf_* a_f K ⟶ K`. -/
lemma globalDuality_hom (L : (DQCoh X).FullSubcategory) (K : (DQCoh Y).FullSubcategory) :
    (f.globalDuality R L K).hom =
      derivedHomRightDerivedFunctorMap R (Scheme.Modules.pushforward f) L.obj
          (f.pushforwardRightAdjoint.obj K).obj ≫
        ((derivedHom R Y.Modules).obj (op (f.totalDirectImage.obj L.obj))).map
          ((DQCoh Y).ι.map (f.pushforwardTrace.app K)) := by
  rw [← pushforwardRightAdjointAdjunction_counit]
  exact derivedHomAdjunctionIso_hom R _ _ L K

/-- Global duality is natural in `L`. -/
@[reassoc]
theorem globalDuality_hom_naturality_left {L L' : (DQCoh X).FullSubcategory} (φ : L' ⟶ L)
    (K : (DQCoh Y).FullSubcategory) :
    ((derivedHom R X.Modules).map ((DQCoh X).ι.map φ).op).app
        (f.pushforwardRightAdjoint.obj K).obj ≫ (f.globalDuality R L' K).hom =
      (f.globalDuality R L K).hom ≫
        ((derivedHom R Y.Modules).map (f.totalDirectImage.map ((DQCoh X).ι.map φ)).op).app K.obj :=
  derivedHomAdjunctionIso_hom_naturality_left R _ _ φ K

/-- Global duality is natural in `K`. -/
@[reassoc]
theorem globalDuality_hom_naturality_right (L : (DQCoh X).FullSubcategory)
    {K K' : (DQCoh Y).FullSubcategory} (κ : K ⟶ K') :
    ((derivedHom R X.Modules).obj (op L.obj)).map
        ((DQCoh X).ι.map (f.pushforwardRightAdjoint.map κ)) ≫ (f.globalDuality R L K').hom =
      (f.globalDuality R L K).hom ≫
        ((derivedHom R Y.Modules).obj (op (f.totalDirectImage.obj L.obj))).map
          ((DQCoh Y).ι.map κ) :=
  derivedHomAdjunctionIso_hom_naturality_right R _ _ L κ

/-- On `n`-th cohomology, global duality sends `g : L ⟶ (a_f K)[n]` to `Rf_* g` followed by the
commutation of `Rf_*` with the shift and the shifted trace `Rf_* (a_f K)[n] ⟶ K[n]`. -/
theorem derivedHomHomologyLinearEquiv_globalDuality_hom (L : (DQCoh X).FullSubcategory)
    (K : (DQCoh Y).FullSubcategory) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{u} R) n).obj
      (((derivedHom R X.Modules).obj (op L.obj)).obj (f.pushforwardRightAdjoint.obj K).obj)) :
    derivedHomHomologyLinearEquiv R _ _ n
        (((homologyFunctor _ n).map (f.globalDuality R L K).hom).hom z) =
      f.totalDirectImage.map (derivedHomHomologyLinearEquiv R _ _ n z) ≫
        (f.totalDirectImage.commShiftIso n).hom.app _ ≫
          ((DQCoh Y).ι.map (f.pushforwardTrace.app K))⟦n⟧' := by
  rw [← pushforwardRightAdjointAdjunction_counit]
  exact derivedHomHomologyLinearEquiv_derivedHomAdjunctionIso_hom R _ _ L K n z

end AlgebraicGeometry.Scheme.Hom
