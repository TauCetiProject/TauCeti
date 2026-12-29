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
bijection `Hom(L, a_f K) ≃ Hom(Rf_* L, K)` to an isomorphism of derived Hom complexes of abelian
groups

`RHom_X(L, a_f K) ≅ RHom_Y(Rf_* L, K)` in `D(ℤ)`,

`AlgebraicGeometry.Scheme.Hom.globalDuality`. The map applies the pushforward `f_*` to the Hom
complex between K-injective replacements and composes with the trace `Rf_* a_f K ⟶ K`. On
`n`-th cohomology it is the adjunction bijection
`Hom(L, (a_f K)[n]) ≃ Hom(Rf_* L, K[n])`
(`AlgebraicGeometry.Scheme.Hom.derivedHomHomologyLinearEquiv_globalDuality_hom`).

## References

* [Stacks Project, Lemma 48.3.6](https://stacks.math.columbia.edu/tag/0A9Q), of which global
  duality is the form on global sections.
-/

public section

noncomputable section

open CategoryTheory Opposite DerivedCategory TauCeti TauCeti.AlgebraicGeometry.Coherent

universe w u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{u} X.Modules]
  [HasDerivedCategory.{u} Y.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} ℤ)]
  (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [CompactSpace X] [QuasiSeparatedSpace X]

/-- **Global duality.** For `L ∈ D_QCoh(𝒪_X)` and `K ∈ D_QCoh(𝒪_Y)`, the trace
`Rf_* a_f K ⟶ K` induces an isomorphism of derived Hom complexes
`RHom_X(L, a_f K) ≅ RHom_Y(Rf_* L, K)`. -/
def globalDuality (L : (DQCoh X).FullSubcategory) (K : (DQCoh Y).FullSubcategory) :
    ((derivedHom ℤ X.Modules).obj (op L.obj)).obj (f.pushforwardRightAdjoint.obj K).obj ≅
      ((derivedHom ℤ Y.Modules).obj (op (f.totalDirectImage.obj L.obj))).obj K.obj :=
  derivedHomAdjunctionIso ℤ (Scheme.Modules.pushforward f) f.pushforwardRightAdjointAdjunction L K

/-- Global duality is the map `RHom_X(L, a_f K) ⟶ RHom_Y(Rf_* L, Rf_* a_f K)` induced by `Rf_*`,
followed by the trace `Rf_* a_f K ⟶ K`. -/
lemma globalDuality_hom (L : (DQCoh X).FullSubcategory) (K : (DQCoh Y).FullSubcategory) :
    (f.globalDuality L K).hom =
      derivedHomRightDerivedFunctorMap ℤ (Scheme.Modules.pushforward f) L.obj
          (f.pushforwardRightAdjoint.obj K).obj ≫
        ((derivedHom ℤ Y.Modules).obj (op (f.totalDirectImage.obj L.obj))).map
          ((DQCoh Y).ι.map (f.pushforwardTrace.app K)) := by
  rw [← pushforwardRightAdjointAdjunction_counit]
  exact derivedHomAdjunctionIso_hom ℤ _ _ L K

/-- On `n`-th cohomology, global duality sends `g : L ⟶ (a_f K)[n]` to `Rf_* g` followed by the
commutation of `Rf_*` with the shift and the shifted trace `Rf_* (a_f K)[n] ⟶ K[n]`. -/
theorem derivedHomHomologyLinearEquiv_globalDuality_hom (L : (DQCoh X).FullSubcategory)
    (K : (DQCoh Y).FullSubcategory) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{u} ℤ) n).obj
      (((derivedHom ℤ X.Modules).obj (op L.obj)).obj (f.pushforwardRightAdjoint.obj K).obj)) :
    derivedHomHomologyLinearEquiv ℤ _ _ n
        (((homologyFunctor _ n).map (f.globalDuality L K).hom).hom z) =
      f.totalDirectImage.map (derivedHomHomologyLinearEquiv ℤ _ _ n z) ≫
        (f.totalDirectImage.commShiftIso n).hom.app _ ≫
          ((DQCoh Y).ι.map (f.pushforwardTrace.app K))⟦n⟧' := by
  rw [globalDuality_hom, Functor.map_comp, ModuleCat.comp_apply,
    derivedHomHomologyLinearEquiv_naturality_right,
    derivedHomHomologyLinearEquiv_derivedHomRightDerivedFunctorMap, Category.assoc]

end AlgebraicGeometry.Scheme.Hom
