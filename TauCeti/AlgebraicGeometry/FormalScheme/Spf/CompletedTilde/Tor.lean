/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivedTor
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedTilde.Basic
public import TauCeti.AlgebraicGeometry.FormalScheme.Tor
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.Algebra.Category.ModuleCat.AB

/-!
# Tor sheaves on a formal spectrum

Let `A` be a noetherian adic ring and `i : Spf A ⟶ Spec A` the canonical morphism. The functor
`M ↦ i^* M~` from `A`-modules to `𝒪`-modules on `Spf A`
(`TauCeti.FormalScheme.Spf.pullbackTilde`) is exact and monoidal, and sends free modules to free
modules. So it commutes with derived tensor products, and the Tor sheaves of `i^* M~` and `i^* N~`
are the sheaves associated with the `A`-modules `Tor_n^A(M, N)`. For finite modules `M` and `N` this
reads `Tor_n(M^Δ, N^Δ) ≅ Tor_n^A(M, N)^Δ`. Here `Tor` is taken over `A` itself, not over the
quotients of `A` by the powers of an ideal of definition.

## Main declarations

* `TauCeti.FormalScheme.Spf.pullbackTildeBraided`: `M ↦ i^* M~` is a braided monoidal functor.
* `TauCeti.FormalScheme.Spf.isIso_mapDerivedTensorComparison_pullbackTilde`: it commutes with
  derived tensor products.
* `TauCeti.FormalScheme.Spf.pullbackTildeTorIso`: `Tor_n(i^* M~, i^* N~) ≅ i^* (Tor_n^A(M, N))~`,
  natural in the `A`-modules `M` and `N`.
* `TauCeti.FormalScheme.Spf.completedTildeTorIso`: `Tor_n(M^Δ, N^Δ) ≅ Tor_n^A(M, N)^Δ`, natural in
  the finite `A`-modules `M` and `N`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.10.2 and
  10.10.8.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.
-/

public section

noncomputable section

universe w w' u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CochainComplex

namespace TauCeti.FormalScheme.Spf

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- The functor `M ↦ i^* M~` is braided monoidal, as a composite of such functors. -/
@[no_expose] instance pullbackTildeBraided : (pullbackTilde A).Braided :=
  letI := TauCeti.AlgebraicGeometry.tildeBraided (R := .of A)
  -- modules on the scheme `Spec A` and on it as a formal scheme are the same by definition
  letI : (Spec (.of A)).toFormalSchemeModulesEquiv.inverse.Braided :=
    inferInstanceAs (𝟭 (Spec (.of A)).Modules).Braided
  letI : (Modules.pullback (ofSpfToSpec A)).Braided :=
    SheafOfModules.pullbackBraided (toRingCatSheafHom (ofSpfToSpec A))
  inferInstanceAs (tilde.functor (.of A) ⋙ (Spec (.of A)).toFormalSchemeModulesEquiv.inverse ⋙
    Modules.pullback (ofSpfToSpec A)).Braided

variable {A} in
/-- The functor `M ↦ i^* M~` sends free modules to free modules. -/
def pullbackTildeFreeIso (I : Type u) :
    (pullbackTilde A).obj ((ModuleCat.free A).obj I) ≅ SheafOfModules.free I :=
  -- `M~` is the same module on the scheme `Spec A` and on it as a formal scheme, by definition
  (Modules.pullback (ofSpfToSpec A)).mapIso (tildeFinsupp (R := .of A) I) ≪≫
    SheafOfModules.pullbackObjFreeIso _ I

/-- The sheaves associated with free modules are flat. -/
instance preservesFiniteLimits_tensorLeft_pullbackTilde_free (I : Type u) :
    PreservesFiniteLimits
      (tensorLeft ((pullbackTilde A).obj ((ModuleCat.free A).obj I))) :=
  preservesFiniteLimits_of_natIso ((curriedTensor _).mapIso (pullbackTildeFreeIso I).symm)

variable [IsNoetherianRing A]

section Derived

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ofSpf A).Modules]

/-- **The functor `M ↦ i^* M~` commutes with derived tensor products**: the canonical comparison
`i^* K~ ⊗ᴸ i^* L~ ⟶ i^* (K ⊗ᴸ L)~` is an isomorphism. -/
instance isIso_mapDerivedTensorComparison_pullbackTilde :
    IsIso ((pullbackTilde A).mapDerivedTensorComparison
      (pullbackTilde A).mapCochainTensorCurriedIso.hom) :=
  have (M : ModuleCat.{u} A) : PreservesFiniteLimits (tensorLeft ((pullbackTilde A).obj
      ((CategoryTheory.forget (ModuleCat.{u} A) ⋙ ModuleCat.free A).obj M))) :=
    preservesFiniteLimits_tensorLeft_pullbackTilde_free A M
  (pullbackTilde A).isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map _ fun K ↦
    ⟨_, (kFlatResolutionNatTrans (CategoryTheory.forget (ModuleCat.{u} A) ⋙ ModuleCat.free A)
      (ModuleCat.adj A).counit).app K, inferInstance,
      (pullbackTilde A).isKFlat_map_kFlatResolution _ _ K, fun _ _ ↦ inferInstance⟩

/-- The isomorphism `Tor_n(i^* M~, i^* N~) ≅ i^* (H⁻ⁿ(M ⊗ᴸ N))~`, natural in the `A`-modules `M` and
`N`. For Mathlib's `Tor` of modules, see `pullbackTildeTorIso`. -/
def pullbackTildeDerivedTorIso (n : ℕ) :
    (((Functor.whiskeringLeft₂ _).obj (pullbackTilde A)).obj (pullbackTilde A)).obj
        (derivedTor _ n) ≅
      derivedTor _ n ⋙ (Functor.whiskeringRight _ _ _).obj (pullbackTilde A) :=
  (pullbackTilde A).mapDerivedTorIso (asIso ((pullbackTilde A).mapDerivedTensorComparison
    (pullbackTilde A).mapCochainTensorCurriedIso.hom)) n

/-- The isomorphism `Tor_n(i^* M~, i^* N~) ≅ i^* (H⁻ⁿ(M ⊗ᴸ N))~` is the one of an exact functor, for
the canonical comparison of derived tensor products. Its components are given by
`CategoryTheory.Functor.mapDerivedTorIso_hom_app_app`. -/
lemma pullbackTildeDerivedTorIso_def (n : ℕ) :
    pullbackTildeDerivedTorIso A n = (pullbackTilde A).mapDerivedTorIso
      (asIso ((pullbackTilde A).mapDerivedTensorComparison
        (pullbackTilde A).mapCochainTensorCurriedIso.hom)) n :=
  (rfl)

end Derived

variable [HasDerivedCategory.{w} (ofSpf A).Modules]

/-- **The Tor sheaves of the sheaves associated with modules**: for a noetherian adic ring `A`, the
isomorphism `Tor_n(i^* M~, i^* N~) ≅ i^* (Tor_n^A(M, N))~`, natural in the `A`-modules `M` and
`N`. -/
def pullbackTildeTorIso (n : ℕ) :
    (((Functor.whiskeringLeft₂ _).obj (pullbackTilde A)).obj (pullbackTilde A)).obj
        (derivedTor _ n) ≅
      Tor (ModuleCat.{u} A) n ⋙ (Functor.whiskeringRight _ _ _).obj (pullbackTilde A) :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} A)
  pullbackTildeDerivedTorIso A n ≪≫
    Functor.isoWhiskerRight (ModuleCat.derivedTorIsoTor A n) _

/-- The isomorphism `Tor_n(i^* M~, i^* N~) ≅ i^* (Tor_n^A(M, N))~` is `pullbackTildeDerivedTorIso`
followed by the comparison `ModuleCat.derivedTorIsoTor` of the two definitions of `Tor` over `A`. -/
lemma pullbackTildeTorIso_def (n : ℕ) :
    letI := HasDerivedCategory.standard (ModuleCat.{u} A)
    pullbackTildeTorIso A n = pullbackTildeDerivedTorIso A n ≪≫
      Functor.isoWhiskerRight (ModuleCat.derivedTorIsoTor A n) _ :=
  (rfl)

/-- **The Tor sheaves of coherent modules on a formal spectrum**: for a noetherian adic ring `A`,
the isomorphism `Tor_n(M^Δ, N^Δ) ≅ Tor_n^A(M, N)^Δ`, natural in the finite `A`-modules `M` and `N`.
It is an isomorphism of the underlying `𝒪`-modules, and `Tor_n^A(M, N)^Δ` is written as
`i^* (Tor_n^A(M, N))~`. -/
def completedTildeTorIso (n : ℕ) :
    (((Functor.whiskeringLeft₂ _).obj (completedTilde A)).obj (completedTilde A)).obj
        (Coh.tor (ofSpf A) n) ⋙ (Functor.whiskeringRight _ _ _).obj (Coh.ι (ofSpf A)) ≅
      (((Functor.whiskeringLeft₂ _).obj (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A))).obj
        (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A))).obj (Tor (ModuleCat.{u} A) n) ⋙
          (Functor.whiskeringRight _ _ _).obj (pullbackTilde A) :=
  -- `completedTilde A` and `Coh.tor` are by definition `pullbackTilde A` and `derivedTor` on the
  -- underlying modules
  (((Functor.whiskeringLeft₂ _).obj (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A))).obj
    (forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A))).mapIso (pullbackTildeTorIso A n)

@[simp]
lemma completedTildeTorIso_hom_app_app (n : ℕ) (M N : FGModuleCat.{u} A) :
    ((completedTildeTorIso A n).hom.app M).app N =
      ((pullbackTildeTorIso A n).hom.app M.obj).app N.obj :=
  (rfl)

@[simp]
lemma completedTildeTorIso_inv_app_app (n : ℕ) (M N : FGModuleCat.{u} A) :
    ((completedTildeTorIso A n).inv.app M).app N =
      ((pullbackTildeTorIso A n).inv.app M.obj).app N.obj :=
  (rfl)

end TauCeti.FormalScheme.Spf
