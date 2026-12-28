/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Cover
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Skyscraper
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivedTor
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Map
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.CategoryTheory.Monoidal.Limits

/-!
# Tor sheaves of modules

## Finite locally free modules

Let `R` be a sheaf of commutative rings on a small site with pullbacks, and let `F` and `G` be
sheaves of `R`-modules. If `F` or `G` is finite locally free, then `Tor_n(F, G)` vanishes for
`n > 0` (`SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_left`,
`SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_right`), because finite locally free
modules are flat.

## Stalks

Let `R` be a sheaf of commutative rings on a topological space `X`. Taking stalks at a point `x` is
an exact monoidal functor which sends flat sheaves of modules to flat `R_x`-modules, so it commutes
with derived tensor products, and the stalk of `Tor_n(F, G)` at `x` is `Tor_n(F_x, G_x)` over `R_x`.
Hence `Tor_n(F, G)` vanishes if and only if all `Tor_n(F_x, G_x)` do. This is the case if `n` is
larger than the projective dimensions of all stalks of `F`, or of all stalks of `G`.

* `SheafOfModules.isIso_mapDerivedTensorComparison_stalkFunctor`: the canonical comparison
  `M_x ⊗ᴸ N_x ⟶ (M ⊗ᴸ N)_x` is an isomorphism.
* `SheafOfModules.stalkDerivedTorIso`: the isomorphism `Tor_n(F_x, G_x) ≅ Tor_n(F, G)_x`, natural in
  `F` and `G`.
* `SheafOfModules.isZero_derivedTor_iff_forall_isZero_Tor_stalkFunctor`: the criterion for
  vanishing.
* `SheafOfModules.isZero_derivedTor_of_forall_hasProjectiveDimensionLE_left`,
  `SheafOfModules.isZero_derivedTor_of_forall_hasProjectiveDimensionLE_right`: the vanishing above
  the projective dimensions of the stalks.
-/

public section

universe u w w'

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

variable {C : Type u} [SmallCategory C] [HasPullbacks C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, (J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- `Tor_{n+1}(F, G)` vanishes if `F` is finite locally free. -/
lemma _root_.SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_left
    {F : SheafOfModules.{u} (ringCatSheaf R)} (hF : isFiniteLocallyFree (ringCatSheaf R) F)
    (G : SheafOfModules.{u} (ringCatSheaf R)) (n : ℕ) :
    IsZero (((derivedTor _ (n + 1)).obj F).obj G) :=
  have := preservesLimits_tensorLeft_of_isFiniteLocallyFree F hF
  isZero_derivedTor_succ_of_flat_left F G n

/-- `Tor_{n+1}(F, G)` vanishes if `G` is finite locally free. -/
lemma _root_.SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_right
    (F : SheafOfModules.{u} (ringCatSheaf R)) {G : SheafOfModules.{u} (ringCatSheaf R)}
    (hG : isFiniteLocallyFree (ringCatSheaf R) G) (n : ℕ) :
    IsZero (((derivedTor _ (n + 1)).obj F).obj G) :=
  have := preservesLimits_tensorLeft_of_isFiniteLocallyFree G hG
  isZero_derivedTor_succ_of_flat_right F G n

end TauCeti.SheafOfModules

noncomputable section Stalk

namespace SheafOfModules

open TauCeti TauCeti.SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)

variable {R} in
/-- The free cover of a sheaf of modules is flat, as a coproduct of free sheaves of modules on
representable sheaves. -/
instance preservesFiniteLimits_tensorLeft_freeYonedaCover
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft M.freeYonedaCover) :=
  (coproductIsCoproduct _).preservesFiniteLimits_tensorLeft fun s ↦
    preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj s.as.1

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

section Derived

variable [HasDerivedCategory.{w'}
  (ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x))]

/-- **Stalks commute with derived tensor products**: the canonical comparison
`M_x ⊗ᴸ N_x ⟶ (M ⊗ᴸ N)_x` is an isomorphism. -/
instance isIso_mapDerivedTensorComparison_stalkFunctor :
    IsIso ((stalkFunctor R x).mapDerivedTensorComparison
      (stalkFunctor R x).mapCochainTensorCurriedIso.hom) :=
  (stalkFunctor R x).isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map _ fun K ↦
    ⟨_, CochainComplex.kFlatResolution.π _ freeYonedaCoverπ K, inferInstance,
      (stalkFunctor R x).isKFlat_map_kFlatResolution _ _ K, fun _ _ ↦ inferInstance⟩

/-- **The stalks of the Tor sheaves**: the isomorphism `Tor_n(F_x, G_x) ≅ Tor_n(F, G)_x`, natural in
the sheaves of modules `F` and `G`. -/
def stalkDerivedTorIso (n : ℕ) :
    (((Functor.whiskeringLeft₂ _).obj (stalkFunctor R x)).obj (stalkFunctor R x)).obj
        (derivedTor _ n) ≅
      derivedTor _ n ⋙ (Functor.whiskeringRight _ _ _).obj (stalkFunctor R x) :=
  (stalkFunctor R x).mapDerivedTorIso (asIso ((stalkFunctor R x).mapDerivedTensorComparison
    (stalkFunctor R x).mapCochainTensorCurriedIso.hom)) n

/-- The isomorphism `Tor_n(F_x, G_x) ≅ Tor_n(F, G)_x` is the one of an exact functor, for the
canonical comparison of derived tensor products. Its components are given by
`CategoryTheory.Functor.mapDerivedTorIso_hom_app_app`. -/
lemma stalkDerivedTorIso_def (n : ℕ) :
    stalkDerivedTorIso R x n = (stalkFunctor R x).mapDerivedTorIso
      (asIso ((stalkFunctor R x).mapDerivedTensorComparison
        (stalkFunctor R x).mapCochainTensorCurriedIso.hom)) n :=
  (rfl)

end Derived

/-- **The stalks of the Tor sheaves**, in terms of Mathlib's `Tor` of modules: the isomorphism
`Tor_n^{R_x}(F_x, G_x) ≅ Tor_n(F, G)_x`, natural in the sheaves of modules `F` and `G`. -/
def stalkTorIso (n : ℕ) :
    (((Functor.whiskeringLeft₂ _).obj (stalkFunctor R x)).obj (stalkFunctor R x)).obj
        (Tor (ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)) n) ≅
      derivedTor _ n ⋙ (Functor.whiskeringRight _ _ _).obj (stalkFunctor R x) :=
  letI := HasDerivedCategory.standard
    (ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x))
  (((Functor.whiskeringLeft₂ _).obj (stalkFunctor R x)).obj (stalkFunctor R x)).mapIso
    (ModuleCat.derivedTorIsoTor _ n).symm ≪≫ stalkDerivedTorIso R x n

/-- The isomorphism `Tor_n^{R_x}(F_x, G_x) ≅ Tor_n(F, G)_x` is `stalkDerivedTorIso`, preceded by the
comparison `ModuleCat.derivedTorIsoTor` of the two definitions of `Tor` over `R_x`. -/
lemma stalkTorIso_def (n : ℕ) :
    letI := HasDerivedCategory.standard
      (ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x))
    stalkTorIso R x n =
      (((Functor.whiskeringLeft₂ _).obj (stalkFunctor R x)).obj (stalkFunctor R x)).mapIso
        (ModuleCat.derivedTorIsoTor _ n).symm ≪≫ stalkDerivedTorIso R x n :=
  (rfl)

variable {R} (F G : SheafOfModules.{u} (ringCatSheaf R)) {d n : ℕ}

/-- The sheaf `Tor_n(F, G)` is zero if and only if `Tor_n(F_x, G_x)` is zero for all points `x`. -/
theorem isZero_derivedTor_iff_forall_isZero_Tor_stalkFunctor :
    IsZero (((derivedTor _ n).obj F).obj G) ↔
      ∀ x, IsZero (((Tor (ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x))
        n).obj ((stalkFunctor R x).obj F)).obj ((stalkFunctor R x).obj G)) :=
  (isZero_iff_forall_isZero_stalkFunctor_obj _).trans <| forall_congr' fun x ↦
    (((stalkTorIso R x n).app F).app G).symm.isZero_iff

variable {F} in
/-- `Tor_n(F, G)` vanishes if `n` is larger than the projective dimension of every stalk of `F`. -/
theorem isZero_derivedTor_of_forall_hasProjectiveDimensionLE_left
    (hF : ∀ x, HasProjectiveDimensionLE ((stalkFunctor R x).obj F) d) (hn : d < n) :
    IsZero (((derivedTor _ n).obj F).obj G) :=
  (isZero_derivedTor_iff_forall_isZero_Tor_stalkFunctor F G).mpr fun x ↦
    ModuleCat.isZero_Tor_of_hasProjectiveDimensionLE _ _ (hF x) hn

variable {G} in
/-- `Tor_n(F, G)` vanishes if `n` is larger than the projective dimension of every stalk of `G`. -/
theorem isZero_derivedTor_of_forall_hasProjectiveDimensionLE_right
    (hG : ∀ x, HasProjectiveDimensionLE ((stalkFunctor R x).obj G) d) (hn : d < n) :
    IsZero (((derivedTor _ n).obj F).obj G) :=
  (isZero_derivedTor_of_forall_hasProjectiveDimensionLE_left F hG hn).of_iso
    (((derivedTorBraiding _ n).app F).app G)

end SheafOfModules

end Stalk
