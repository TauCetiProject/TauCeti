/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Tor
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Coherent

/-!
# Tor sheaves of coherent modules on formal schemes

Let `X` be a formal scheme and `F`, `G` two `𝒪_X`-modules. The sheaves `Tor_n(F, G)` are the
homology sheaves of the derived tensor product `F ⊗ᴸ G`, given by the general bifunctor
`TauCeti.derivedTor X.Modules n`. If `X` is locally noetherian and `F` and `G` are coherent, then
all `Tor_n(F, G)` are coherent, so they define bifunctors on `Coh X`.

If `F` is formally supported on `Y = V(𝒥)` and `G` on `Z = V(𝒦)`, then `Tor_n(F, G)` is formally
supported on `Y ∩ Z = V(𝒥 ⊔ 𝒦)`: tensor products `F ⊗ M` are formally supported on `Y`, formal
support passes to subquotients, and `Tor_n(F, G)` is a subquotient of such a tensor product.

The long exact sequences in each variable, the symmetry and the vanishing for flat modules hold in
every category with a derived tensor product, and are found in
`TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Basic`. The vanishing for finite locally free
modules is `TauCeti.SheafOfModules.isZero_derivedTor_succ_of_isFiniteLocallyFree_left`.

## Main declarations

* `TauCeti.FormalScheme.Coh.tor`: the bifunctor `(F, G) ↦ Tor_n(F, G)` on `Coh X`.
* `TauCeti.FormalScheme.Coh.torZeroIso`: `Tor₀(F, G) ≅ F ⊗ G`.
* `TauCeti.FormalScheme.Coh.torBraiding`: `Tor_n(F, G) ≅ Tor_n(G, F)`.
* `TauCeti.FormalScheme.IdealSheafData.cohSupported_sup_derivedTor`: the Tor sheaves of coherent
  modules formally supported on `Y` and `Z` are coherent and formally supported on `Y ∩ Z`.
* `TauCeti.FormalScheme.Modules.pullbackTorIso`: `Tor_n(f^* F, f^* G) ≅ f^* Tor_n(F, G)` for a
  morphism `f` whose pullback functor is exact.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.
-/

public section

noncomputable section

universe u w w₁ w₂

open CategoryTheory Limits MonoidalCategory

namespace TauCeti.FormalScheme

variable (X : FormalScheme.{u})

/-- K-flat complexes of `𝒪_X`-modules form a left derivability structure, so the derived tensor
product exists on `D(𝒪_X)`. This is the site-level instance for the structure sheaf of `X`. -/
instance isLeftDerivabilityStructure_kFlat_localizerMorphism :
    (CochainComplex.KFlat.localizerMorphism X.Modules).IsLeftDerivabilityStructure :=
  CochainComplex.KFlat.instIsLeftDerivabilityStructureLocalizerMorphismSheafOfModules
    (R := X.sheaf)

/-- Every `𝒪_X`-module has a flat, K-flat resolution. -/
instance hasFlatResolutions_modules : HasFlatResolutions X.Modules :=
  hasFlatResolutions_sheafOfModules (R := X.sheaf)

section Coh

variable [X.IsLocallyNoetherian] [HasDerivedCategory.{w} X.Modules]

/-- **The Tor sheaves of coherent modules on a locally noetherian formal scheme are coherent.** -/
instance isFinitePresentation_derivedTor (F G : X.Modules) [F.IsFinitePresentation]
    [G.IsFinitePresentation] (n : ℕ) :
    (((derivedTor X.Modules n).obj F).obj G).IsFinitePresentation :=
  SheafOfModules.isFinitePresentation_derivedTor (R := X.sheaf) F G n

namespace Coh

/-- The bifunctor `(F, G) ↦ Tor_n(F, G)` on the coherent modules of a locally noetherian formal
scheme. -/
@[expose] def tor (n : ℕ) : X.Coh ⥤ X.Coh ⥤ X.Coh where
  obj F := ObjectProperty.lift _ (Coh.ι X ⋙ (derivedTor X.Modules n).obj F.obj)
    fun G ↦ isFinitePresentation_derivedTor X F.obj G.obj n
  map f :=
    { app G := ObjectProperty.homMk (((derivedTor X.Modules n).map f.hom).app G.obj)
      naturality _ _ g := ObjectProperty.hom_ext _
        (((derivedTor X.Modules n).map f.hom).naturality g.hom) }
  map_id F := by
    ext G : 2
    exact ObjectProperty.hom_ext _ (congr_app ((derivedTor X.Modules n).map_id F.obj) G.obj)
  map_comp f g := by
    ext G : 2
    exact ObjectProperty.hom_ext _
      (congr_app ((derivedTor X.Modules n).map_comp f.hom g.hom) G.obj)

variable {X}

@[simp]
theorem tor_obj_obj_obj (n : ℕ) (F G : X.Coh) :
    (((tor X n).obj F).obj G).obj = ((derivedTor X.Modules n).obj F.obj).obj G.obj :=
  (rfl)

@[simp]
theorem tor_obj_map_hom (n : ℕ) (F : X.Coh) {G G' : X.Coh} (g : G ⟶ G') :
    (((tor X n).obj F).map g).hom = ((derivedTor X.Modules n).obj F.obj).map g.hom :=
  (rfl)

@[simp]
theorem tor_map_app_hom (n : ℕ) {F F' : X.Coh} (f : F ⟶ F') (G : X.Coh) :
    (((tor X n).map f).app G).hom = ((derivedTor X.Modules n).map f.hom).app G.obj :=
  (rfl)

/-- The `𝒪_X`-module underlying `Tor_n(F, G)` is the Tor sheaf of the underlying modules, naturally
in the coherent modules `F` and `G`. -/
def torCompιIso (n : ℕ) : tor X n ⋙ (Functor.whiskeringRight _ _ _).obj (Coh.ι X) ≅
    (((Functor.whiskeringLeft₂ _).obj (Coh.ι X)).obj (Coh.ι X)).obj (derivedTor X.Modules n) :=
  Iso.refl _

variable (X)

/-- `Tor₀(F, G) ≅ F ⊗ G`, naturally in the coherent modules `F` and `G`. -/
def torZeroIso : tor X 0 ≅ curriedTensor X.Coh :=
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun G ↦
      ObjectProperty.isoMk _ (((derivedTorZeroIso X.Modules).app F.obj).app G.obj))
    fun g ↦ ObjectProperty.hom_ext _
      (((derivedTorZeroIso X.Modules).hom.app F.obj).naturality g.hom))
    fun f ↦ by
      ext G : 2
      exact ObjectProperty.hom_ext _
        (congr_app ((derivedTorZeroIso X.Modules).hom.naturality f.hom) G.obj)

/-- The symmetry `Tor_n(F, G) ≅ Tor_n(G, F)`, natural in the coherent modules `F` and `G`. -/
def torBraiding (n : ℕ) : tor X n ≅ (tor X n).flip :=
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun G ↦
      ObjectProperty.isoMk _ (((derivedTorBraiding X.Modules n).app F.obj).app G.obj))
    fun g ↦ ObjectProperty.hom_ext _
      (((derivedTorBraiding X.Modules n).hom.app F.obj).naturality g.hom))
    fun f ↦ by
      ext G : 2
      exact ObjectProperty.hom_ext _
        (congr_app ((derivedTorBraiding X.Modules n).hom.naturality f.hom) G.obj)

variable {X}

@[simp]
theorem torZeroIso_hom_app_app_hom (F G : X.Coh) :
    (((torZeroIso X).hom.app F).app G).hom =
      ((derivedTorZeroHom X.Modules).app F.obj).app G.obj :=
  congrArg (fun τ ↦ (τ.app F.obj).app G.obj) derivedTorZeroIso_hom

@[simp]
theorem torBraiding_hom_app_app_hom (n : ℕ) (F G : X.Coh) :
    (((torBraiding X n).hom.app F).app G).hom =
      ((derivedTorBraiding X.Modules n).hom.app F.obj).app G.obj :=
  (rfl)

end Coh

end Coh

namespace IdealSheafData

variable {X} [HasDerivedCategory.{w} X.Modules] {𝒥 𝒦 : X.IdealSheafData} {F G : X.Modules}

/-- If `F` is formally supported on `V(𝒥)`, so are the sheaves `Tor_n(F, G)`. -/
theorem formallySupported_derivedTor_left (hF : 𝒥.formallySupported F) (G : X.Modules) (n : ℕ) :
    𝒥.formallySupported (((derivedTor X.Modules n).obj F).obj G) :=
  prop_derivedTor_of_forall_prop_tensor_right _ F G (formallySupported_tensorObj_left hF) n

/-- If `G` is formally supported on `V(𝒥)`, so are the sheaves `Tor_n(F, G)`. -/
theorem formallySupported_derivedTor_right (F : X.Modules) (hG : 𝒥.formallySupported G) (n : ℕ) :
    𝒥.formallySupported (((derivedTor X.Modules n).obj F).obj G) :=
  prop_derivedTor_of_forall_prop_tensor_left _ F G
    (fun Z ↦ formallySupported_tensorObj_right Z hG) n

/-- If `F` is formally supported on `Y = V(𝒥)` and `G` on `Z = V(𝒦)`, then the sheaves
`Tor_n(F, G)` are formally supported on `Y ∩ Z = V(𝒥 ⊔ 𝒦)`. -/
theorem formallySupported_sup_derivedTor (hF : 𝒥.formallySupported F)
    (hG : 𝒦.formallySupported G) (n : ℕ) :
    (𝒥 ⊔ 𝒦).formallySupported (((derivedTor X.Modules n).obj F).obj G) := by
  rw [formallySupported_sup]
  exact ⟨formallySupported_derivedTor_left hF G n, formallySupported_derivedTor_right F hG n⟩

/-- On a locally noetherian formal scheme, `Tor_n` sends a coherent module formally supported on
`Y = V(𝒥)` and one formally supported on `Z = V(𝒦)` to a coherent module formally supported on
`Y ∩ Z = V(𝒥 ⊔ 𝒦)`. -/
theorem cohSupported_sup_derivedTor [X.IsLocallyNoetherian] (hF : 𝒥.cohSupported F)
    (hG : 𝒦.cohSupported G) (n : ℕ) :
    (𝒥 ⊔ 𝒦).cohSupported (((derivedTor X.Modules n).obj F).obj G) :=
  have hF := cohSupported_iff.1 hF
  have hG := cohSupported_iff.1 hG
  have := hF.1
  have := hG.1
  cohSupported_iff.2 ⟨inferInstance, formallySupported_sup_derivedTor hF.2 hG.2 n⟩

end IdealSheafData

variable {X} {Y : FormalScheme.{u}} (f : X ⟶ Y) [PreservesFiniteLimits (Modules.pullback f)]
  [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} Y.Modules]

/-- If the pullback functor `f^*` of a morphism `f` of formal schemes is exact, it commutes with
`Tor`: there are isomorphisms `Tor_n(f^* F, f^* G) ≅ f^* Tor_n(F, G)`, natural in the modules `F`
and `G`. -/
def Modules.pullbackTorIso (n : ℕ) :
    (((Functor.whiskeringLeft₂ _).obj (Modules.pullback f)).obj (Modules.pullback f)).obj
        (derivedTor X.Modules n) ≅
      derivedTor Y.Modules n ⋙ (Functor.whiskeringRight _ _ _).obj (Modules.pullback f) :=
  have : PreservesFiniteLimits (SheafOfModules.pullback (toRingCatSheafHom f)) :=
    ‹PreservesFiniteLimits (Modules.pullback f)›
  SheafOfModules.pullbackDerivedTorIso (𝒪X := Y.sheaf) (𝒪Y := X.sheaf) (toRingCatSheafHom f) n

/-- The isomorphism `Tor_n(f^* F, f^* G) ≅ f^* Tor_n(F, G)` for a morphism of formal schemes is the
one for the underlying morphism of ringed spaces. -/
theorem Modules.pullbackTorIso_eq (n : ℕ) :
    Modules.pullbackTorIso f n =
      have : PreservesFiniteLimits (SheafOfModules.pullback (toRingCatSheafHom f)) :=
        ‹PreservesFiniteLimits (Modules.pullback f)›
      SheafOfModules.pullbackDerivedTorIso (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
        (toRingCatSheafHom f) n :=
  (rfl)

end TauCeti.FormalScheme
