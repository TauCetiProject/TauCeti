/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Tor
public import TauCeti.AlgebraicGeometry.FormalScheme.Derived.Tensor
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Coherent

/-!
# Tor sheaves of coherent modules on formal schemes

Let `X` be a formal scheme and `F`, `G` two `𝒪_X`-modules. The sheaves `Tor_n(F, G)` are the
homology sheaves of the derived tensor product `F ⊗ᴸ G`, given by the general bifunctor
`TauCeti.derivedTor X.Modules n`. If the sheaf of rings `𝒪_X` is coherent, for instance if `X` is
locally noetherian (`TauCeti.FormalScheme.isCoherentRing_structureSheaf`), and `F` and `G` are
coherent, then all `Tor_n(F, G)` are coherent, so they define bifunctors on `Coh X`.

If `F` is formally supported on `Y = V(𝒥)` and `G` on `Z = V(𝒦)`, then `Tor_n(F, G)` is formally
supported on `Y ∩ Z = V(𝒥 ⊔ 𝒦)`: tensor products `F ⊗ M` are formally supported on `Y`, formal
support passes to subquotients, and `Tor_n(F, G)` is a subquotient of such a tensor product.

The long exact sequences in each variable, the symmetry and the vanishing for flat modules hold in
every category with a derived tensor product, and are found in
`TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Basic`. The vanishing for finite locally free
modules is in `TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Tor`.

## Main declarations

* `TauCeti.FormalScheme.Coh.tor`: the bifunctor `(F, G) ↦ Tor_n(F, G)` on `Coh X`.
* `TauCeti.FormalScheme.Coh.torZeroIso`: `Tor₀(F, G) ≅ F ⊗ G`.
* `TauCeti.FormalScheme.Coh.torBraiding`: `Tor_n(F, G) ≅ Tor_n(G, F)`.
* `TauCeti.FormalScheme.IdealSheafData.cohSupported_sup_derivedTor`: the Tor sheaves of coherent
  modules formally supported on `Y` and `Z` are coherent and formally supported on `Y ∩ Z`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.
-/

public section

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory

namespace TauCeti.FormalScheme

variable (X : FormalScheme.{u})

section Coh

variable [X.sheaf.IsCoherentRing] [HasDerivedCategory.{w} X.Modules]

/-- **The Tor sheaves of coherent modules on a formal scheme with coherent structure sheaf, for
instance a locally noetherian one, are coherent.** -/
instance isFinitePresentation_derivedTor (F G : X.Modules) [F.IsFinitePresentation]
    [G.IsFinitePresentation] (n : ℕ) :
    (((derivedTor X.Modules n).obj F).obj G).IsFinitePresentation :=
  SheafOfModules.isFinitePresentation_derivedTor (R := X.sheaf) F G n

namespace Coh

-- The body is exposed because the statements of the lemmas below on morphisms, such as
-- `tor_obj_map_hom`, only typecheck when the values of `tor` on objects unfold.
/-- The bifunctor `(F, G) ↦ Tor_n(F, G)` on the coherent modules of a formal scheme with
coherent structure sheaf. -/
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

instance additive_tor_obj (n : ℕ) (F : X.Coh) : ((tor X n).obj F).Additive where
  map_add := ObjectProperty.hom_ext _ ((derivedTor X.Modules n).obj F.obj).map_add

instance additive_tor_flip_obj (n : ℕ) (G : X.Coh) : ((tor X n).flip.obj G).Additive where
  map_add := ObjectProperty.hom_ext _ ((derivedTor X.Modules n).flip.obj G.obj).map_add

/-- The `𝒪_X`-module underlying `Tor_n(F, G)` is the Tor sheaf of the underlying modules, naturally
in the coherent modules `F` and `G`. -/
def torCompιIso (n : ℕ) : tor X n ⋙ (Functor.whiskeringRight _ _ _).obj (Coh.ι X) ≅
    (((Functor.whiskeringLeft₂ _).obj (Coh.ι X)).obj (Coh.ι X)).obj (derivedTor X.Modules n) :=
  Iso.refl _

@[simp]
theorem torCompιIso_hom_app_app (n : ℕ) (F G : X.Coh) :
    ((torCompιIso n).hom.app F).app G = 𝟙 (((derivedTor X.Modules n).obj F.obj).obj G.obj) :=
  (rfl)

@[simp]
theorem torCompιIso_inv_app_app (n : ℕ) (F G : X.Coh) :
    ((torCompιIso n).inv.app F).app G = 𝟙 (((derivedTor X.Modules n).obj F.obj).obj G.obj) :=
  (rfl)

variable (X)

variable {X} in
/-- An isomorphism of bifunctors on `Coh X` is given by one of the underlying bifunctors with values
in `𝒪_X`-modules. -/
private def isoOfCompι {S T : X.Coh ⥤ X.Coh ⥤ X.Coh}
    (e : S ⋙ (Functor.whiskeringRight _ _ _).obj (Coh.ι X) ≅
      T ⋙ (Functor.whiskeringRight _ _ _).obj (Coh.ι X)) : S ≅ T :=
  (((SheafOfModules.isFinitePresentation X.ringCatSheaf).fullyFaithfulι.whiskeringRight
    X.Coh).whiskeringRight X.Coh).preimageIso e

section

variable {X} {S T : X.Coh ⥤ X.Coh ⥤ X.Coh}
  (e : S ⋙ (Functor.whiskeringRight _ _ _).obj (Coh.ι X) ≅
    T ⋙ (Functor.whiskeringRight _ _ _).obj (Coh.ι X)) (F G : X.Coh)

omit [X.sheaf.IsCoherentRing] [HasDerivedCategory.{w} X.Modules] in
-- `isoOfCompι e` is `e` applied componentwise: a morphism of `X.Coh` is by definition a morphism of
-- the underlying modules, and the preimage under `Coh.ι X` wraps it
private lemma isoOfCompι_hom_app_app_hom :
    (((isoOfCompι e).hom.app F).app G).hom = (e.hom.app F).app G :=
  rfl

omit [X.sheaf.IsCoherentRing] [HasDerivedCategory.{w} X.Modules] in
private lemma isoOfCompι_inv_app_app_hom :
    (((isoOfCompι e).inv.app F).app G).hom = (e.inv.app F).app G :=
  rfl

end

/-- `Tor₀(F, G) ≅ F ⊗ G`, naturally in the coherent modules `F` and `G`. -/
def torZeroIso : tor X 0 ≅ curriedTensor X.Coh :=
  -- the bifunctors `tor X 0` and `⊗` on `Coh X` are by definition those of the underlying modules
  isoOfCompι ((((Functor.whiskeringLeft₂ _).obj (Coh.ι X)).obj (Coh.ι X)).mapIso
    (derivedTorZeroIso X.Modules))

/-- The symmetry `Tor_n(F, G) ≅ Tor_n(G, F)`, natural in the coherent modules `F` and `G`. -/
def torBraiding (n : ℕ) : tor X n ≅ (tor X n).flip :=
  isoOfCompι ((((Functor.whiskeringLeft₂ _).obj (Coh.ι X)).obj (Coh.ι X)).mapIso
    (derivedTorBraiding X.Modules n))

variable {X}

@[simp]
theorem torZeroIso_hom_app_app_hom (F G : X.Coh) :
    (((torZeroIso X).hom.app F).app G).hom =
      ((derivedTorZeroHom X.Modules).app F.obj).app G.obj :=
  (isoOfCompι_hom_app_app_hom _ F G).trans
    (congrArg (fun τ ↦ (τ.app F.obj).app G.obj) derivedTorZeroIso_hom)

@[simp]
theorem torZeroIso_inv_app_app_hom (F G : X.Coh) :
    (((torZeroIso X).inv.app F).app G).hom =
      ((derivedTorZeroIso X.Modules).inv.app F.obj).app G.obj :=
  isoOfCompι_inv_app_app_hom _ F G

@[simp]
theorem torBraiding_hom_app_app_hom (n : ℕ) (F G : X.Coh) :
    (((torBraiding X n).hom.app F).app G).hom =
      ((derivedTorBraiding X.Modules n).hom.app F.obj).app G.obj :=
  isoOfCompι_hom_app_app_hom _ F G

@[simp]
theorem torBraiding_inv_app_app_hom (n : ℕ) (F G : X.Coh) :
    (((torBraiding X n).inv.app F).app G).hom =
      ((derivedTorBraiding X.Modules n).inv.app F.obj).app G.obj :=
  isoOfCompι_inv_app_app_hom _ F G

end Coh

end Coh

namespace IdealSheafData

variable {X} [HasDerivedCategory.{w} X.Modules] {𝒥 𝒦 : X.IdealSheafData} {F G : X.Modules}

/-- If `F` is formally supported on `V(𝒥)`, so are the sheaves `Tor_n(F, G)`. -/
theorem formallySupported_derivedTor_left (hF : 𝒥.formallySupported F) (G : X.Modules) (n : ℕ) :
    𝒥.formallySupported (((derivedTor X.Modules n).obj F).obj G) :=
  ObjectProperty.prop_derivedTor_of_forall_prop_tensor_right _ F G
    (formallySupported_tensorObj_left hF) n

/-- If `G` is formally supported on `V(𝒥)`, so are the sheaves `Tor_n(F, G)`. -/
theorem formallySupported_derivedTor_right (F : X.Modules) (hG : 𝒥.formallySupported G) (n : ℕ) :
    𝒥.formallySupported (((derivedTor X.Modules n).obj F).obj G) :=
  ObjectProperty.prop_derivedTor_of_forall_prop_tensor_left _ F G
    (fun Z ↦ formallySupported_tensorObj_right Z hG) n

/-- If `F` is formally supported on `Y = V(𝒥)` and `G` on `Z = V(𝒦)`, then the sheaves
`Tor_n(F, G)` are formally supported on `Y ∩ Z = V(𝒥 ⊔ 𝒦)`. -/
theorem formallySupported_sup_derivedTor (hF : 𝒥.formallySupported F)
    (hG : 𝒦.formallySupported G) (n : ℕ) :
    (𝒥 ⊔ 𝒦).formallySupported (((derivedTor X.Modules n).obj F).obj G) := by
  rw [formallySupported_sup]
  exact ⟨formallySupported_derivedTor_left hF G n, formallySupported_derivedTor_right F hG n⟩

/-- On a formal scheme with coherent structure sheaf, `Tor_n` sends a coherent module formally
supported on `Y = V(𝒥)` and one formally supported on `Z = V(𝒦)` to a coherent module formally
supported on `Y ∩ Z = V(𝒥 ⊔ 𝒦)`. -/
theorem cohSupported_sup_derivedTor [X.sheaf.IsCoherentRing] (hF : 𝒥.cohSupported F)
    (hG : 𝒦.cohSupported G) (n : ℕ) :
    (𝒥 ⊔ 𝒦).cohSupported (((derivedTor X.Modules n).obj F).obj G) :=
  have hF := cohSupported_iff.1 hF
  have hG := cohSupported_iff.1 hG
  have := hF.1
  have := hG.1
  cohSupported_iff.2 ⟨inferInstance, formallySupported_sup_derivedTor hF.2 hG.2 n⟩

end IdealSheafData

end TauCeti.FormalScheme
