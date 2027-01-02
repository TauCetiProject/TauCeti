/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Tor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Tor
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.AlgebraicGeometry.FormalScheme.Derived.Tensor
public import TauCeti.AlgebraicGeometry.FormalScheme.Dimension
public import TauCeti.AlgebraicGeometry.FormalScheme.FormalSupport.Coherent
public import TauCeti.AlgebraicGeometry.FormalScheme.Regular
import TauCeti.Algebra.Homology.DerivedCategory.Homology.In.Bounded
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Tor sheaves of coherent modules on formal schemes

Let `X` be a formal scheme and `F`, `G` two `𝒪_X`-modules. The sheaves `Tor_n(F, G)` are the
homology sheaves of the derived tensor product `F ⊗ᴸ G`, given by the general bifunctor
`TauCeti.derivedTor X.Modules n`. If the sheaf of rings `𝒪_X` is coherent, for instance if `X` is
locally noetherian (`TauCeti.FormalScheme.isCoherentRing_structureSheaf`), and `F` and `G` are
coherent, then all `Tor_n(F, G)` are coherent, so they define bifunctors on `Coh X`.

If `F` is formally supported on `Y = V(𝒥)` and `G` on `Z = V(𝒦)`, then `Tor_n(F, G)` is formally
supported on `Y ∩ Z = V(𝒥 ⊔ 𝒦)`: tensor products `F ⊗ M` are formally supported on `Y`, formal
support passes to subquotients, and `Tor_n(F, G)` is a subquotient of such a tensor product. If `X`
is the union of `Y` and `Z`, then `Tor_n(F, 𝒪_X ⧸ 𝒥)` is formally supported on `Y ∩ Z` for every `F`
and `n > 0`.

The stalk of `Tor_n(F, G)` at a point `x` is `Tor_n(F_x, G_x)` over the local ring `𝒪_{X,x}`. Since
the global dimension of a regular local ring is its Krull dimension, `Tor_n(F, G)` vanishes for
`n > d` if `X` is regular of dimension at most `d`. For arbitrary local rings, the vanishing above a
bound for the projective dimensions of the stalks of `F` or of `G` is
`SheafOfModules.isZero_derivedTor_of_forall_hasProjectiveDimensionLE_left` and
`SheafOfModules.isZero_derivedTor_of_forall_hasProjectiveDimensionLE_right`.

The long exact sequences in each variable, the symmetry and the vanishing for flat modules hold in
every category with a derived tensor product, and are found in
`TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Basic`. The vanishing for finite locally free
modules is in `TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Tor`.

## Main declarations

* `TauCeti.FormalScheme.Coh.tor`: the bifunctor `(F, G) ↦ Tor_n(F, G)` on `Coh X`.
* `TauCeti.FormalScheme.Coh.torZeroIso`: `Tor₀(F, G) ≅ F ⊗ G`.
* `TauCeti.FormalScheme.Coh.torBraiding`: `Tor_n(F, G) ≅ Tor_n(G, F)`.
* `TauCeti.FormalScheme.Coh.torStalkIso`: `Tor_n(F_x, G_x) ≅ Tor_n(F, G)_x`.
* `TauCeti.FormalScheme.isZero_derivedTor_of_dim_le`,
  `TauCeti.FormalScheme.Coh.isZero_tor_of_dim_le`: the vanishing of `Tor_n` for `n > d` on a
  regular formal scheme of dimension at most `d`.
* `TauCeti.FormalScheme.IdealSheafData.cohSupported_sup_derivedTor`: the Tor sheaves of coherent
  modules formally supported on `Y` and `Z` are coherent and formally supported on `Y ∩ Z`.
* `TauCeti.FormalScheme.IdealSheafData.ker_sup_ker_le_annihilator_derivedTor`: the kernels of `i`
  and `j` kill `Tor_n(i_* F, j_* G)`.
* `TauCeti.FormalScheme.IdealSheafData.formallySupported_sup_derivedTor_succ_cokernel_ι`: the higher
  Tor sheaves with `𝒪_X ⧸ 𝒥` are formally supported on `Y ∩ Z` if `𝒥` is formally supported on `Z`,
  for instance if `X = Y ∪ Z` (`formallySupported_sup_derivedTor_succ_cokernel_ι_of_mul_eq_bot`).
* `TauCeti.FormalScheme.IdealSheafData.bounded_inf_homologyIn_derivedTensor`: on a regular formal
  scheme of finite dimension with coherent structure sheaf, `⊗ᴸ` preserves bounded objects with
  coherent homology, and if the homology of the factors is formally supported on `Y` and `Z`, that
  of the product is formally supported on `Y ∩ Z`.

## References

* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.
-/

public section

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory DerivedCategory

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

/-- The coherent module `Tor_n(F, G)` vanishes if the underlying `𝒪_X`-module does. -/
theorem isZero_tor_of_isZero_derivedTor {n : ℕ} {F G : X.Coh}
    (h : IsZero (((derivedTor X.Modules n).obj F.obj).obj G.obj)) :
    IsZero (((tor X n).obj F).obj G) :=
  .of_full_of_faithful_of_isZero (Coh.ι X) _ (h.of_iso (((torCompιIso n).app F).app G))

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

/-- **The stalks of the Tor sheaves of coherent modules**: the isomorphism
`Tor_n(F_x, G_x) ≅ Tor_n(F, G)_x`, natural in the coherent modules `F` and `G`, where the left-hand
side is `Tor` of modules over the local ring `𝒪_{X,x}`. -/
def torStalkIso (x : X) (n : ℕ) :
    (((Functor.whiskeringLeft₂ _).obj (Coh.ι X ⋙ Modules.stalkFunctor X x)).obj
        (Coh.ι X ⋙ Modules.stalkFunctor X x)).obj (Tor (ModuleCat.{u} (X.presheaf.stalk x)) n) ≅
      tor X n ⋙ (Functor.whiskeringRight _ _ _).obj (Coh.ι X ⋙ Modules.stalkFunctor X x) :=
  -- `tor X n` is by definition `derivedTor X.Modules n` on the underlying modules
  (((Functor.whiskeringLeft₂ _).obj (Coh.ι X)).obj (Coh.ι X)).mapIso
    (SheafOfModules.stalkTorIso X.sheaf x n)

@[simp]
theorem torStalkIso_hom_app_app (x : X) (n : ℕ) (F G : X.Coh) :
    ((torStalkIso x n).hom.app F).app G =
      ((SheafOfModules.stalkTorIso X.sheaf x n).hom.app F.obj).app G.obj :=
  (rfl)

@[simp]
theorem torStalkIso_inv_app_app (x : X) (n : ℕ) (F G : X.Coh) :
    ((torStalkIso x n).inv.app F).app G =
      ((SheafOfModules.stalkTorIso X.sheaf x n).inv.app F.obj).app G.obj :=
  (rfl)

end Coh

end Coh

section Regular

variable {X} [X.IsRegular] [HasDerivedCategory.{w} X.Modules] {d n : ℕ}

/-- **On a regular formal scheme of dimension at most `d`, the Tor sheaves vanish above degree
`d`.** The modules `F` and `G` need not be coherent. -/
theorem isZero_derivedTor_of_dim_le (hd : X.dim ≤ d) (F G : X.Modules) (hn : d < n) :
    IsZero (((derivedTor X.Modules n).obj F).obj G) :=
  SheafOfModules.isZero_derivedTor_of_forall_hasProjectiveDimensionLE_left (R := X.sheaf) G
    (fun x ↦ IsRegularLocalRing.hasProjectiveDimensionLE ((X.ringKrullDim_stalk_le_dim x).trans hd)
      _) hn

/-- On a regular formal scheme of dimension at most `d`, the Tor sheaves of coherent modules vanish
above degree `d`. -/
theorem Coh.isZero_tor_of_dim_le [X.sheaf.IsCoherentRing] (hd : X.dim ≤ d) (F G : X.Coh)
    (hn : d < n) : IsZero (((tor X n).obj F).obj G) :=
  isZero_tor_of_isZero_derivedTor (isZero_derivedTor_of_dim_le hd F.obj G.obj hn)

end Regular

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

/-- The kernels of `i : Y ⟶ X` and `j : Z ⟶ X` kill the sheaves `Tor_n(i_* F, j_* G)`. For closed
immersions, `ker i ⊔ ker j` is the ideal sheaf of `Y ∩ Z`. -/
theorem ker_sup_ker_le_annihilator_derivedTor {Y Z : FormalScheme.{u}} (i : Y ⟶ X) (j : Z ⟶ X)
    (F : Y.Modules) (G : Z.Modules) (n : ℕ) :
    ker i ⊔ ker j ≤ SheafOfModules.annihilator (R := X.sheaf)
      (((derivedTor X.Modules n).obj ((Modules.pushforward i).obj F)).obj
        ((Modules.pushforward j).obj G)) :=
  sup_le
    ((ker_le_annihilator_pushforward i F).trans
      (SheafOfModules.annihilator_le_annihilator_derivedTor_left (R := X.sheaf) _ _ n))
    ((ker_le_annihilator_pushforward j G).trans
      (SheafOfModules.annihilator_le_annihilator_derivedTor_right (R := X.sheaf) _ _ n))

/-- If the ideal sheaf `𝒥` of `Y = V(𝒥)` is formally supported on `Z = V(𝒦)`, then the higher Tor
sheaves of the structure sheaf `𝒪_X ⧸ 𝒥` of `Y` with any module are formally supported on
`Y ∩ Z = V(𝒥 ⊔ 𝒦)`. This fails for `Tor₀(F, 𝒪_X ⧸ 𝒥) = F ⧸ 𝒥 F`. -/
theorem formallySupported_sup_derivedTor_succ_cokernel_ι
    (h : 𝒦.formallySupported 𝒥.toSheafOfModules) (F : X.Modules) (n : ℕ) :
    (𝒥 ⊔ 𝒦).formallySupported (((derivedTor X.Modules (n + 1)).obj F).obj (cokernel 𝒥.ι)) := by
  have h𝒥 := formallySupported_cokernel_pow_ι 𝒥 1
  rw [pow_one] at h𝒥
  have hS : (ShortComplex.mk 𝒥.ι (cokernel.π 𝒥.ι) (cokernel.condition _)).ShortExact :=
    ⟨ShortComplex.exact_cokernel 𝒥.ι⟩
  -- `Tor_{n+1}(F, 𝒪_X ⧸ 𝒥)` embeds into `Tor_n(F, 𝒥)`, because `𝒪_X` is flat
  have := SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree (R := X.sheaf) _
    X.isFiniteLocallyFree_unit
  have : Mono (hS.derivedTorδ₂ F n) := hS.mono_derivedTorδ₂ F n
  rw [formallySupported_sup]
  exact ⟨formallySupported_derivedTor_right F h𝒥 _, 𝒦.formallySupported.prop_of_mono
    (hS.derivedTorδ₂ F n) (formallySupported_derivedTor_right F h n)⟩

/-- If `𝒦 * 𝒥 = 0`, for instance if `X` is the union of its closed formal subschemes `Y = V(𝒥)` and
`Z = V(𝒦)`, then the higher Tor sheaves of the structure sheaf `𝒪_X ⧸ 𝒥` of `Y` with any module are
formally supported on `Y ∩ Z = V(𝒥 ⊔ 𝒦)`. -/
theorem formallySupported_sup_derivedTor_succ_cokernel_ι_of_mul_eq_bot (h : 𝒦 * 𝒥 = ⊥)
    (F : X.Modules) (n : ℕ) :
    (𝒥 ⊔ 𝒦).formallySupported (((derivedTor X.Modules (n + 1)).obj F).obj (cokernel 𝒥.ι)) :=
  formallySupported_sup_derivedTor_succ_cokernel_ι (formallySupported_of_pow_le_annihilator (n := 1)
    ((pow_one 𝒦).trans_le
      ((SheafOfModules.le_annihilator_toSheafOfModules_iff (R := X.sheaf)).mpr h))) F n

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

section Regular

variable [X.sheaf.IsCoherentRing] [X.IsRegular] {ℒ : X.IdealSheafData}

/-- On a regular formal scheme of finite dimension with coherent structure sheaf, the derived tensor
product of coherent modules `F` and `G` formally supported on `Y = V(𝒥)` and `Z = V(𝒦)` is bounded,
and its homology is coherent and formally supported on every `W = V(ℒ)` which contains `Y ∩ Z`. -/
theorem bounded_inf_homologyIn_derivedTensor_single_single (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    (F G : X.Modules) (hF : 𝒥.cohSupported F) (hG : 𝒦.cohSupported G) :
    (TStructure.t.bounded ⊓ homologyIn ℒ.cohSupported) (((derivedTensor X.Modules).obj
      ((singleFunctor X.Modules 0).obj F)).obj ((singleFunctor X.Modules 0).obj G)) := by
  obtain ⟨d, hd⟩ := dim_lt_top_iff.1 hX
  refine ⟨bounded_iff_exists_finset_isZero_homology.2 ⟨Finset.Icc (-d) 0, fun n hn ↦ ?_⟩,
    (homologyIn_iff _).2 fun n ↦ ?_⟩ <;> obtain h₀ | h₀ := lt_or_ge 0 n
  · exact isZero_homology_derivedTensor_single_single_of_pos F G h₀
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat h₀
    rw [← derivedTor_obj_obj]
    exact isZero_derivedTor_of_dim_le hd F G (by simpa using hn)
  · exact ObjectProperty.prop_of_isZero _
      (isZero_homology_derivedTensor_single_single_of_pos F G h₀)
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat h₀
    rw [← derivedTor_obj_obj]
    exact cohSupported_anti h _ (cohSupported_sup_derivedTor hF hG m)

/-- On a regular formal scheme of finite dimension with coherent structure sheaf, the derived tensor
product of bounded objects with coherent homology formally supported on `Y = V(𝒥)` and `Z = V(𝒦)` is
bounded, and its homology is coherent and formally supported on every `W = V(ℒ)` which contains
`Y ∩ Z`. -/
theorem bounded_inf_homologyIn_derivedTensor (hX : X.dim < ⊤) (h : ℒ ≤ 𝒥 ⊔ 𝒦)
    {K L : DerivedCategory X.Modules}
    (hK : (TStructure.t.bounded ⊓ homologyIn 𝒥.cohSupported) K)
    (hL : (TStructure.t.bounded ⊓ homologyIn 𝒦.cohSupported) L) :
    (TStructure.t.bounded ⊓ homologyIn ℒ.cohSupported) (((derivedTensor X.Modules).obj K).obj L) :=
  prop_obj_obj_of_bounded_inf_homologyIn _
    (bounded_inf_homologyIn_derivedTensor_single_single hX h) hK hL

end Regular

end IdealSheafData

end TauCeti.FormalScheme
