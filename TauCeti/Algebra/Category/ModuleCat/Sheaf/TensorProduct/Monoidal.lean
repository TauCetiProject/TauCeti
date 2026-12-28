/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import TauCeti.CategoryTheory.Monoidal.Braided.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.IsMonoidalW
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic

/-!
# The symmetric monoidal category of sheaves of modules

Let `R` be a sheaf of commutative rings on a small site `(C, J)`. This file equips the category of
sheaves of `R`-modules with a symmetric monoidal category structure whose tensor product is the
sheafification of the sectionwise tensor product of the underlying presheaves of modules, and
whose unit is `R` itself.

The structure is obtained by localization. Sheafification `PresheafOfModules ⥤ SheafOfModules`
is a localization functor with respect to the local isomorphisms of presheaves of modules
(Mathlib's `PresheafOfModules.sheafification` instance of `Functor.IsLocalization`), and local
isomorphisms are stable under the sectionwise tensor product
(`PresheafOfModules.isMonoidal_inverseImage_W_toPresheaf`). Mathlib's localized monoidal
structure `CategoryTheory.LocalizedMonoidal` (with its braided and symmetric refinements) then
provides the monoidal category structure, the coherence laws, and the braiding on the target of
the localization functor, for which sheafification is a braided monoidal functor.

## Main declarations

* `SheafOfModules.monoidalCategory` and `SheafOfModules.symmetricCategory`: the symmetric
  monoidal category structure on sheaves of `R`-modules;
* `SheafOfModules.tensorUnit_eq`: its unit is the sheaf of modules `R` itself;
* `SheafOfModules.sheafificationMonoidal` and `SheafOfModules.sheafificationBraided`:
  sheafification of presheaves of modules is a braided monoidal functor, whose unit comparison is
  `SheafOfModules.sheafificationUnitIso` (`SheafOfModules.sheafification_ε`);
* `SheafOfModules.tensorUnderlyingIso`: the identification of `M ⊗ N` with the sheafification of
  the sectionwise tensor product of the underlying presheaves of modules, natural in `M` and `N`
  (`SheafOfModules.tensorUnderlyingIso_naturality`) and compatible with the braiding and
  the unitors; through it, transport of an isomorphism through one argument of
  `SheafOfModules.tensorProduct` is whiskering
  (`tensorProductCongrLeft_hom_comp_tensorProductIso_hom_comp_tensorUnderlyingIso_inv` and
  `tensorProductCongrRight_hom_comp_tensorProductIso_hom_comp_tensorUnderlyingIso_inv`), and
  the image of a pure tensor of sections under the tensor map of `forget` is the pure-tensor
  section `SheafOfModules.tensorProductTmul`
  (`tensorUnderlyingIso_trans_tensorProductIso_symm_hom_val_app_μ_app_tmul`).
* `SheafOfModules.sheafificationForgetAdjunction`, `SheafOfModules.forgetLaxMonoidal`, and
  `SheafOfModules.forgetLaxBraided`:
  sheafification is left adjoint to the inclusion of sheaves of modules into presheaves of
  modules, which is therefore lax monoidal, with unit map the identity
  (`SheafOfModules.forget_ε`) and tensor map the unit of sheafification
  (`SheafOfModules.forget_μ`);
* `SheafOfModules.tensor_hom_ext`: morphisms out of `M ⊗ N` are determined by their restriction
  along that tensor map to the sectionwise tensor product.

The tensor object `M ⊗ N` and the sheaf `SheafOfModules.tensorProduct R M N` are both
sheafifications of `M.val ⊗ N.val`, through `tensorUnderlyingIso` and `tensorProductIso`
respectively.

The site is assumed small, with modules in the universe of its objects and morphisms, because the
stability of local isomorphisms under tensor products is established in that generality.
-/

public section

open CategoryTheory Category MonoidalCategory

namespace TauCeti

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

namespace SheafOfModules

variable (R : Sheaf J CommRingCat.{u})

/-- Local isomorphisms of presheaves of modules over the sheaf of rings underlying a sheaf of
commutative rings form a monoidal morphism property. -/
instance isMonoidal_inverseImage_W_toPresheaf :
    ((J.W (A := AddCommGrpCat.{u})).inverseImage
      (PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj)).IsMonoidal :=
  PresheafOfModules.isMonoidal_inverseImage_W_toPresheaf J (R := R.obj)

/-- Sheafifying the unit presheaf of modules recovers the sheaf of modules `R` itself. This is
the unit datum from which the localized monoidal structure is built. -/
def sheafificationUnitIso :
    (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).obj
      (𝟙_ (PresheafOfModules.{u} (ringCatSheaf R).obj)) ≅
        _root_.SheafOfModules.unit (ringCatSheaf R) :=
  sheafificationIso (ringCatSheaf R) (_root_.SheafOfModules.unit _)

/-- The forward map of `sheafificationUnitIso` is the counit of the sheafification adjunction at
the sheaf of modules `R`. -/
theorem sheafificationUnitIso_hom :
    (sheafificationUnitIso R).hom =
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).counit.app
        (_root_.SheafOfModules.unit (ringCatSheaf R)) :=
  sheafificationIso_hom _ _

/-- The monoidal category structure on sheaves of `R`-modules: the tensor product is the
sheafification of the sectionwise tensor product, and the unit is `R`. It is the localized
monoidal structure along sheafification. -/
instance monoidalCategory : MonoidalCategory (SheafOfModules.{u} (ringCatSheaf R)) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal
    (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))
    ((J.W (A := AddCommGrpCat.{u})).inverseImage
      (PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj)) (sheafificationUnitIso R)))

/-- The symmetric monoidal category structure on sheaves of `R`-modules, whose braiding is
induced by the symmetry of the sectionwise tensor product. -/
instance symmetricCategory : SymmetricCategory (SheafOfModules.{u} (ringCatSheaf R)) :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal
    (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))
    ((J.W (A := AddCommGrpCat.{u})).inverseImage
      (PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj)) (sheafificationUnitIso R)))

/-- The unit of the monoidal structure on sheaves of `R`-modules is `R` itself. -/
@[simp]
theorem tensorUnit_eq :
    𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) = _root_.SheafOfModules.unit (ringCatSheaf R) :=
  rfl

/-- Sheafification of presheaves of modules is a monoidal functor. -/
instance sheafificationMonoidal :
    (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))
    ((J.W (A := AddCommGrpCat.{u})).inverseImage
      (PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj)) (sheafificationUnitIso R)).Monoidal

/-- Sheafification of presheaves of modules is a braided monoidal functor. -/
instance sheafificationBraided :
    (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))
    ((J.W (A := AddCommGrpCat.{u})).inverseImage
      (PresheafOfModules.toPresheaf.{u} (ringCatSheaf R).obj)) (sheafificationUnitIso R)).Braided

/-- The unit comparison of the monoidal functor sheafification is the inverse of
`sheafificationUnitIso`. -/
@[simp]
theorem sheafification_ε :
    dsimp% only [sheafCompose_obj_obj]
    (Functor.LaxMonoidal.ε (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)) =
      (sheafificationUnitIso R).inv) :=
  rfl

/-- The inverse sheafification identification at the unit is the monoidal unit comparison. -/
theorem sheafificationIso_unit_inv :
    (sheafificationIso (ringCatSheaf R) (_root_.SheafOfModules.unit (ringCatSheaf R))).inv =
      Functor.LaxMonoidal.ε (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)) := by
  erw [sheafification_ε R]
  exact (Iso.inv_eq_inv _ _).2 ((sheafificationIso_hom _ _).trans
    (sheafificationUnitIso_hom R).symm)

/-- The inverse unit comparison of the monoidal functor sheafification is
`sheafificationUnitIso`. -/
@[simp]
theorem sheafification_η :
    dsimp% only [sheafCompose_obj_obj]
    (Functor.OplaxMonoidal.η (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)) =
      (sheafificationUnitIso R).hom) :=
  rfl

variable {R}

/-- The tensor product of two sheaves of `R`-modules is the sheafification of the sectionwise
tensor product of their underlying presheaves of modules. -/
def _root_.SheafOfModules.tensorUnderlyingIso (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    M ⊗ N ≅ (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).obj
      (M.val ⊗ N.val) :=
  ((sheafificationIso _ M).symm ⊗ᵢ (sheafificationIso _ N).symm) ≪≫
    Functor.Monoidal.μIso _ M.val N.val

/-- The forward map of `tensorUnderlyingIso`: the inverses of `sheafificationIso` on both
factors, followed by the tensor map of sheafification. -/
theorem _root_.SheafOfModules.tensorUnderlyingIso_hom (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    (M.tensorUnderlyingIso N).hom =
      ((sheafificationIso _ M).inv ⊗ₘ (sheafificationIso _ N).inv) ≫
        Functor.LaxMonoidal.μ (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))
          M.val N.val := by
  simp [SheafOfModules.tensorUnderlyingIso]

/-- The inverse map of `tensorUnderlyingIso`: the inverse tensor map of sheafification, followed
by `sheafificationIso` on both factors. -/
theorem _root_.SheafOfModules.tensorUnderlyingIso_inv (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    (M.tensorUnderlyingIso N).inv =
      Functor.OplaxMonoidal.δ (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))
          M.val N.val ≫
        ((sheafificationIso _ M).hom ⊗ₘ (sheafificationIso _ N).hom) := by
  simp [SheafOfModules.tensorUnderlyingIso]

/-- `tensorUnderlyingIso` is natural: under it, the tensor product of two morphisms of sheaves of
modules is the sheafification of the sectionwise tensor product of their underlying morphisms. -/
@[reassoc]
theorem _root_.SheafOfModules.tensorUnderlyingIso_naturality
    {M M' N N' : SheafOfModules.{u} (ringCatSheaf R)} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g) ≫ (M'.tensorUnderlyingIso N').hom =
      (M.tensorUnderlyingIso N).hom ≫
        (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map (f.val ⊗ₘ g.val) := by
  simp only [SheafOfModules.tensorUnderlyingIso, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, assoc]
  rw [tensorHom_comp_tensorHom_assoc, sheafificationIso_inv_naturality,
    sheafificationIso_inv_naturality, ← tensorHom_comp_tensorHom_assoc,
    Functor.LaxMonoidal.μ_natural]

/-- Under `tensorUnderlyingIso`, the braiding of sheaves of modules is the sheafification of the
braiding of the sectionwise tensor product. -/
@[reassoc]
theorem _root_.SheafOfModules.braiding_hom_tensorUnderlyingIso_hom
    (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    (β_ M N).hom ≫ (N.tensorUnderlyingIso M).hom =
      (M.tensorUnderlyingIso N).hom ≫
        (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map
          (β_ M.val N.val).hom := by
  simp only [SheafOfModules.tensorUnderlyingIso, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom, BraidedCategory.braiding_naturality_assoc,
    Functor.Braided.braided, assoc]

/-- Read through `tensorProductIso` and `tensorUnderlyingIso`, transport through the first
argument of `SheafOfModules.tensorProduct` is whiskering in the monoidal structure. -/
@[reassoc]
theorem tensorProductCongrLeft_hom_comp_tensorProductIso_hom_comp_tensorUnderlyingIso_inv
    {M M' N : SheafOfModules.{u} (ringCatSheaf R)} (e : M ≅ M') :
    (tensorProductCongrLeft R (N := N) e).hom ≫ (tensorProductIso R M' N).hom ≫
        (M'.tensorUnderlyingIso N).inv =
      (tensorProductIso R M N).hom ≫ (M.tensorUnderlyingIso N).inv ≫ e.hom ▷ N := by
  rw [tensorProductCongrLeft_hom, assoc, assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [Iso.comp_inv_eq, assoc, ← tensorHom_id e.hom N,
    _root_.SheafOfModules.tensorUnderlyingIso_naturality, Iso.inv_hom_id_assoc,
    _root_.SheafOfModules.id_val, tensorHom_id]

/-- Read through `tensorProductIso` and `tensorUnderlyingIso`, transport through the second
argument of `SheafOfModules.tensorProduct` is whiskering in the monoidal structure. -/
@[reassoc]
theorem tensorProductCongrRight_hom_comp_tensorProductIso_hom_comp_tensorUnderlyingIso_inv
    {M N N' : SheafOfModules.{u} (ringCatSheaf R)} (e : N ≅ N') :
    (tensorProductCongrRight R (M := M) e).hom ≫ (tensorProductIso R M N').hom ≫
        (M.tensorUnderlyingIso N').inv =
      (tensorProductIso R M N).hom ≫ (M.tensorUnderlyingIso N).inv ≫ M ◁ e.hom := by
  rw [tensorProductCongrRight_hom, assoc, assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [Iso.comp_inv_eq, assoc, ← id_tensorHom M e.hom,
    _root_.SheafOfModules.tensorUnderlyingIso_naturality, Iso.inv_hom_id_assoc,
    _root_.SheafOfModules.id_val, id_tensorHom]

/-- The left unitor of sheaves of modules is the sheafification of the left unitor of the
sectionwise tensor product, read through the unit comparison `sheafificationUnitIso`. -/
theorem _root_.SheafOfModules.leftUnitor_hom_eq (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (λ_ M).hom = ((sheafificationUnitIso R).inv ⊗ₘ (sheafificationIso _ M).inv) ≫
      Functor.LaxMonoidal.μ (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))
        (𝟙_ _) M.val ≫
      (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map (λ_ M.val).hom ≫
        (sheafificationIso _ M).hom := by
  rw [Functor.Monoidal.map_leftUnitor]
  erw [sheafification_η R]
  simp only [assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_def', ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, id_comp]
  -- The unit `SheafOfModules.unit` produced by the unit comparison is `𝟙_` by `tensorUnit_eq`.
  exact ((leftUnitor_naturality_assoc _ _).trans (by rw [Iso.inv_hom_id, comp_id])).symm

/-- The right unitor of sheaves of modules is the sheafification of the right unitor of the
sectionwise tensor product, read through the unit comparison `sheafificationUnitIso`. -/
theorem _root_.SheafOfModules.rightUnitor_hom_eq (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (ρ_ M).hom = ((sheafificationIso _ M).inv ⊗ₘ (sheafificationUnitIso R).inv) ≫
      Functor.LaxMonoidal.μ (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj))
        M.val (𝟙_ _) ≫
      (PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)).map (ρ_ M.val).hom ≫
        (sheafificationIso _ M).hom := by
  rw [Functor.Monoidal.map_rightUnitor]
  erw [sheafification_η R]
  simp only [assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_def, ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, whiskerLeft_id]
  -- The unit `SheafOfModules.unit` produced by the unit comparison is `𝟙_` by `tensorUnit_eq`.
  exact ((rightUnitor_naturality_assoc _ _).trans (by rw [Iso.inv_hom_id, comp_id])).symm

section Forget

variable (R)

/-- Sheafification of presheaves of modules is left adjoint to the inclusion
`SheafOfModules.forget` of sheaves of modules. This is Mathlib's
`PresheafOfModules.sheafificationAdjunction` along the identity of the sheaf of rings, whose
right adjoint `forget ⋙ restrictScalars (𝟙 _)` is definitionally `forget`. -/
def sheafificationForgetAdjunction :
    PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj) ⊣
      _root_.SheafOfModules.forget (ringCatSheaf R) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)

/-- The unit of `sheafificationForgetAdjunction` is the original sheafification unit. -/
lemma sheafificationForgetAdjunction_unit_app
    (P : PresheafOfModules.{u} (ringCatSheaf R).obj) :
    (sheafificationForgetAdjunction R).unit.app P =
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app P :=
  (rfl)

/-- The counit of `sheafificationForgetAdjunction` at a sheaf of modules `M` is the
identification `sheafificationIso` of the sheafification of `M.val` with `M`. -/
lemma sheafificationForgetAdjunction_counit_app (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (sheafificationForgetAdjunction R).counit.app M = (sheafificationIso _ M).hom :=
  (sheafificationIso_hom _ M).symm

/-- The inclusion of sheaves of modules into presheaves of modules is lax monoidal, as the right
adjoint of the monoidal functor sheafification. Its tensor map `M.val ⊗ N.val ⟶ (M ⊗ N).val` is
the unit of sheafification (`SheafOfModules.forget_μ`), and its unit map is the identity
(`SheafOfModules.forget_ε`). -/
instance forgetLaxMonoidal : (_root_.SheafOfModules.forget (ringCatSheaf R)).LaxMonoidal :=
  (sheafificationForgetAdjunction R).rightAdjointLaxMonoidal

/-- The inclusion of sheaves of modules into presheaves of modules respects symmetry, as the
right adjoint of braided monoidal sheafification. -/
instance forgetLaxBraided : (_root_.SheafOfModules.forget (ringCatSheaf R)).LaxBraided where
  toLaxMonoidal := forgetLaxMonoidal R
  braided := (sheafificationForgetAdjunction R).μ_comp_map_braiding_hom fun X Y ↦ by
    rw [Functor.map_braiding (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)) X Y]
    simp only [assoc, Functor.Monoidal.μ_δ, comp_id]

/-- The unit map of the inclusion of sheaves of modules into presheaves of modules is the
identity. -/
@[simp]
lemma forget_ε : Functor.LaxMonoidal.ε (_root_.SheafOfModules.forget (ringCatSheaf R)) = 𝟙 _ := by
  have h : (sheafificationUnitIso R).hom =
      (sheafificationForgetAdjunction R).counit.app (𝟙_ _) :=
    sheafificationUnitIso_hom R
  rw [forgetLaxMonoidal, Adjunction.rightAdjointLaxMonoidal_ε]
  erw [sheafification_η R, h]
  exact ((sheafificationForgetAdjunction R).homEquiv_unit _ _ _).trans
    ((sheafificationForgetAdjunction R).right_triangle_components (𝟙_ _))

/-- The tensor map `M.val ⊗ N.val ⟶ (M ⊗ N).val` of the inclusion of sheaves of modules into
presheaves of modules is the unit of sheafification, followed by the identification
`tensorUnderlyingIso` of `M ⊗ N` with the sheafification of `M.val ⊗ N.val`. -/
lemma forget_μ (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N =
      (sheafificationForgetAdjunction R).unit.app (M.val ⊗ N.val) ≫
        (_root_.SheafOfModules.forget (ringCatSheaf R)).map (M.tensorUnderlyingIso N).inv := by
  rw [forgetLaxMonoidal, Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit,
    SheafOfModules.tensorUnderlyingIso_inv, ← sheafificationForgetAdjunction_counit_app,
    ← sheafificationForgetAdjunction_counit_app]
  rfl

/-- The tensor comparison of the original sheafification adjunction agrees with the
canonical tensor comparison of the forgetful functor. This identifies the comparison data
even when the right adjoint is presented with restriction of scalars along the identity. -/
theorem _root_.SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ
    (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    letI := (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringCatSheaf R).obj)).rightAdjointLaxMonoidal
    Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)) M N =
      @Functor.LaxMonoidal.μ _ _ _ _ _ _
        (_root_.SheafOfModules.forget (ringCatSheaf R)) (forgetLaxMonoidal R) M N := by
  let := (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).rightAdjointLaxMonoidal
  rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit, forget_μ,
    sheafificationForgetAdjunction, SheafOfModules.tensorUnderlyingIso_inv,
    sheafificationIso_hom, sheafificationIso_hom]
  -- Restriction of scalars along the identity acts definitionally as the identity on morphisms.
  rfl

variable {R}

/-- A morphism out of `M ⊗ N`, precomposed on underlying presheaves with the tensor map
`M.val ⊗ N.val ⟶ (M ⊗ N).val` of `forget`, is the transpose along sheafification of the morphism
read through `tensorUnderlyingIso`. -/
lemma forget_μ_comp_map {M N P : _root_.SheafOfModules.{u} (ringCatSheaf R)} (p : M ⊗ N ⟶ P) :
    Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N ≫
        (_root_.SheafOfModules.forget (ringCatSheaf R)).map p =
      (sheafificationForgetAdjunction R).homEquiv _ _ ((M.tensorUnderlyingIso N).inv ≫ p) := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← assoc, forget_μ]
  -- The two sides differ only in how the source of the unit is written: as `M.val ⊗ N.val`, or
  -- as the tensor product of the images of `M` and `N` under `forget`.
  rfl

/-- The sheafification unit transports a binary presheaf operation to its sheafification,
expressed on sheaves identified with the sheafified source and target presheaves. -/
theorem sheafificationUnit_tensor_comp {P Q T : PresheafOfModules.{u} (ringCatSheaf R).obj}
    {M N L : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    (eM : M ≅ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj P)
    (eN : N ≅ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj Q)
    (eL : L ≅ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj T)
    (m : P ⊗ Q ⟶ T) :
    let S := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
    let G := _root_.SheafOfModules.forget (ringCatSheaf R)
    let η := (sheafificationForgetAdjunction R).unit
    ((η.app P ≫ G.map eM.inv) ⊗ₘ (η.app Q ≫ G.map eN.inv)) ≫
        Functor.LaxMonoidal.μ G M N ≫
        G.map ((eM.hom ⊗ₘ eN.hom) ≫ Functor.LaxMonoidal.μ S P Q ≫ S.map m ≫ eL.inv) =
      m ≫ η.app T ≫ G.map eL.inv := by
  dsimp only
  let G := _root_.SheafOfModules.forget (ringCatSheaf R)
  let S := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let η := (sheafificationForgetAdjunction R).unit
  rw [G.map_comp, G.map_comp, G.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
  -- The ring and commutative-ring presentations of the identity agree after reduction.
  erw [CategoryTheory.Functor.map_id, Category.comp_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  have h : η.app (P ⊗ Q) = (η.app P ⊗ₘ η.app Q) ≫
      Functor.LaxMonoidal.μ G _ _ ≫ G.map (Functor.LaxMonoidal.μ S P Q) :=
    (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.tensor (τ := η) P Q)
  simp only [Functor.map_comp]
  erw [← reassoc_of% h]
  exact (η.naturality_assoc m _).symm

/-- Under `tensorUnderlyingIso`, the tensor map of the forgetful functor is the
sheafification unit on the sectionwise tensor product. -/
lemma forget_μ_comp_tensorUnderlyingIso_hom (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules.{u} (ringCatSheaf R)) :
    Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N ≫
        (_root_.SheafOfModules.forget (ringCatSheaf R)).map (M.tensorUnderlyingIso N).hom =
      (sheafificationForgetAdjunction R).unit.app (M.val ⊗ N.val) := by
  rw [forget_μ_comp_map, Iso.inv_hom_id, Adjunction.homEquiv_id]

/-- Read in `tensorProduct R M N` through `tensorUnderlyingIso` and `tensorProductIso`, the image
of a pure tensor `m ⊗ n` of sections over `W` under the tensor map of `forget` is the pure-tensor
section `tensorProductTmul R W m n`. -/
lemma tensorUnderlyingIso_trans_tensorProductIso_symm_hom_val_app_μ_app_tmul
    (R : Sheaf J CommRingCat.{u}) (M N : SheafOfModules.{u} (ringCatSheaf R)) (W : Cᵒᵖ)
    (m : M.val.obj W) (n : N.val.obj W) :
    (M.tensorUnderlyingIso N ≪≫ (tensorProductIso R M N).symm).hom.val.app W
        ((Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N).app W
          (m ⊗ₜ[R.obj.obj W] n)) =
      tensorProductTmul R W m n := by
  have h := congrArg (fun g ↦ g.app W (m ⊗ₜ[R.obj.obj W] n))
    (forget_μ_comp_tensorUnderlyingIso_hom R M N)
  rw [sheafificationForgetAdjunction_unit_app] at h
  rw [Iso.trans_hom, Iso.symm_hom, _root_.SheafOfModules.comp_val, PresheafOfModules.comp_app,
    tensorProductTmul_def]
  -- Both sides evaluate composites on `m ⊗ n`: the goal that of `tensorUnderlyingIso` followed by
  -- the inverse of `tensorProductIso`, and `h` that of `μ` followed by `forget.map`. Neither is
  -- rewritten by `ModuleCat.comp_apply` and `forget_map`, because the sections of `forget.obj M`
  -- and of `M.val` agree only after unfolding `forget`.
  exact congrArg ((tensorProductIso R M N).inv.val.app W) h

/-- Two morphisms out of a tensor product `M ⊗ N` of sheaves of modules agree as soon as they
agree on the sectionwise tensor product `M.val ⊗ N.val` of the underlying presheaves of modules,
that is, after precomposition with the tensor map of `forget`. -/
lemma tensor_hom_ext {M N P : _root_.SheafOfModules.{u} (ringCatSheaf R)} {p q : M ⊗ N ⟶ P}
    (h : Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N ≫
        (_root_.SheafOfModules.forget (ringCatSheaf R)).map p =
      Functor.LaxMonoidal.μ (_root_.SheafOfModules.forget (ringCatSheaf R)) M N ≫
        (_root_.SheafOfModules.forget (ringCatSheaf R)).map q) :
    p = q := by
  rw [forget_μ_comp_map, forget_μ_comp_map] at h
  exact (cancel_epi _).mp (((sheafificationForgetAdjunction R).homEquiv _ _).injective h)

end Forget

end SheafOfModules

end

end TauCeti
