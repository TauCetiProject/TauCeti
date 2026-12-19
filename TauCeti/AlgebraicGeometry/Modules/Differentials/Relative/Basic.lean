/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.Topology.Sheaves.CommRingCat
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Relative differentials of a morphism of schemes

For `f : X ⟶ S`, the sheaf of relative Kähler differentials is obtained by sheafifying
the differentials of the map from the inverse-image structure presheaf to the structure
presheaf of `X`. The universal property describes derivations vanishing on functions pulled
back from `S`.

The sheaf vanishes on open immersions, commutes with restriction to an open subscheme of
the source, and is unchanged by factoring through an open subscheme of the target.
These constructions are the relative differentials of the Stacks Project, Tag 01UM.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace PresheafOfModulesOfCommRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The presheaf inverse image of the structure sheaf of the target of a scheme morphism. -/
abbrev inverseImageStructurePresheaf : TopCat.Presheaf CommRingCat.{u} X :=
  (TopCat.Presheaf.pullback CommRingCat f.base).obj S.presheaf

/-- The structural morphism from the inverse-image structure presheaf to `𝒪_X`. -/
def inverseImageStructurePresheafHom : f.inverseImageStructurePresheaf ⟶ X.presheaf :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).homEquiv _ _).symm f.c

/-- The adjunction unit followed by the pushforward of the structural morphism is `f.c`. -/
@[reassoc (attr := simp)]
lemma unit_app_comp_pushforward_map_inverseImageStructurePresheafHom :
    (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app S.presheaf ≫
      (TopCat.Presheaf.pushforward CommRingCat f.base).map f.inverseImageStructurePresheafHom =
        f.c :=
  (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- Maps on sections over inverse images factor through the inverse-image presheaf. -/
lemma appLE_eq_inverseImageStructurePresheafHom_app (U : S.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V h =
      ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app
          S.presheaf).app (op U) ≫
        f.inverseImageStructurePresheaf.map (homOfLE h).op ≫
          f.inverseImageStructurePresheafHom.app (op V) := by
  rw [f.inverseImageStructurePresheafHom.naturality, ← Category.assoc]
  have he := NatTrans.congr_app f.unit_app_comp_pushforward_map_inverseImageStructurePresheafHom
    (op U)
  rw [NatTrans.comp_app] at he
  -- The pushforward component is definitionally the component on the preimage open.
  erw [he]
  -- `appLE` is the comorphism on `U` followed by restriction to `V`.
  rfl

/-- The sheaf `Ω¹_{X/S}` of relative Kähler differentials. -/
@[expose, stacks 01UM]
def relativeDifferentials : X.Modules :=
  X.relativeDifferentialsOfPresheaf f.inverseImageStructurePresheafHom

/-- The universal derivation from the structure sheaf to `Ω¹_{X/S}`. -/
@[expose] def relativeDifferentialsDerivation :
    Derivation' (R := X.presheaf) f.relativeDifferentials.val f.inverseImageStructurePresheafHom :=
  X.universalDerivationOfPresheaf f.inverseImageStructurePresheafHom

/-- Transport of the differential sheaf along equality of scheme morphisms preserves
universal differentials. -/
lemma relativeDifferentials_congr_hom_app_d {g : X ⟶ S} (e : f = g)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (eqToIso (congrArg relativeDifferentials e)).hom.val.app U
      (f.relativeDifferentialsDerivation.d a) =
      g.relativeDifferentialsDerivation.d a := by
  subst g
  exact Scheme.Modules.Hom.id_val_app_apply _ _

/-- Maps out of `Ω¹_{X/S}` represent derivations relative to the inverse-image presheaf. -/
def relativeDifferentialsHomEquiv (M : X.Modules) :
    (f.relativeDifferentials ⟶ M) ≃ Derivation' (R := X.presheaf) M.val
      f.inverseImageStructurePresheafHom :=
  X.relativeDifferentialsOfPresheafHomEquiv f.inverseImageStructurePresheafHom M

/-- The equivalence sends a morphism to the universal derivation followed by that morphism. -/
@[simp]
lemma relativeDifferentialsHomEquiv_apply {M : X.Modules}
    (g : f.relativeDifferentials ⟶ M) :
    f.relativeDifferentialsHomEquiv M g = f.relativeDifferentialsDerivation.postcomp g.val :=
  X.relativeDifferentialsOfPresheafHomEquiv_apply f.inverseImageStructurePresheafHom g

/-- Maps out of differentials are equal if they agree on the differentials of all sections. -/
@[ext]
lemma relativeDifferentials_hom_ext {M : X.Modules} {g h : f.relativeDifferentials ⟶ M}
    (he : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      g.val.app U (f.relativeDifferentialsDerivation.d a) =
        h.val.app U (f.relativeDifferentialsDerivation.d a)) : g = h := by
  apply (f.relativeDifferentialsHomEquiv M).injective
  rw [relativeDifferentialsHomEquiv_apply, relativeDifferentialsHomEquiv_apply]
  ext U a
  exact he U a

/-- If the structural morphism is surjective on sections, relative differentials vanish. -/
lemma isZero_relativeDifferentials_of_surjective
    (h : ∀ U, Function.Surjective (f.inverseImageStructurePresheafHom.app U)) :
    IsZero f.relativeDifferentials := by
  rw [IsZero.iff_id_eq_zero]
  apply f.relativeDifferentials_hom_ext
  intro U x
  obtain ⟨a, rfl⟩ := h U x
  rw [Derivation'.d_app]
  simp

/-- The sheaf of relative differentials of an open immersion vanishes. -/
lemma isZero_relativeDifferentials [IsOpenImmersion f] : IsZero f.relativeDifferentials := by
  refine f.isZero_relativeDifferentials_of_surjective fun U y ↦ ?_
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.appIso U.unop).hom).2 y
  rw [appIso_hom', appLE_eq_inverseImageStructurePresheafHom_app]
  exact ⟨_, rfl⟩

variable (X) in
/-- The sheaf of relative differentials of the identity morphism vanishes. -/
lemma isZero_relativeDifferentials_id : IsZero (𝟙 X : X ⟶ X).relativeDifferentials :=
  isZero_relativeDifferentials _

/-- Every section of the inverse-image presheaf is represented by a section on a target open
whose inverse image contains the source open. -/
lemma exists_appLE_eq_inverseImageStructurePresheafHom_app (W : X.Opens)
    (x : f.inverseImageStructurePresheaf.obj (op W)) :
    ∃ (V : S.Opens) (e : W ≤ f ⁻¹ᵁ V) (a : Γ(S, V)),
      f.inverseImageStructurePresheafHom.app (op W) x = f.appLE V W e a := by
  have : IsFiltered (CostructuredArrow (Opens.map f.base).op (op W)) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence _ _)
  obtain ⟨g, a, rfl⟩ := Concrete.isColimit_exists_rep _
    ((Opens.map f.base).op.isPointwiseLeftKanExtensionLeftKanExtensionUnit S.presheaf (op W)) x
  refine ⟨g.left.unop, leOfHom g.hom.unop, a, ?_⟩
  rw [appLE_eq_inverseImageStructurePresheafHom_app]
  have : ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app
      S.presheaf).app g.left ≫ f.inverseImageStructurePresheaf.map
          (homOfLE (leOfHom g.hom.unop)).op =
      ((Functor.LeftExtension.mk _ ((Opens.map f.base).op.leftKanExtensionUnit
        S.presheaf)).coconeAt (op W)).ι.app g := by
    rw [TopCat.Presheaf.pullbackPushforwardAdjunction, Functor.lanAdjunction_unit]
    -- The pointwise Kan extension cocone uses the unit followed by restriction along `g.hom`.
    rfl
  rw [← Category.assoc, this]
  -- Both sides now apply the structural morphism to the same cocone representative.
  rfl

/-- Each pulled-back function is in the image of the structural morphism. -/
lemma exists_inverseImageStructurePresheafHom_app_eq_app (V : S.Opens) (a : Γ(S, V)) :
    ∃ x, f.inverseImageStructurePresheafHom.app (op (f ⁻¹ᵁ V)) x = f.app V a := by
  rw [app_eq_appLE, appLE_eq_inverseImageStructurePresheafHom_app]
  exact ⟨_, rfl⟩

variable {f} in
/-- Relative derivations vanish on functions pulled back from the base. -/
lemma _root_.PresheafOfModulesOfCommRing.Derivation'.d_hom_app
    {M : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (D : M.Derivation' f.inverseImageStructurePresheafHom) (V : S.Opens) (a : Γ(S, V)) :
    D.d (X := op (f ⁻¹ᵁ V)) (f.app V a) = 0 := by
  obtain ⟨x, hx⟩ := f.exists_inverseImageStructurePresheafHom_app_eq_app V a
  rw [← hx]
  exact D.d_app x

variable {f} in
/-- Relative derivations also vanish on restrictions of functions pulled back from the base. -/
lemma _root_.PresheafOfModulesOfCommRing.Derivation'.d_hom_appLE
    {M : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (D : M.Derivation' f.inverseImageStructurePresheafHom) (V : S.Opens) (W : X.Opens)
    (e : W ≤ f ⁻¹ᵁ V) (a : Γ(S, V)) : D.d (f.appLE V W e a) = 0 := by
  -- The section map to `W` is pullback followed by restriction.
  change D.d (X.presheaf.map (homOfLE e).op (f.app V a)) = 0
  rw [D.d_map, D.d_hom_app]
  exact map_zero _

/-- Construct a derivation relative to the inverse-image structure presheaf from a family of
derivations compatible with restrictions that vanish on pullbacks of functions. -/
def derivationMk {M : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (d : ∀ {U : X.Opensᵒᵖ}, X.presheaf.obj U →+ M.obj U)
    (d_mul : ∀ {U : X.Opensᵒᵖ} (a b : X.presheaf.obj U), d (a * b) = a • d b + b • d a)
    (d_map : ∀ {U V : X.Opensᵒᵖ} (i : U ⟶ V) (x : X.presheaf.obj U),
      d (X.presheaf.map i x) = M.map i (d x))
    (d_app : ∀ (V : S.Opens) (a : Γ(S, V)), d (U := op (f ⁻¹ᵁ V)) (f.app V a) = 0) :
    M.Derivation' f.inverseImageStructurePresheafHom where
  d := d
  d_mul := d_mul
  d_map := d_map
  d_app {W} x := by
    obtain ⟨V, e, a, hx⟩ := f.exists_appLE_eq_inverseImageStructurePresheafHom_app W.unop x
    -- Unfold the identity functor in the vanishing condition to use the section representative.
    change d (f.inverseImageStructurePresheafHom.app (op W.unop) x) = 0
    rw [hx]
    -- The map on a smaller open is pullback followed by restriction.
    change d (X.presheaf.map (homOfLE e).op (f.app V a)) = 0
    rw [d_map, d_app]
    exact map_zero _

/-- The constructor preserves the specified local derivative. -/
@[simp]
lemma derivationMk_d {M : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (d : ∀ {U : X.Opensᵒᵖ}, X.presheaf.obj U →+ M.obj U)
    (d_mul : ∀ {U : X.Opensᵒᵖ} (a b : X.presheaf.obj U), d (a * b) = a • d b + b • d a)
    (d_map : ∀ {U V : X.Opensᵒᵖ} (i : U ⟶ V) (x : X.presheaf.obj U),
      d (X.presheaf.map i x) = M.map i (d x))
    (d_app : ∀ (V : S.Opens) (a : Γ(S, V)), d (U := op (f ⁻¹ᵁ V)) (f.app V a) = 0)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (f.derivationMk d d_mul d_map d_app).d a = d a := by
  unfold derivationMk
  rfl

/-- Derivations relative to a scheme morphism can equivalently be presented as derivations of
its direct-image structure morphism. -/
def derivationEquiv (M : PresheafOfModulesOfCommRing.{u} X.presheaf) :
    M.Derivation' f.inverseImageStructurePresheafHom ≃ M.Derivation f.c where
  toFun d := {
    d := d.d
    d_mul := d.d_mul
    d_map := d.d_map
    d_app := fun {U} a => d.d_hom_app U.unop a }
  invFun d := f.derivationMk d.d d.d_mul d.d_map fun _ a => d.d_app a
  left_inv d := by ext; rfl
  right_inv d := by ext; rfl

/-- The direct-image presentation has the same local derivatives. -/
@[simp]
lemma derivationEquiv_apply_d {M : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (D : M.Derivation' f.inverseImageStructurePresheafHom) {U : X.Opensᵒᵖ}
    (a : X.presheaf.obj U) : (f.derivationEquiv M D).d a = D.d a := by
  unfold derivationEquiv
  rfl

/-- The inverse-image presentation has the same local derivatives. -/
@[simp]
lemma derivationEquiv_symm_apply_d {M : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (D : M.Derivation f.c) {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    ((f.derivationEquiv M).symm D).d a = D.d a := by
  unfold derivationEquiv
  rfl

/-- The inverse of the universal equivalence sends the universal differential of a local
function to its derivative. -/
lemma relativeDifferentialsHomEquiv_symm_app_d {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val f.inverseImageStructurePresheafHom)
    {U : X.Opensᵒᵖ} (x : X.presheaf.obj U) :
    ((f.relativeDifferentialsHomEquiv M).symm D).val.app U
      (f.relativeDifferentialsDerivation.d x) = D.d x :=
  X.relativeDifferentialsOfPresheafHomEquiv_symm_app_d _ D x

section IsoOfDerivation

variable {S₁ S₂ : Scheme.{u}} (f₁ : X ⟶ S₁) (f₂ : X ⟶ S₂)
    (h₁ : ∀ (M : X.Modules) (D : Derivation' (R := X.presheaf) M.val
        f₁.inverseImageStructurePresheafHom) (V : S₂.Opens)
      (a : Γ(S₂, V)), D.d (X := op (f₂ ⁻¹ᵁ V)) (f₂.app V a) = 0)
    (h₂ : ∀ (M : X.Modules) (D : Derivation' (R := X.presheaf) M.val
        f₂.inverseImageStructurePresheafHom) (V : S₁.Opens)
      (a : Γ(S₁, V)), D.d (X := op (f₁ ⁻¹ᵁ V)) (f₁.app V a) = 0)

/-- Two morphisms from the same source whose relative derivations satisfy the same vanishing
conditions have canonically isomorphic differential sheaves. -/
def relativeDifferentialsIsoOfDerivation : f₁.relativeDifferentials ≅ f₂.relativeDifferentials :=
  X.relativeDifferentialsOfPresheafIso
    (f₁.derivationMk f₂.relativeDifferentialsDerivation.d
      f₂.relativeDifferentialsDerivation.d_mul f₂.relativeDifferentialsDerivation.d_map
      (h₂ _ f₂.relativeDifferentialsDerivation))
    (f₂.derivationMk f₁.relativeDifferentialsDerivation.d
      f₁.relativeDifferentialsDerivation.d_mul f₁.relativeDifferentialsDerivation.d_map
      (h₁ _ f₁.relativeDifferentialsDerivation))
    (fun _ a ↦ f₁.derivationMk_d _ _ _ _ a) (fun _ a ↦ f₂.derivationMk_d _ _ _ _ a)

/-- The comparison sends the differential of a section to the corresponding differential. -/
lemma relativeDifferentialsIsoOfDerivation_hom_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsIsoOfDerivation f₁ f₂ h₁ h₂).hom.val.app U
      (f₁.relativeDifferentialsDerivation.d a) = f₂.relativeDifferentialsDerivation.d a := by
  unfold relativeDifferentialsIsoOfDerivation
  exact X.relativeDifferentialsOfPresheafIso_hom_app_d _ _ _ _ a

/-- The inverse comparison sends each differential back to the original differential. -/
lemma relativeDifferentialsIsoOfDerivation_inv_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsIsoOfDerivation f₁ f₂ h₁ h₂).inv.val.app U
      (f₂.relativeDifferentialsDerivation.d a) = f₁.relativeDifferentialsDerivation.d a := by
  unfold relativeDifferentialsIsoOfDerivation
  exact X.relativeDifferentialsOfPresheafIso_inv_app_d _ _ _ _ a

end IsoOfDerivation

/-- Factoring through an open subscheme of the target does not change relative differentials. -/
def relativeDifferentialsCompIso {V : Scheme.{u}} (g : X ⟶ V) (i : V ⟶ S)
    [IsOpenImmersion i] : (g ≫ i).relativeDifferentials ≅ g.relativeDifferentials :=
  relativeDifferentialsIsoOfDerivation _ _
    (fun M D W b ↦ by
      obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (i.appIso W).hom).2 b
      have h : (i.appIso W).hom ≫ g.app W = (g ≫ i).app (i ''ᵁ W) ≫
          X.presheaf.map (homOfLE (show g ⁻¹ᵁ W ≤ g ⁻¹ᵁ (i ⁻¹ᵁ (i ''ᵁ W)) by
            rw [i.preimage_image_eq])).op := by
        rw [appIso_hom, Category.assoc, g.naturality, ← Category.assoc, ← comp_app]
        -- The naturality map for `g` is the restriction between the two preimage opens.
        rfl
      rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply]
      -- The preimage under the composite agrees definitionally with the iterated preimage.
      erw [D.d_map, D.d_hom_app]
      exact map_zero _)
    (fun M D W a ↦ by
      -- The section map of the composite is the composite of the section maps.
      change D.d (g.app _ (i.app W a)) = 0
      exact D.d_hom_app _ _)

/-- The comparison for a composite with an open immersion preserves local differentials. -/
lemma relativeDifferentialsCompIso_hom_app_d {V : Scheme.{u}} (g : X ⟶ V) (i : V ⟶ S)
    [IsOpenImmersion i] {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsCompIso g i).hom.val.app U ((g ≫ i).relativeDifferentialsDerivation.d a) =
      g.relativeDifferentialsDerivation.d a := by
  unfold relativeDifferentialsCompIso
  exact relativeDifferentialsIsoOfDerivation_hom_app_d _ _ _ _ a

/-- The inverse comparison for a composite with an open immersion preserves differentials. -/
lemma relativeDifferentialsCompIso_inv_app_d {V : Scheme.{u}} (g : X ⟶ V) (i : V ⟶ S)
    [IsOpenImmersion i] {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsCompIso g i).inv.val.app U (g.relativeDifferentialsDerivation.d a) =
      (g ≫ i).relativeDifferentialsDerivation.d a := by
  unfold relativeDifferentialsCompIso
  exact relativeDifferentialsIsoOfDerivation_inv_app_d _ _ _ _ a

section Restrict

variable {U : Scheme.{u}} (j : U ⟶ X)

/-- A relative derivation on the source induces a derivation on the target of the morphism `j`
into the pushforward module. -/
def relativePushforwardDerivation {M : U.Modules}
    (D : Derivation' (R := U.presheaf) M.val (j ≫ f).inverseImageStructurePresheafHom) :
    Derivation' (R := X.presheaf) ((Modules.pushforward j).obj M).val
      f.inverseImageStructurePresheafHom :=
  j.pushforwardDerivationOfPresheaf f.inverseImageStructurePresheafHom D fun W a ↦ by
    obtain ⟨V, e, b, h⟩ := f.exists_appLE_eq_inverseImageStructurePresheafHom_app W.unop a
    rw [h, ← ConcreteCategory.comp_apply, j.app_eq_appLE, appLE_comp_appLE]
    exact D.d_hom_appLE _ _ _ _

/-- The pushed derivation differentiates the pullback of each local function. -/
@[simp]
lemma relativePushforwardDerivation_d {M : U.Modules}
    (D : Derivation' (R := U.presheaf) M.val (j ≫ f).inverseImageStructurePresheafHom)
    (W : X.Opens) (s : Γ(X, W)) :
    (f.relativePushforwardDerivation j D).d s = D.d (j.app W s) := by
  unfold relativePushforwardDerivation
  exact j.pushforwardDerivationOfPresheaf_d _ D _ W s

variable [IsOpenImmersion j]

/-- A relative derivation restricts to an open subscheme by identifying functions there with
functions on its image. -/
def relativeRestrictDerivation {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val f.inverseImageStructurePresheafHom) :
    Derivation' (R := U.presheaf) (M.restrict j).val (j ≫ f).inverseImageStructurePresheafHom :=
  (j ≫ f).derivationMk
    (fun {W} ↦ (D.d (X := op (j ''ᵁ W.unop))).comp (j.appIso W.unop).inv.hom.toAddMonoidHom)
    (fun {W} a b ↦
      (congrArg D.d (map_mul (j.appIso W.unop).inv.hom a b)).trans (D.d_mul _ _))
    (fun {W₁ W₂} i x ↦ by
      -- Restriction on modules is precomposition with the image functor on opens.
      change D.d ((j.appIso W₂.unop).inv (U.presheaf.map i x)) =
        M.val.map (j.opensFunctor.op.map i) (D.d ((j.appIso W₁.unop).inv x))
      rw [← ConcreteCategory.comp_apply, appIso_inv_naturality, ConcreteCategory.comp_apply]
      exact D.d_map _ _)
    (fun V a ↦ by
      -- The new base map pulls back along both morphisms; identify the image open via appIso.
      change D.d ((j.appIso (j ⁻¹ᵁ (f ⁻¹ᵁ V))).inv (j.app (f ⁻¹ᵁ V) (f.app V a))) = 0
      rw [← ConcreteCategory.comp_apply (j.app _), app_appIso_inv]
      -- The ring restriction and the module restriction have the same underlying preimage open.
      erw [D.d_map, D.d_hom_app]
      exact map_zero _)

/-- The restricted derivation differentiates the corresponding function on the image open. -/
@[simp]
lemma relativeRestrictDerivation_d {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val f.inverseImageStructurePresheafHom)
    (W : U.Opens) (t : Γ(U, W)) :
    (f.relativeRestrictDerivation j D).d t = D.d ((j.appIso W).inv t) := by
  unfold relativeRestrictDerivation derivationMk
  rfl

private def restrictionHom : f.relativeDifferentials.restrict j ⟶
    (j ≫ f).relativeDifferentials :=
  ((Modules.restrictAdjunction j).homEquiv _ _).symm
    ((f.relativeDifferentialsHomEquiv _).symm
      (f.relativePushforwardDerivation j (j ≫ f).relativeDifferentialsDerivation))

private def restrictionInv : (j ≫ f).relativeDifferentials ⟶
    f.relativeDifferentials.restrict j :=
  ((j ≫ f).relativeDifferentialsHomEquiv _).symm
    (f.relativeRestrictDerivation j f.relativeDifferentialsDerivation)

private lemma restrictionInv_app_d {W : U.Opensᵒᵖ} (t : U.presheaf.obj W) :
    (f.restrictionInv j).val.app W ((j ≫ f).relativeDifferentialsDerivation.d t) =
      f.relativeDifferentialsDerivation.d ((j.appIso W.unop).inv t) :=
  (relativeDifferentialsHomEquiv_symm_app_d _ _ _).trans
    (f.relativeRestrictDerivation_d j _ W.unop t)

private lemma restrictionHom_app_d (W : U.Opens) (s : Γ(X, j ''ᵁ W)) :
    (f.restrictionHom j).val.app (op W) (f.relativeDifferentialsDerivation.d s) =
      (j ≫ f).relativeDifferentials.val.map (eqToHom (j.preimage_image_eq W).symm).op
        ((j ≫ f).relativeDifferentialsDerivation.d (j.app (j ''ᵁ W) s)) := by
  rw [restrictionHom, Adjunction.homEquiv_counit]
  -- The restriction adjunction counit evaluates on the image of the source open.
  change (j ≫ f).relativeDifferentials.val.map (eqToHom (j.preimage_image_eq W).symm).op
    (((f.relativeDifferentialsHomEquiv _).symm
      (f.relativePushforwardDerivation j (j ≫ f).relativeDifferentialsDerivation)).app (j ''ᵁ W)
        (f.relativeDifferentialsDerivation.d s)) = _
  exact congrArg _ ((f.relativeDifferentialsHomEquiv_symm_app_d _ _).trans
    (f.relativePushforwardDerivation_d j _ _ _))

private lemma restrictionInv_comp_restrictionHom :
    f.restrictionInv j ≫ f.restrictionHom j = 𝟙 _ := by
  apply (j ≫ f).relativeDifferentials_hom_ext
  intro W t
  -- Evaluate the composite of module morphisms on the universal differential.
  change (f.restrictionHom j).val.app W
    ((f.restrictionInv j).val.app W
      ((j ≫ f).relativeDifferentialsDerivation.d t)) = (j ≫ f).relativeDifferentialsDerivation.d t
  refine (congrArg (fun m ↦ (f.restrictionHom j).val.app W m)
    (f.restrictionInv_app_d j t)).trans ?_
  refine (f.restrictionHom_app_d j W.unop _).trans ?_
  refine ((j ≫ f).relativeDifferentialsDerivation.d_map
    (eqToHom (j.preimage_image_eq W.unop).symm).op
    (j.app (j ''ᵁ W.unop) ((j.appIso W.unop).inv t))).symm.trans ?_
  exact congrArg _ (ConcreteCategory.congr_hom (j.appIso_inv_app_presheafMap W.unop) t)

private lemma restrictionHom_comp_restrictionInv :
    f.restrictionHom j ≫ f.restrictionInv j = 𝟙 _ := by
  apply ((Modules.restrictAdjunction j).homEquiv _ _).injective
  apply f.relativeDifferentials_hom_ext
  rw [Adjunction.homEquiv_naturality_right, restrictionHom,
    Equiv.apply_symm_apply, Adjunction.homEquiv_id]
  intro W s
  -- The adjunction unit restricts a section to the image of its inverse image open.
  change (f.restrictionInv j).val.app (op (j ⁻¹ᵁ W.unop))
    (((f.relativeDifferentialsHomEquiv _).symm
      (f.relativePushforwardDerivation j (j ≫ f).relativeDifferentialsDerivation)).val.app W
        (f.relativeDifferentialsDerivation.d s)) =
    ((Modules.restrictAdjunction j).unit.app f.relativeDifferentials).val.app W
      (f.relativeDifferentialsDerivation.d s)
  refine (congrArg _ ((f.relativeDifferentialsHomEquiv_symm_app_d _ _).trans
    (f.relativePushforwardDerivation_d j _ W.unop s))).trans ?_
  refine (f.restrictionInv_app_d j _).trans ?_
  refine (congrArg _ (ConcreteCategory.congr_hom (j.app_appIso_inv W.unop) s)).trans ?_
  exact f.relativeDifferentialsDerivation.d_map _ _

/-- Relative differentials commute with restriction to an open subscheme of the source. -/
def relativeDifferentialsRestrictIso :
    f.relativeDifferentials.restrict j ≅ (j ≫ f).relativeDifferentials where
  hom := f.restrictionHom j
  inv := f.restrictionInv j
  hom_inv_id := f.restrictionHom_comp_restrictionInv j
  inv_hom_id := f.restrictionInv_comp_restrictionHom j

/-- The source restriction comparison sends the differential of a function on the image
open to the differential of its pullback. -/
lemma relativeDifferentialsRestrictIso_hom_app_d (W : U.Opens) (s : Γ(X, j ''ᵁ W)) :
    (f.relativeDifferentialsRestrictIso j).hom.val.app (op W)
      (f.relativeDifferentialsDerivation.d s) =
        (j ≫ f).relativeDifferentialsDerivation.d ((j.appIso W).hom s) := by
  unfold relativeDifferentialsRestrictIso
  refine (f.restrictionHom_app_d j W s).trans ?_
  rw [← (j ≫ f).relativeDifferentialsDerivation.d_map, appIso_hom]
  -- The section map of `appIso.hom` uses this same restriction from `j ⁻¹ᵁ (j ''ᵁ W)`.
  rfl

/-- The inverse source restriction comparison differentiates the corresponding function
on the image open. -/
lemma relativeDifferentialsRestrictIso_inv_app_d (W : U.Opens) (t : Γ(U, W)) :
    (f.relativeDifferentialsRestrictIso j).inv.val.app (op W)
      ((j ≫ f).relativeDifferentialsDerivation.d t) =
        f.relativeDifferentialsDerivation.d ((j.appIso W).inv t) := by
  unfold relativeDifferentialsRestrictIso
  exact f.restrictionInv_app_d j t

end Restrict

end

end AlgebraicGeometry.Scheme.Hom
