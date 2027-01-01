/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Relative differentials of a morphism of schemes

For `f : X ⟶ S`, the sheaf of relative Kähler differentials is obtained by sheafifying
the differentials of the map from the inverse-image structure presheaf to the structure
presheaf of `X`. The universal property describes derivations vanishing on functions pulled
back from `S`.

The sheaf vanishes when the structure map of presheaves is surjective on sections. It commutes
with restriction to an open subscheme of the source. Factoring through a base with vanishing
relative differentials does not change the sheaf.
For a composite `X ⟶ S ⟶ T`, `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsCompHom`
sends `da` in `Ω_{X/T}` to `da` in `Ω_{X/S}`.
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

/-- The inverse-image structure sheaf, realized by sheafifying the inverse-image
presheaf of commutative rings. -/
abbrev inverseImageStructureSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  (presheafToSheaf _ CommRingCat.{u}).obj f.inverseImageStructurePresheaf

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
  rw [NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app'] at he
  rw [Scheme.Hom.appLE]
  exact congrArg (fun k ↦ k ≫ X.presheaf.map (homOfLE h).op) he.symm

/-- The sheaf `Ω¹_{X/S}` of relative Kähler differentials. -/
@[stacks 01UM]
def relativeDifferentials : X.Modules :=
  X.relativeDifferentialsOfPresheaf f.inverseImageStructurePresheafHom

/-- The universal derivation from the structure sheaf to `Ω¹_{X/S}`. -/
def universalDerivation :
    Derivation' (R := X.presheaf) f.relativeDifferentials.val f.inverseImageStructurePresheafHom :=
  X.universalDerivationOfPresheaf f.inverseImageStructurePresheafHom

/-- Transport of the differential sheaf along equality of scheme morphisms preserves
universal differentials. -/
lemma relativeDifferentials_congr_hom_app_d {g : X ⟶ S} (e : f = g)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (eqToIso (congrArg relativeDifferentials e)).hom.val.app U
      (f.universalDerivation.d a) =
      g.universalDerivation.d a := by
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
    f.relativeDifferentialsHomEquiv M g = f.universalDerivation.postcomp g.val :=
  X.relativeDifferentialsOfPresheafHomEquiv_apply f.inverseImageStructurePresheafHom g

/-- Every relative derivation is the universal derivation followed by its corresponding map. -/
@[simp]
lemma relativeDifferentialsHomEquiv_symm_fac {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val f.inverseImageStructurePresheafHom) :
    f.universalDerivation.postcomp ((f.relativeDifferentialsHomEquiv M).symm D).val = D :=
  X.relativeDifferentialsOfPresheafHomEquiv_symm_fac f.inverseImageStructurePresheafHom D

/-- The relative universal property is natural in the target module. -/
lemma relativeDifferentialsHomEquiv_comp {M N : X.Modules}
    (g : f.relativeDifferentials ⟶ M) (h : M ⟶ N) :
    f.relativeDifferentialsHomEquiv N (g ≫ h) =
      (f.relativeDifferentialsHomEquiv M g).postcomp h.val :=
  X.relativeDifferentialsOfPresheafHomEquiv_comp f.inverseImageStructurePresheafHom g h

/-- Maps out of differentials are equal if they agree on the differentials of all sections. -/
@[ext]
lemma relativeDifferentials_hom_ext {M : X.Modules} {g h : f.relativeDifferentials ⟶ M}
    (he : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      g.val.app U (f.universalDerivation.d a) =
        h.val.app U (f.universalDerivation.d a)) : g = h :=
  X.relativeDifferentialsOfPresheaf_hom_ext f.inverseImageStructurePresheafHom he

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

/-- Every section of the inverse-image presheaf is represented by a section on a target open
whose inverse image contains the source open. -/
lemma exists_inverseImageStructurePresheafHom_app_eq_appLE (W : X.Opens)
    (x : f.inverseImageStructurePresheaf.obj (op W)) :
    ∃ (V : S.Opens) (e : W ≤ f ⁻¹ᵁ V) (a : Γ(S, V)),
      f.inverseImageStructurePresheafHom.app (op W) x = f.appLE V W e a := by
  obtain ⟨g, a, rfl⟩ := Concrete.isColimit_exists_rep _
    ((Opens.map f.base).op.isPointwiseLeftKanExtensionLeftKanExtensionUnit S.presheaf (op W)) x
  refine ⟨g.left.unop, leOfHom g.hom.unop, a, ?_⟩
  have hg : (homOfLE (leOfHom g.hom.unop)).op = g.hom := Subsingleton.elim _ _
  rw [appLE_eq_inverseImageStructurePresheafHom_app, ← Category.assoc, hg,
    TopCat.Presheaf.pullbackPushforwardAdjunction_unit_app_app_comp_map f.base S.presheaf g]
  exact (CommRingCat.comp_apply _ _ _).symm

/-- Each pulled-back function is in the image of the structural morphism. -/
lemma exists_inverseImageStructurePresheafHom_app_eq_app (V : S.Opens) (a : Γ(S, V)) :
    ∃ x, f.inverseImageStructurePresheafHom.app (op (f ⁻¹ᵁ V)) x = f.app V a := by
  rw [app_eq_appLE, appLE_eq_inverseImageStructurePresheafHom_app, ← Category.assoc]
  exact ⟨_, (CommRingCat.comp_apply _ _ _).symm⟩

variable {f} in
/-- Relative derivations vanish on functions pulled back from the base. -/
@[simp↓]
lemma _root_.PresheafOfModulesOfCommRing.Derivation'.d_hom_app
    {M : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (D : M.Derivation' f.inverseImageStructurePresheafHom) (V : S.Opens) (a : Γ(S, V)) :
    D.d (X := op (f ⁻¹ᵁ V)) (f.app V a) = 0 := by
  obtain ⟨x, hx⟩ := f.exists_inverseImageStructurePresheafHom_app_eq_app V a
  rw [← hx]
  exact D.d_app x

variable {f} in
/-- Relative derivations also vanish on restrictions of functions pulled back from the base. -/
@[simp↓]
lemma _root_.PresheafOfModulesOfCommRing.Derivation'.d_hom_appLE
    {M : PresheafOfModulesOfCommRing.{u} X.presheaf}
    (D : M.Derivation' f.inverseImageStructurePresheafHom) (V : S.Opens) (W : X.Opens)
    (e : W ≤ f ⁻¹ᵁ V) (a : Γ(S, V)) : D.d (f.appLE V W e a) = 0 := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, D.d_map, D.d_hom_app]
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
    obtain ⟨V, e, a, hx⟩ := f.exists_inverseImageStructurePresheafHom_app_eq_appLE W.unop x
    -- Unfold the identity functor in the vanishing condition to use the section representative.
    change d (f.inverseImageStructurePresheafHom.app (op W.unop) x) = 0
    rw [hx]
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, d_map, d_app]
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
  left_inv d := by
    ext U a
    exact f.derivationMk_d d.d d.d_mul d.d_map (fun V r ↦ d.d_hom_app V r) a
  right_inv d := by
    ext U a
    exact f.derivationMk_d d.d d.d_mul d.d_map (fun _ r ↦ d.d_app r) a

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
  exact f.derivationMk_d D.d D.d_mul D.d_map (fun _ r ↦ D.d_app r) a

/-- The inverse of the universal equivalence sends the universal differential of a local
function to its derivative. -/
@[simp↓]
lemma relativeDifferentialsHomEquiv_symm_app_d {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val f.inverseImageStructurePresheafHom)
    {U : X.Opensᵒᵖ} (x : X.presheaf.obj U) :
    ((f.relativeDifferentialsHomEquiv M).symm D).val.app U
      (f.universalDerivation.d x) = D.d x :=
  X.relativeDifferentialsOfPresheafHomEquiv_symm_app_d _ D x

section IsoOfDerivation

variable {S₁ S₂ : Scheme.{u}} (f₁ : X ⟶ S₁) (f₂ : X ⟶ S₂)

variable {M : X.Modules}
  (D : Derivation' (R := X.presheaf) M.val f₂.inverseImageStructurePresheafHom)
  (h : ∀ (V : S₁.Opens) (a : Γ(S₁, V)), D.d (X := op (f₁ ⁻¹ᵁ V)) (f₁.app V a) = 0)

/-- A derivation over `S₂` vanishing on functions from `S₁` induces a map from `Ω_{X/S₁}`. -/
def relativeDifferentialsMapOfDerivation : f₁.relativeDifferentials ⟶ M :=
  (f₁.relativeDifferentialsHomEquiv M).symm (f₁.derivationMk D.d D.d_mul D.d_map h)

/-- The induced morphism evaluates on a differential by applying the given derivation. -/
@[simp↓]
lemma relativeDifferentialsMapOfDerivation_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsMapOfDerivation f₁ f₂ D h).val.app U (f₁.universalDerivation.d a) =
      D.d a := by
  unfold relativeDifferentialsMapOfDerivation
  exact (f₁.relativeDifferentialsHomEquiv_symm_app_d _ a).trans
    (f₁.derivationMk_d D.d D.d_mul D.d_map h a)

variable (h₁ : ∀ (M : X.Modules) (D : Derivation' (R := X.presheaf) M.val
        f₁.inverseImageStructurePresheafHom) (V : S₂.Opens)
      (a : Γ(S₂, V)), D.d (X := op (f₂ ⁻¹ᵁ V)) (f₂.app V a) = 0)
    (h₂ : ∀ (M : X.Modules) (D : Derivation' (R := X.presheaf) M.val
        f₂.inverseImageStructurePresheafHom) (V : S₁.Opens)
      (a : Γ(S₁, V)), D.d (X := op (f₁ ⁻¹ᵁ V)) (f₁.app V a) = 0)

/-- Two morphisms from the same source whose relative derivations satisfy the same vanishing
conditions have canonically isomorphic differential sheaves. -/
def relativeDifferentialsIsoOfDerivation : f₁.relativeDifferentials ≅ f₂.relativeDifferentials :=
  Scheme.Modules.Hom.isoOfPreservesDifferentials
    (f := relativeDifferentialsMapOfDerivation f₁ f₂ f₂.universalDerivation
      (h₂ _ f₂.universalDerivation))
    (g := relativeDifferentialsMapOfDerivation f₂ f₁ f₁.universalDerivation
      (h₁ _ f₁.universalDerivation))
    f₁.relativeDifferentials_hom_ext f₂.relativeDifferentials_hom_ext
    (fun _ a ↦ relativeDifferentialsMapOfDerivation_app_d f₁ f₂ f₂.universalDerivation _ a)
    (fun _ a ↦ relativeDifferentialsMapOfDerivation_app_d f₂ f₁ f₁.universalDerivation _ a)

/-- The comparison sends the differential of a section to the corresponding differential. -/
@[simp↓]
lemma relativeDifferentialsIsoOfDerivation_hom_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsIsoOfDerivation f₁ f₂ h₁ h₂).hom.val.app U
      (f₁.universalDerivation.d a) = f₂.universalDerivation.d a := by
  unfold relativeDifferentialsIsoOfDerivation
  exact Scheme.Modules.Hom.isoOfPreservesDifferentials_hom_app_d
    f₁.relativeDifferentials_hom_ext f₂.relativeDifferentials_hom_ext _ _ a

/-- The inverse comparison sends each differential back to the original differential. -/
@[simp↓]
lemma relativeDifferentialsIsoOfDerivation_inv_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (relativeDifferentialsIsoOfDerivation f₁ f₂ h₁ h₂).inv.val.app U
      (f₂.universalDerivation.d a) = f₁.universalDerivation.d a := by
  unfold relativeDifferentialsIsoOfDerivation
  exact Scheme.Modules.Hom.isoOfPreservesDifferentials_inv_app_d
    f₁.relativeDifferentials_hom_ext f₂.relativeDifferentials_hom_ext _ _ a

end IsoOfDerivation

section Pushforward

variable {U : Scheme.{u}} (j : U ⟶ X)

/-- A relative derivation on the source induces a derivation on the target of the morphism `j`
into the pushforward module. -/
def relativePushforwardDerivation {M : U.Modules}
    (D : Derivation' (R := U.presheaf) M.val (j ≫ f).inverseImageStructurePresheafHom) :
    Derivation' (R := X.presheaf) ((Modules.pushforward j).obj M).val
      f.inverseImageStructurePresheafHom :=
  j.pushforwardDerivationOfPresheaf f.inverseImageStructurePresheafHom D fun W a ↦ by
    obtain ⟨V, e, b, h⟩ := f.exists_inverseImageStructurePresheafHom_app_eq_appLE W.unop a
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

end Pushforward

/-- The relative differentials of an open immersion vanish. -/
theorem isZero_relativeDifferentials_of_isOpenImmersion [IsOpenImmersion f] :
    IsZero f.relativeDifferentials := by
  apply f.isZero_relativeDifferentials_of_surjective
  intro W x
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (f.appIso W.unop).hom).2 x
  rw [f.appIso_hom', f.appLE_eq_inverseImageStructurePresheafHom_app,
    CommRingCat.comp_apply, CommRingCat.comp_apply] at ha
  exact ⟨_, ha⟩

section Comp

variable {V : Scheme.{u}} (g : X ⟶ V) (i : V ⟶ S)

/-- A derivation over `V` kills the sections pulled back along a composite `X ⟶ V ⟶ S`. -/
private lemma d_comp_app_eq_zero {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val g.inverseImageStructurePresheafHom)
    (W : S.Opens) (a : Γ(S, W)) : D.d (X := op ((g ≫ i) ⁻¹ᵁ W)) ((g ≫ i).app W a) = 0 := by
  have he : (g ≫ i).app W a = g.app (i ⁻¹ᵁ W) (i.app W a) := by
    rw [Scheme.Hom.comp_app]
    exact CommRingCat.comp_apply (i.app W) (g.app (i ⁻¹ᵁ W)) a
  exact (congrArg D.d he).trans (D.d_hom_app (i ⁻¹ᵁ W) (i.app W a))

/-- The canonical map `Ω_{X/S} ⟶ Ω_{X/V}` for a composite `X ⟶ V ⟶ S`, sending `da` to `da`. -/
def relativeDifferentialsCompHom : (g ≫ i).relativeDifferentials ⟶ g.relativeDifferentials :=
  relativeDifferentialsMapOfDerivation _ _ g.universalDerivation
    (d_comp_app_eq_zero g i g.universalDerivation)

/-- The map `Ω_{X/S} ⟶ Ω_{X/V}` sends the differential of a local function to its differential. -/
@[simp↓]
lemma relativeDifferentialsCompHom_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (g.relativeDifferentialsCompHom i).val.app U ((g ≫ i).universalDerivation.d a) =
      g.universalDerivation.d a := by
  unfold relativeDifferentialsCompHom
  exact relativeDifferentialsMapOfDerivation_app_d _ _ g.universalDerivation _ a

variable (hi : IsZero i.relativeDifferentials)

/-- A derivation over the composite kills pullbacks of sections from the intermediate scheme
when the latter has vanishing relative differentials over the base. -/
private lemma d_app_eq_zero_of_isZero_relativeDifferentials (hi : IsZero i.relativeDifferentials)
    {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val (g ≫ i).inverseImageStructurePresheafHom)
    (W : V.Opens) (b : Γ(V, W)) : D.d (g.app W b) = 0 := by
  let E := i.relativePushforwardDerivation g D
  have hE : (i.relativeDifferentialsHomEquiv _).symm E = 0 := hi.eq_of_src _ _
  have h := i.relativeDifferentialsHomEquiv_symm_app_d E b
  rw [hE] at h
  refine (i.relativePushforwardDerivation_d g D W b).symm.trans (h.symm.trans ?_)
  refine (Scheme.Modules.Hom.app_apply
    (0 : i.relativeDifferentials ⟶ (Scheme.Modules.pushforward g).obj M) W
    (i.universalDerivation.d b)).symm.trans ?_
  simp only [Scheme.Modules.Hom.zero_app]
  exact AddCommGrpCat.zero_apply _ _ _

/-- Factoring through a base with vanishing relative differentials does not change relative
differentials. -/
def relativeDifferentialsCompIso : (g ≫ i).relativeDifferentials ≅ g.relativeDifferentials :=
  relativeDifferentialsIsoOfDerivation _ _
    (fun _ D W b ↦ d_app_eq_zero_of_isZero_relativeDifferentials g i hi D W b)
    (fun _ D W a ↦ d_comp_app_eq_zero g i D W a)

/-- The comparison of a composite with a base whose differentials vanish preserves local
differentials. -/
@[simp↓]
lemma relativeDifferentialsCompIso_hom_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (g.relativeDifferentialsCompIso i hi).hom.val.app U ((g ≫ i).universalDerivation.d a) =
      g.universalDerivation.d a := by
  unfold relativeDifferentialsCompIso
  exact relativeDifferentialsIsoOfDerivation_hom_app_d _ _ _ _ a

/-- The inverse comparison preserves local differentials. -/
@[simp↓]
lemma relativeDifferentialsCompIso_inv_app_d {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (g.relativeDifferentialsCompIso i hi).inv.val.app U (g.universalDerivation.d a) =
      (g ≫ i).universalDerivation.d a := by
  unfold relativeDifferentialsCompIso
  exact relativeDifferentialsIsoOfDerivation_inv_app_d _ _ _ _ a

end Comp

section Restrict

variable {U : Scheme.{u}} (j : U ⟶ X)

variable [IsOpenImmersion j]

/-- A relative derivation restricts to an open subscheme by identifying functions there with
functions on its image. -/
def relativeRestrictDerivation {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val f.inverseImageStructurePresheafHom) :
    Derivation' (R := U.presheaf) (M.restrict j).val (j ≫ f).inverseImageStructurePresheafHom :=
  (j ≫ f).derivationMk
    (fun {W} ↦ (D.d (X := op (j ''ᵁ W.unop))).comp (j.appIso W.unop).inv.hom.toAddMonoidHom)
    (fun {W} a b ↦ by
      let k := (j.appIso W.unop).inv.hom
      -- On the image open, the restricted scalar action is via the inverse section map.
      change D.d (k (a * b)) = k a • D.d (k b) + k b • D.d (k a)
      rw [map_mul, D.d_mul])
    (fun {W₁ W₂} i x ↦ by
      -- Restriction on modules is precomposition with the image functor on opens.
      change D.d ((j.appIso W₂.unop).inv (U.presheaf.map i x)) =
        M.val.map (j.opensFunctor.op.map i) (D.d ((j.appIso W₁.unop).inv x))
      rw [← ConcreteCategory.comp_apply, appIso_inv_naturality, ConcreteCategory.comp_apply]
      exact D.d_map _ _)
    (fun V a ↦ by
      have he : (j ≫ f).app V a = j.app (f ⁻¹ᵁ V) (f.app V a) := by
        rw [Scheme.Hom.comp_app]
        exact CommRingCat.comp_apply (f.app V) (j.app (f ⁻¹ᵁ V)) a
      have hd : D.d ((j.appIso (j ⁻¹ᵁ (f ⁻¹ᵁ V))).inv
          (j.app (f ⁻¹ᵁ V) (f.app V a))) = 0 := by
        rw [← ConcreteCategory.comp_apply (j.app _), app_appIso_inv]
        exact D.d_hom_appLE V _ _ a
      exact (congrArg (fun x ↦ D.d ((j.appIso (j ⁻¹ᵁ (f ⁻¹ᵁ V))).inv x)) he).trans hd)

/-- The restricted derivation differentiates the corresponding function on the image open. -/
@[simp]
lemma relativeRestrictDerivation_d {M : X.Modules}
    (D : Derivation' (R := X.presheaf) M.val f.inverseImageStructurePresheafHom)
    (W : U.Opens) (t : Γ(U, W)) :
    (f.relativeRestrictDerivation j D).d t = D.d ((j.appIso W).inv t) := by
  unfold relativeRestrictDerivation
  generalize_proofs hmul hmap happ
  exact (j ≫ f).derivationMk_d _ hmul hmap happ t

private def restrictionHom : f.relativeDifferentials.restrict j ⟶
    (j ≫ f).relativeDifferentials :=
  ((Modules.restrictAdjunction j).homEquiv _ _).symm
    ((f.relativeDifferentialsHomEquiv _).symm
      (f.relativePushforwardDerivation j (j ≫ f).universalDerivation))

private def restrictionInv : (j ≫ f).relativeDifferentials ⟶
    f.relativeDifferentials.restrict j :=
  ((j ≫ f).relativeDifferentialsHomEquiv _).symm
    (f.relativeRestrictDerivation j f.universalDerivation)

private lemma restrictionInv_app_d {W : U.Opensᵒᵖ} (t : U.presheaf.obj W) :
    (f.restrictionInv j).val.app W ((j ≫ f).universalDerivation.d t) =
      f.universalDerivation.d ((j.appIso W.unop).inv t) :=
  (relativeDifferentialsHomEquiv_symm_app_d _ _ _).trans
    (f.relativeRestrictDerivation_d j _ W.unop t)

private lemma restrictionHom_app_d (W : U.Opens) (s : Γ(X, j ''ᵁ W)) :
    (f.restrictionHom j).val.app (op W) (f.universalDerivation.d s) =
      (j ≫ f).relativeDifferentials.val.map (eqToHom (j.preimage_image_eq W).symm).op
        ((j ≫ f).universalDerivation.d (j.app (j ''ᵁ W) s)) := by
  refine (Modules.Hom.app_apply (f.restrictionHom j) W _).symm.trans ?_
  rw [restrictionHom, Adjunction.homEquiv_counit,
    Modules.Hom.comp_app, Modules.restrictAdjunction_counit_app_app]
  -- The counit law leaves a composite of section maps. `Hom.app_apply` matches a single
  -- applied module morphism, so use the definition of its sectionwise composite here.
  change (j ≫ f).relativeDifferentials.val.map (eqToHom (j.preimage_image_eq W).symm).op
    (((f.relativeDifferentialsHomEquiv _).symm
      (f.relativePushforwardDerivation j (j ≫ f).universalDerivation)).app (j ''ᵁ W)
        (f.universalDerivation.d s)) = _
  exact congrArg _ ((f.relativeDifferentialsHomEquiv_symm_app_d _ _).trans
    (f.relativePushforwardDerivation_d j _ _ _))

private lemma restrictionInv_comp_restrictionHom :
    f.restrictionInv j ≫ f.restrictionHom j = 𝟙 _ := by
  apply (j ≫ f).relativeDifferentials_hom_ext
  intro W t
  rw [Scheme.Modules.Hom.comp_val_app_apply _ _ W.unop,
    Scheme.Modules.Hom.id_val_app_apply W.unop]
  refine (congrArg (fun m ↦ (f.restrictionHom j).val.app W m)
    (f.restrictionInv_app_d j t)).trans ?_
  refine (f.restrictionHom_app_d j W.unop _).trans ?_
  refine ((j ≫ f).universalDerivation.d_map
    (eqToHom (j.preimage_image_eq W.unop).symm).op
    (j.app (j ''ᵁ W.unop) ((j.appIso W.unop).inv t))).symm.trans ?_
  have h := ConcreteCategory.congr_hom (j.appIso_inv_app_presheafMap W.unop) t
  simp only [CommRingCat.comp_apply, CommRingCat.id_apply] at h
  exact congrArg _ h

private lemma restrictionHom_comp_restrictionInv :
    f.restrictionHom j ≫ f.restrictionInv j = 𝟙 _ := by
  apply ((Modules.restrictAdjunction j).homEquiv _ _).injective
  apply f.relativeDifferentials_hom_ext
  rw [Adjunction.homEquiv_naturality_right, restrictionHom,
    Equiv.apply_symm_apply, Adjunction.homEquiv_id]
  intro W s
  -- A typed `Hom.app` view is needed: rewriting backwards under `.val.app` cannot infer
  -- the module homomorphism from the unfolded presheaf map at default transparency.
  change ((_ ≫ (Modules.pushforward j).map (f.restrictionInv j)) :
    f.relativeDifferentials ⟶ (Modules.pushforward j).obj (f.relativeDifferentials.restrict j)).app
      W.unop (f.universalDerivation.d s) =
    ((Modules.restrictAdjunction j).unit.app f.relativeDifferentials).app W.unop
      (f.universalDerivation.d s)
  rw [Modules.Hom.comp_app, Modules.pushforward_map_app, Modules.restrictAdjunction_unit_app_app]
  -- The unit law gives a restriction map on the image open, while `Hom.app_apply` only
  -- rewrites a module morphism. Unfold the section maps together to identify their domains.
  change (f.restrictionInv j).val.app (op (j ⁻¹ᵁ W.unop))
    (((f.relativeDifferentialsHomEquiv _).symm
      (f.relativePushforwardDerivation j (j ≫ f).universalDerivation)).val.app W
        (f.universalDerivation.d s)) =
    f.relativeDifferentials.val.map (homOfLE (j.image_preimage_le W.unop)).op
      (f.universalDerivation.d s)
  refine (congrArg _ ((f.relativeDifferentialsHomEquiv_symm_app_d _ _).trans
    (f.relativePushforwardDerivation_d j _ W.unop s))).trans ?_
  refine (f.restrictionInv_app_d j _).trans ?_
  have h := ConcreteCategory.congr_hom (j.app_appIso_inv W.unop) s
  rw [CommRingCat.comp_apply] at h
  refine (congrArg _ h).trans ?_
  exact f.universalDerivation.d_map _ _

/-- Relative differentials commute with restriction to an open subscheme of the source. -/
def relativeDifferentialsRestrictIso :
    f.relativeDifferentials.restrict j ≅ (j ≫ f).relativeDifferentials where
  hom := f.restrictionHom j
  inv := f.restrictionInv j
  hom_inv_id := f.restrictionHom_comp_restrictionInv j
  inv_hom_id := f.restrictionInv_comp_restrictionHom j

/-- The source restriction comparison sends the differential of a function on the image
open to the differential of its pullback. -/
@[simp↓]
lemma relativeDifferentialsRestrictIso_hom_app_d (W : U.Opens) (s : Γ(X, j ''ᵁ W)) :
    (f.relativeDifferentialsRestrictIso j).hom.val.app (op W)
      (f.universalDerivation.d s) =
        (j ≫ f).universalDerivation.d ((j.appIso W).hom s) := by
  unfold relativeDifferentialsRestrictIso
  refine (f.restrictionHom_app_d j W s).trans ?_
  rw [← (j ≫ f).universalDerivation.d_map, appIso_hom]
  exact congrArg _ (CommRingCat.comp_apply (j.app _) (U.presheaf.map _) s).symm

/-- The inverse source restriction comparison differentiates the corresponding function
on the image open. -/
@[simp↓]
lemma relativeDifferentialsRestrictIso_inv_app_d (W : U.Opens) (t : Γ(U, W)) :
    (f.relativeDifferentialsRestrictIso j).inv.val.app (op W)
      ((j ≫ f).universalDerivation.d t) =
        f.universalDerivation.d ((j.appIso W).inv t) := by
  unfold relativeDifferentialsRestrictIso
  exact f.restrictionInv_app_d j t

end Restrict

end

end AlgebraicGeometry.Scheme.Hom
