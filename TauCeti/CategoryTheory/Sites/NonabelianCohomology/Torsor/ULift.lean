/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.SheafIso
public import TauCeti.CategoryTheory.Sites.ULift
import TauCeti.CategoryTheory.Sites.CofinalSmallCovers

/-!
# Universe lifting of torsors

Lifting the universe of a sheaf of groups does not change its torsor classes. A torsor under the
lifted group can be shrunk objectwise because its sections are either empty or in bijection with
the sections of the group. So the lift of torsors is an equivalence of categories
`CategoryTheory.Sheaf.Torsor.uliftFunctor`. It commutes with the restriction of torsors along a
continuous and cocontinuous functor (`CategoryTheory.Sheaf.Torsor.uliftRestrictIso`).
-/

public noncomputable section

universe w' w v₂ v u₂ u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}}

/-- A torsor over the universe lift of its structure group, with lifted sections. -/
def ulift (P : Torsor G) :
    Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) :=
  ofSections P ((sheafCompose J CategoryTheory.uliftFunctor.{w', w}).obj P.sheaf)
    (fun _ ↦ Equiv.ulift) (fun _ ↦ MulEquiv.ulift) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The underlying sheaf of a lifted torsor is obtained by lifting its sections. -/
lemma ulift_sheaf (P : Torsor G) :
    P.ulift.{w'}.sheaf = (sheafCompose J CategoryTheory.uliftFunctor.{w', w}).obj P.sheaf := (rfl)

/-- The sections of a lifted torsor are the universe lifts of the original sections. -/
def uliftSectionsEquiv (P : Torsor G) (U : Cᵒᵖ) :
    ULift.{w'} (P.sheaf.obj.obj U) ≃ P.ulift.{w'}.sheaf.obj.obj U :=
  Equiv.cast (congrArg (fun F : Sheaf J (Type (max w w')) ↦ F.obj.obj U) (ulift_sheaf P)).symm

/-- The identification of lifted sections is the component of the equality of the underlying
sheaf of the lifted torsor with the lifted sheaf. -/
lemma uliftSectionsEquiv_eq_eqToHom_hom_app (P : Torsor G) (U : Cᵒᵖ)
    (p : ULift.{w'} (P.sheaf.obj.obj U)) :
    P.uliftSectionsEquiv U p = (eqToHom (ulift_sheaf P).symm).hom.app U p :=
  (rfl)

/-- Restriction of lifted sections is the lift of restriction of the original sections. -/
@[simp]
lemma ulift_map_uliftSectionsEquiv (P : Torsor G) {U V : Cᵒᵖ} (f : U ⟶ V)
    (p : P.sheaf.obj.obj U) :
    P.ulift.{w'}.sheaf.obj.map f (P.uliftSectionsEquiv U (ULift.up p)) =
      P.uliftSectionsEquiv V (ULift.up (P.sheaf.obj.map f p)) := (rfl)

/-- A lifted group element acts by lifting its action on the original section. -/
@[simp]
lemma ulift_smul (P : Torsor G) {U : Cᵒᵖ}
    (g : ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G).obj.obj U)
    (p : P.sheaf.obj.obj U) :
    let a : G.obj.obj U := g.down
    @HSMul.hSMul (no_index (((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G).obj.obj U))
      (no_index (P.ulift.{w'}.sheaf.obj.obj U)) (no_index (P.ulift.{w'}.sheaf.obj.obj U))
      (no_index (inferInstanceAs (HSMul _ _ _))) g (P.uliftSectionsEquiv.{w'} U (ULift.up p)) =
      P.uliftSectionsEquiv.{w'} U (ULift.up (a • p)) := (rfl)

/-- Morphisms of torsors lift by applying `ULift` to the map of sections. -/
def uliftMap {P Q : Torsor G} (f : P ⟶ Q) : P.ulift.{w'} ⟶ Q.ulift.{w'} where
  hom := (sheafCompose J CategoryTheory.uliftFunctor.{w', w}).map f.hom
  map_smul U g p := ULift.ext (f.map_smul U g.down p.down)

/-- The underlying map of a lifted torsor morphism is the lift of the underlying sheaf map. -/
lemma uliftMap_hom {P Q : Torsor G} (f : P ⟶ Q) :
    (uliftMap.{w'} f).hom = eqToHom (ulift_sheaf P) ≫
      (sheafCompose J CategoryTheory.uliftFunctor.{w', w}).map f.hom ≫
      eqToHom (ulift_sheaf Q).symm := by
  exact (conj_eqToHom_iff_heq _ _ (ulift_sheaf P) (ulift_sheaf Q)).2 HEq.rfl

/-- The lifted morphism on sections is the lift of the original morphism on sections. -/
@[simp]
lemma uliftMap_hom_app_uliftSectionsEquiv {P Q : Torsor G} (f : P ⟶ Q) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) :
    (uliftMap.{w'} f).hom.hom.app U (P.uliftSectionsEquiv U (ULift.up p)) =
      Q.uliftSectionsEquiv U (ULift.up (f.hom.hom.app U p)) := (rfl)

/-- Lifting preserves the identity morphism of a torsor. -/
@[simp]
lemma uliftMap_id (P : Torsor G) : uliftMap.{w'} (𝟙 P) = 𝟙 P.ulift.{w'} :=
  hom_ext (by simp [uliftMap_hom])

/-- Lifting commutes with composition of torsor morphisms. -/
@[simp]
lemma uliftMap_comp {P Q R : Torsor G} (f : P ⟶ Q) (g : Q ⟶ R) :
    uliftMap.{w'} (f ≫ g) = uliftMap.{w'} f ≫ uliftMap.{w'} g :=
  hom_ext (by simp [uliftMap_hom])

private theorem small_sections
    (P : Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)) (U : Cᵒᵖ) :
    Small.{w} (P.sheaf.obj.obj U) := by
  classical
  cases isEmpty_or_nonempty (P.sheaf.obj.obj U) with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨p⟩ := h
    have : Small.{w} (ULift.{w'} (G.obj.obj U)) := inferInstance
    let : MulAction (ULift.{w'} (G.obj.obj U)) (P.sheaf.obj.obj U) := P.mulAction U
    let : MulAction.IsPretransitive (ULift.{w'} (G.obj.obj U)) (P.sheaf.obj.obj U) :=
      P.isPretransitive U
    exact small_of_surjective (MulAction.surjective_smul (ULift.{w'} (G.obj.obj U)) p)

private def sectionsEquiv {P : Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)}
    {F : Sheaf J (Type w)}
    (e : (sheafCompose J CategoryTheory.uliftFunctor.{w', w}).obj F ≅ P.sheaf) (U : Cᵒᵖ) :
    F.obj.obj U ≃ P.sheaf.obj.obj U :=
  Equiv.ulift.symm.trans (((sheafToPresheaf J _).mapIso e).app U).toEquiv

private lemma sectionsEquiv_naturality
    {P : Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)} {F : Sheaf J (Type w)}
    (e : (sheafCompose J CategoryTheory.uliftFunctor.{w', w}).obj F ≅ P.sheaf)
    {U V : Cᵒᵖ} (f : U ⟶ V) (p : F.obj.obj U) :
    sectionsEquiv e V (F.obj.map f p) = P.sheaf.obj.map f (sectionsEquiv e U p) :=
  e.hom.hom.naturality_apply f (ULift.up p : ULift.{w'} (F.obj.obj U))

/-- Every torsor over the lifted group comes by lifting a torsor over the original group. -/
theorem exists_iso_ulift
    (P : Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)) :
    ∃ Q : Torsor G, Nonempty (Q.ulift.{w'} ≅ P) := by
  obtain ⟨F, ⟨e⟩⟩ :=
    (Sheaf.essImage_sheafCompose_uliftFunctor_iff.{w, w'} P.sheaf).2 (P.small_sections)
  let k (U : Cᵒᵖ) :
      G.obj.obj U ≃* ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G).obj.obj U :=
    MulEquiv.ulift.symm
  let Q : Torsor G := ofSections P F (sectionsEquiv e) k (sectionsEquiv_naturality e)
    (fun _ _ ↦ rfl)
  refine ⟨Q, ⟨isoMk e fun U g p ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := (Q.uliftSectionsEquiv U).surjective p
  rw [ulift_smul]
  -- The lifted sections are identified with those of `F` by a reflexive cast.
  exact (congrArg (sectionsEquiv e U) (ofSections_smul P F (sectionsEquiv e) k _ _ U g.down
    p.down)).trans ((sectionsEquiv e U).apply_symm_apply _)

private def uliftPreimageIso {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'}) :
    P.sheaf ≅ Q.sheaf :=
  (fullyFaithfulSheafCompose J (fullyFaithfulULiftFunctor.{w', w})).preimageIso
    ((toSheaf _).mapIso e)

private lemma uliftPreimageIso_hom_app {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'})
    (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) :
    e.hom.hom.hom.app U (P.uliftSectionsEquiv U (ULift.up p)) =
      Q.uliftSectionsEquiv U (ULift.up ((uliftPreimageIso e).hom.hom.app U p)) := by
  let F := sheafCompose J CategoryTheory.uliftFunctor.{w', w}
  let hF := fullyFaithfulSheafCompose J (fullyFaithfulULiftFunctor.{w', w})
  let e' : F.obj P.sheaf ≅ F.obj Q.sheaf := (toSheaf _).mapIso e
  -- Inside this module the section equivalences are reflexive casts, and F lifts maps by ULift.
  exact congrArg (fun k : F.obj P.sheaf ⟶ F.obj Q.sheaf ↦ k.hom.app U (ULift.up p))
    (hF.map_preimage e'.hom).symm

/-- An isomorphism between lifted torsors descends to the original torsors. -/
def isoOfUliftIso {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'}) : P ≅ Q := by
  refine isoMk (uliftPreimageIso e) fun U g p ↦ ?_
  let g' : ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G).obj.obj U := ULift.up g
  have he := e.hom.map_smul U g' (P.uliftSectionsEquiv U (ULift.up p))
  rw [ulift_smul, uliftPreimageIso_hom_app, uliftPreimageIso_hom_app, ulift_smul] at he
  exact ULift.up_injective ((Q.uliftSectionsEquiv U).injective he)

/-- The descended isomorphism applies the lifted map and then lowers its output. -/
@[simp]
lemma isoOfUliftIso_hom_app {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'})
    {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) :
    (isoOfUliftIso e).hom.hom.hom.app U p = ((Q.uliftSectionsEquiv.{w'} U).symm
      (e.hom.hom.hom.app U (P.uliftSectionsEquiv.{w'} U (ULift.up p)))).down := by
  unfold isoOfUliftIso
  rw [isoMk_hom_hom, uliftPreimageIso_hom_app, Equiv.symm_apply_apply]

/-- Descending an isomorphism commutes with taking its inverse. -/
lemma isoOfUliftIso_symm {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'}) :
    (isoOfUliftIso e).symm = isoOfUliftIso e.symm :=
  Iso.ext (hom_ext (by
    rw [Iso.symm_hom, isoOfUliftIso, isoMk_inv_hom, isoOfUliftIso, isoMk_hom_hom]
    -- Both maps are the preimage of the lifted inverse under the fully faithful
    -- sheaf lift; preimageIso constructs its inverse by taking that preimage.
    rfl))

/-- The inverse of the descended isomorphism lowers the output of the lifted inverse. -/
@[simp]
lemma isoOfUliftIso_inv_app {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'})
    {U : Cᵒᵖ} (q : Q.sheaf.obj.obj U) :
    (isoOfUliftIso e).inv.hom.hom.app U q = ((P.uliftSectionsEquiv.{w'} U).symm
      (e.inv.hom.hom.app U (Q.uliftSectionsEquiv.{w'} U (ULift.up q)))).down := by
  rw [← Iso.symm_hom (isoOfUliftIso e), isoOfUliftIso_symm, isoOfUliftIso_hom_app, Iso.symm_hom]

/-- Morphisms out of a lifted torsor are determined by their values on the lifts of sections. -/
lemma ulift_hom_ext {P : Torsor G}
    {Q : Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)} {f g : P.ulift.{w'} ⟶ Q}
    (h : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U),
      f.hom.hom.app U (P.uliftSectionsEquiv U (ULift.up p)) =
        g.hom.hom.app U (P.uliftSectionsEquiv U (ULift.up p))) : f = g := by
  ext U x
  obtain ⟨⟨p⟩, rfl⟩ := (P.uliftSectionsEquiv U).surjective x
  exact h U p

/-- Lifting the isomorphism descended from `e` gives back `e`. -/
@[simp]
lemma uliftMap_isoOfUliftIso_hom {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'}) :
    uliftMap.{w'} (isoOfUliftIso e).hom = e.hom :=
  ulift_hom_ext fun U p ↦ by
    rw [uliftMap_hom_app_uliftSectionsEquiv, isoOfUliftIso_hom_app]
    exact (Q.uliftSectionsEquiv U).apply_symm_apply _

/-- Lifting the inverse of the isomorphism descended from `e` gives back the inverse of `e`. -/
@[simp]
lemma uliftMap_isoOfUliftIso_inv {P Q : Torsor G} (e : P.ulift.{w'} ≅ Q.ulift.{w'}) :
    uliftMap.{w'} (isoOfUliftIso e).inv = e.inv := by
  rw [← Iso.symm_hom (isoOfUliftIso e), isoOfUliftIso_symm, uliftMap_isoOfUliftIso_hom,
    Iso.symm_hom]

variable (G) in
/-- The lift of torsors `Torsor.ulift` as a functor from the torsors under `G` to the torsors under
the lift of `G`. It is an equivalence of categories. -/
@[expose, simps]
def uliftFunctor : Torsor G ⥤ Torsor ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) where
  obj P := P.ulift
  map f := uliftMap f

instance : (uliftFunctor.{w'} G).Faithful where
  map_injective {P Q f g} h := by
    have h' : (uliftMap.{w'} f).hom = (uliftMap.{w'} g).hom := congrArg Hom.hom h
    rw [uliftMap_hom, uliftMap_hom, cancel_epi, cancel_mono] at h'
    exact hom_ext ((sheafCompose J CategoryTheory.uliftFunctor.{w', w}).map_injective h')

instance : (uliftFunctor.{w'} G).Full where
  map_surjective {P Q} (f : P.ulift.{w'} ⟶ Q.ulift.{w'}) :=
    have : IsIso f := IsGroupoid.all_isIso f
    ⟨(isoOfUliftIso (asIso f)).hom, uliftMap_isoOfUliftIso_hom _⟩

/-- Every torsor under the lifted group is the lift of a torsor (`exists_iso_ulift`). -/
instance : (uliftFunctor.{w'} G).EssSurj where
  mem_essImage P := P.exists_iso_ulift

instance : (uliftFunctor.{w'} G).IsEquivalence where

section Restrict

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} (u : C ⥤ D)
  [u.IsContinuous J K] [u.IsCocontinuous J K] {H : Sheaf K GrpCat.{w}}

/-- The isomorphism of sheaves underlying `uliftRestrictIso`: both sheaves are the lift of the
restriction of `P.sheaf`, by `ulift_sheaf`. -/
private def uliftRestrictSheafIso (P : Torsor H) :
    (P.restrict J u).ulift.{w'}.sheaf ≅ (P.ulift.{w'}.restrict J u).sheaf :=
  eqToIso (ulift_sheaf (P.restrict J u)) ≪≫
    (u.sheafPushforwardContinuous (Type (max w w')) J K).mapIso (eqToIso (ulift_sheaf P).symm)

private lemma uliftRestrictSheafIso_hom_app (P : Torsor H) (U : Cᵒᵖ)
    (p : (P.restrict J u).sheaf.obj.obj U) :
    (uliftRestrictSheafIso.{w'} u P).hom.hom.app U
      ((P.restrict J u).uliftSectionsEquiv U (ULift.up p)) =
      P.uliftSectionsEquiv (u.op.obj U) (ULift.up p) := by
  rw [uliftSectionsEquiv_eq_eqToHom_hom_app, uliftSectionsEquiv_eq_eqToHom_hom_app]
  -- The first factor of `uliftRestrictSheafIso` cancels the identification on the left.
  have h : eqToHom (ulift_sheaf.{w'} (P.restrict J u)).symm ≫ (uliftRestrictSheafIso u P).hom =
      (u.sheafPushforwardContinuous (Type (max w w')) J K).map (eqToHom (ulift_sheaf P).symm) :=
    (eqToIso (ulift_sheaf.{w'} (P.restrict J u))).inv_hom_id_assoc _
  exact congrArg (fun k ↦ k.hom.app U (ULift.up p)) h

private lemma uliftRestrictSheafIso_smul (P : Torsor H) (U : Cᵒᵖ)
    (g : ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj
      ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj H)).obj.obj U)
    (x : (P.restrict J u).ulift.{w'}.sheaf.obj.obj U) :
    (uliftRestrictSheafIso u P).hom.hom.app U (g • x) =
      HSMul.hSMul (α := ((u.sheafPushforwardContinuous GrpCat.{max w w'} J K).obj
        ((sheafCompose K GrpCat.uliftFunctor.{w', w}).obj H)).obj.obj U)
        g ((uliftRestrictSheafIso u P).hom.hom.app U x) := by
  obtain ⟨⟨p⟩, rfl⟩ := ((P.restrict J u).uliftSectionsEquiv U).surjective x
  rw [uliftRestrictSheafIso_hom_app]
  refine (congrArg ((uliftRestrictSheafIso u P).hom.hom.app U)
    ((P.restrict J u).ulift_smul g p)).trans ?_
  refine (uliftRestrictSheafIso_hom_app u P U _).trans ?_
  exact (P.ulift_smul (U := u.op.obj U) g p).symm

variable (J) in
/-- The lift of the restriction of a torsor along `u` is the restriction of its lift: over `U` both
have as sections the lifts of the sections of the torsor over `u(U)`. The two groups that act, the
lift of the restriction of `H` and the restriction of its lift, are definitionally equal. -/
def uliftRestrictIso (P : Torsor H) :
    (P.restrict J u).ulift.{w'} ≅ P.ulift.{w'}.restrict J u :=
  isoMk (uliftRestrictSheafIso u P) (uliftRestrictSheafIso_smul u P)

-- The lemmas on the values of `uliftRestrictIso` are not `simp` lemmas: `restrict_sheaf` and
-- `Functor.comp_obj` simplify the types in their left-hand sides.
/-- The isomorphism `uliftRestrictIso` sends the lift of a section over `u(U)` to its lift. -/
lemma uliftRestrictIso_hom_hom_app (P : Torsor H) {U : Cᵒᵖ}
    (p : (P.restrict J u).sheaf.obj.obj U) :
    (uliftRestrictIso.{w'} J u P).hom.hom.hom.app U
      ((P.restrict J u).uliftSectionsEquiv U (ULift.up p)) =
      P.uliftSectionsEquiv (u.op.obj U) (ULift.up p) :=
  (congrArg (fun k : (P.restrict J u).ulift.{w'}.sheaf ⟶ (P.ulift.{w'}.restrict J u).sheaf ↦
    k.hom.app U ((P.restrict J u).uliftSectionsEquiv U (ULift.up p)))
      (isoMk_hom_hom (uliftRestrictSheafIso u P) (uliftRestrictSheafIso_smul u P))).trans
        (uliftRestrictSheafIso_hom_app u P U p)

/-- The inverse of `uliftRestrictIso` sends the lift of a section over `u(U)` to its lift. -/
lemma uliftRestrictIso_inv_hom_app (P : Torsor H) {U : Cᵒᵖ}
    (p : (P.restrict J u).sheaf.obj.obj U) :
    (uliftRestrictIso.{w'} J u P).inv.hom.hom.app U
      (P.uliftSectionsEquiv (u.op.obj U) (ULift.up p)) =
      (P.restrict J u).uliftSectionsEquiv U (ULift.up p) :=
  (congrArg ((uliftRestrictIso.{w'} J u P).inv.hom.hom.app U)
    (uliftRestrictIso_hom_hom_app u P p)).symm.trans
      ((uliftRestrictIso.{w'} J u P).torsor_hom_inv_id_apply _)

/-- The isomorphisms `uliftRestrictIso` are natural in the torsor. -/
lemma uliftRestrictIso_hom_naturality {P Q : Torsor H} (f : P ⟶ Q) :
    uliftMap.{w'} (restrictMap J u f) ≫ (uliftRestrictIso J u Q).hom =
      (uliftRestrictIso J u P).hom ≫ restrictMap J u (uliftMap f) :=
  ulift_hom_ext fun U p ↦ by
    refine (congrArg ((uliftRestrictIso J u Q).hom.hom.hom.app U)
      (uliftMap_hom_app_uliftSectionsEquiv (restrictMap J u f) p)).trans ?_
    refine (uliftRestrictIso_hom_hom_app u Q _).trans ?_
    refine Eq.trans ?_ (congrArg ((restrictMap J u (uliftMap f)).hom.hom.app U)
      (uliftRestrictIso_hom_hom_app u P p)).symm
    rw [restrictMap_hom, restrictMap_hom]
    exact (uliftMap_hom_app_uliftSectionsEquiv f p).symm

end Restrict

variable [∀ U, IsMulCommutative (G.obj.obj U)]
  [HasWeakSheafify J (Type (max w w'))] [J.WEqualsLocallyBijective (Type (max w w'))]

/-- Lift an equivariant pairing of torsors to a morphism from the contracted product of the
lifted torsors. Only sheafification in the lifted universe is needed. -/
def mulLiftUlift {P Q R : Torsor G} (pair : P.sheaf ⊗ Q.sheaf ⟶ R.sheaf)
    (hl : ∀ (U : Cᵒᵖ) (a : G.obj.obj U) (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U),
      pair.hom.app U (a • p, q) = a • pair.hom.app U (p, q))
    (hr : ∀ (U : Cᵒᵖ) (a : G.obj.obj U) (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U),
      pair.hom.app U (p, a • q) = a • pair.hom.app U (p, q)) :
    P.ulift.{w'}.mul Q.ulift.{w'} ⟶ R.ulift.{w'} := by
  let liftedPair : P.ulift.{w'}.sheaf ⊗ Q.ulift.{w'}.sheaf ⟶ R.ulift.{w'}.sheaf :=
    ObjectProperty.homMk
      { app U := ↾fun x ↦ ULift.up (pair.hom.app U (x.1.down, x.2.down))
        naturality U V f := by
          ext x
          apply ULift.ext
          exact pair.hom.naturality_apply f
            ((x.1.down, x.2.down) : (P.sheaf ⊗ Q.sheaf).obj.obj U) }
  exact mulLift liftedPair (fun U a p q ↦ ULift.ext (hl U a.down p.down q.down))
    (fun U a p q ↦ ULift.ext (hr U a.down p.down q.down))

/-- Evaluating the lifted pairing on a contracted product representative lifts its value. -/
@[simp]
lemma mulLiftUlift_hom_app_mulMk {P Q R : Torsor G} (pair : P.sheaf ⊗ Q.sheaf ⟶ R.sheaf)
    (hl : ∀ (U : Cᵒᵖ) (a : G.obj.obj U) (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U),
      pair.hom.app U (a • p, q) = a • pair.hom.app U (p, q))
    (hr : ∀ (U : Cᵒᵖ) (a : G.obj.obj U) (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U),
      pair.hom.app U (p, a • q) = a • pair.hom.app U (p, q))
    {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) :
    (mulLiftUlift.{w'} pair hl hr).hom.hom.app U
        (mulMk (P := P.ulift.{w'}) (Q := Q.ulift.{w'})
          (P.uliftSectionsEquiv U (ULift.up p)) (Q.uliftSectionsEquiv U (ULift.up q))) =
      R.uliftSectionsEquiv U (ULift.up (pair.hom.app U (p, q))) := by
  -- The lifted pairing is defined by lowering both inputs and lifting its result.
  unfold mulLiftUlift
  exact mulLift_hom_app_mulMk _ _ _ _ _

variable [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- The product of lifted torsors is the lift of their contracted product. -/
def mulUliftIso (P Q : Torsor G) : P.ulift.{w'}.mul Q.ulift.{w'} ≅ (P.mul Q).ulift.{w'} :=
  asIso (mulLiftUlift (toMul P Q)
    (fun _ a p q ↦ by simpa only [toMul_hom_app_apply] using mulMk_smul_left a p q)
    (fun _ a p q ↦ by simpa only [toMul_hom_app_apply] using mulMk_smul_right a p q))

/-- The contracted product comparison sends the class of lifted sections to the lifted class. -/
@[simp]
lemma mulUliftIso_hom_app_mulMk (P Q : Torsor G) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) :
    (mulUliftIso.{w'} P Q).hom.hom.hom.app U
        (mulMk (P := P.ulift.{w'}) (Q := Q.ulift.{w'})
          (P.uliftSectionsEquiv U (ULift.up p)) (Q.uliftSectionsEquiv U (ULift.up q))) =
      (P.mul Q).uliftSectionsEquiv U (ULift.up (mulMk p q)) := by
  rw [mulUliftIso, asIso_hom, mulLiftUlift_hom_app_mulMk, toMul_hom_app_apply]

/-- The inverse product comparison sends a lifted class to the class of the lifted sections. -/
@[simp]
lemma mulUliftIso_inv_app_mulMk (P Q : Torsor G) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) :
    (mulUliftIso.{w'} P Q).inv.hom.hom.app U
        ((P.mul Q).uliftSectionsEquiv U (ULift.up (mulMk p q))) =
      mulMk (P := P.ulift.{w'}) (Q := Q.ulift.{w'})
        (P.uliftSectionsEquiv U (ULift.up p)) (Q.uliftSectionsEquiv U (ULift.up q)) := by
  let e := mulUliftIso.{w'} P Q
  let inv := ConcreteCategory.hom (e.inv.hom.hom.app U)
  exact (congrArg inv (mulUliftIso_hom_app_mulMk.{w'} P Q p q)).symm.trans
    (e.torsor_hom_inv_id_apply
      (mulMk (P := P.ulift.{w'}) (Q := Q.ulift.{w'})
        (P.uliftSectionsEquiv U (ULift.up p)) (Q.uliftSectionsEquiv U (ULift.up q))))

end CategoryTheory.Sheaf.Torsor

namespace CategoryTheory.Sheaf.NonabelianH1

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}

private def uliftClass : NonabelianH1 G →
    NonabelianH1 ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) :=
  NonabelianH1.lift (fun P : Torsor G ↦ mk P.ulift.{w'})
    (fun _ _ f ↦ mk_eq_mk_of_hom (Torsor.uliftMap f))

private lemma uliftClass_injective : Function.Injective (uliftClass.{w'} (G := G)) := by
  intro x y
  obtain ⟨P, rfl⟩ := mk_surjective x
  obtain ⟨Q, rfl⟩ := mk_surjective y
  intro h
  simp only [uliftClass, lift_mk] at h
  obtain ⟨e⟩ := mk_eq_mk_iff.mp h
  exact mk_eq_mk_iff.mpr ⟨Torsor.isoOfUliftIso e⟩

private lemma uliftClass_surjective : Function.Surjective (uliftClass.{w'} (G := G)) := by
  intro y
  obtain ⟨P, rfl⟩ := mk_surjective y
  obtain ⟨Q, ⟨e⟩⟩ := P.exists_iso_ulift
  exact ⟨mk Q, by simpa only [uliftClass, lift_mk] using mk_eq_mk_iff.mpr ⟨e⟩⟩

/-- Lifting the universe of the coefficients induces a bijection on torsor classes. -/
def uliftEquiv : NonabelianH1 G ≃
    NonabelianH1 ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) :=
  Equiv.ofBijective uliftClass ⟨uliftClass_injective, uliftClass_surjective⟩

@[simp]
lemma uliftEquiv_mk (P : Torsor G) : uliftEquiv.{w'} (mk P) = mk P.ulift.{w'} :=
  lift_mk _ _ _

/-- The inverse lift equivalence recovers the class of the original torsor. -/
@[simp]
lemma uliftEquiv_symm_mk (P : Torsor G) : uliftEquiv.{w'}.symm (mk P.ulift.{w'}) = mk P :=
  (Equiv.symm_apply_eq _).2 (uliftEquiv_mk P).symm

/-- The class of the trivial torsor maps to the class of the trivial torsor. -/
@[simp]
lemma uliftEquiv_one : uliftEquiv.{w'} (1 : NonabelianH1 G) = 1 := by
  rw [one_def, uliftEquiv_mk, mk_eq_one_iff]
  refine ⟨fun U ↦ (Torsor.trivial G).uliftSectionsEquiv U (ULift.up (1 : G.obj.obj U)), ?_⟩
  intro U V f
  exact (Torsor.ulift_map_uliftSectionsEquiv (Torsor.trivial G) f (1 : G.obj.obj U)).trans
    (congrArg (fun a : G.obj.obj V ↦ (Torsor.trivial G).uliftSectionsEquiv V (ULift.up a))
      ((G.obj.map f).hom.map_one))

/-- The inverse lift equivalence also preserves the class of the trivial torsor. -/
@[simp]
lemma uliftEquiv_symm_one : (uliftEquiv.{w'} (G := G)).symm 1 = 1 :=
  (Equiv.symm_apply_eq _).2 uliftEquiv_one.symm

variable [∀ U, IsMulCommutative (G.obj.obj U)]
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify J (Type (max w w'))] [J.WEqualsLocallyBijective (Type (max w w'))]

/-- The universe lift respects the contracted product on torsor classes. -/
def uliftMulEquiv : NonabelianH1 G ≃*
    NonabelianH1 ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G) :=
  MulEquiv.mk' uliftEquiv fun x y ↦ by
    obtain ⟨P, rfl⟩ := mk_surjective x
    obtain ⟨Q, rfl⟩ := mk_surjective y
    simpa only [mk_mul_mk, uliftEquiv_mk] using
      (mk_eq_mk_of_hom (Torsor.mulUliftIso.{w'} P Q).hom).symm

/-- The multiplicative comparison is the pointed comparison on torsor classes. -/
@[simp]
lemma uliftMulEquiv_apply (x : NonabelianH1 G) : uliftMulEquiv.{w'} x = uliftEquiv.{w'} x := (rfl)

/-- The inverse multiplicative comparison is the inverse pointed comparison. -/
@[simp]
lemma uliftMulEquiv_symm_apply
    (y : NonabelianH1 ((sheafCompose J GrpCat.uliftFunctor.{w', w}).obj G)) :
    uliftMulEquiv.{w'}.symm y = uliftEquiv.{w'}.symm y := (rfl)

end CategoryTheory.Sheaf.NonabelianH1
