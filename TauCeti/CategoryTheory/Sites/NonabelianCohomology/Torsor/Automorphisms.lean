/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.Limits
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# Translations of a torsor and automorphisms of an abelian torsor

For a torsor `P` under a sheaf of groups `G`, a compatible global section of `G` acts on the
underlying sheaf of `P` by an automorphism (`Torsor.sheafTranslationIso`), which need not be
equivariant.

For a torsor under a sheaf of commutative groups, positive translation identifies the
compatible global sections of the group sheaf with the automorphism group of the torsor.
No global section of the torsor or terminal object of the site is needed: the displacement
of an equivariant automorphism is invariant under translation, and descends by the sheaf axiom.

This is the translation description used in Milne, *Étale Cohomology*, IV §2.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} (P : Torsor G)

/-- Translation by a compatible global section, as an endomorphism of the underlying sheaf. It is
equivariant if `G` is commutative, see `translationHom`. -/
def sheafTranslationHom (s : (G.obj ⋙ forget GrpCat).sections) : P.sheaf ⟶ P.sheaf :=
  ObjectProperty.homMk
    { app U := ↾fun p ↦ GrpCat.sectionsπMonoidHom G.obj U s • p
      naturality U V f := by
        ext p
        exact ((P.map_smul f (GrpCat.sectionsπMonoidHom G.obj U s) p).trans
          (congrArg (fun g : G.obj.obj V ↦ g • P.sheaf.obj.map f p) (s.property f))).symm }

@[simp]
lemma sheafTranslationHom_hom_app (s : (G.obj ⋙ forget GrpCat).sections) (U : Cᵒᵖ)
    (p : P.sheaf.obj.obj U) :
    (P.sheafTranslationHom s).hom.app U p = GrpCat.sectionsπMonoidHom G.obj U s • p := (rfl)

/-- Translation of the underlying sheaf by the unit section is the identity. -/
@[simp]
lemma sheafTranslationHom_one : P.sheafTranslationHom 1 = 𝟙 P.sheaf := by
  ext U p
  simp

/-- Translation of the underlying sheaf by `t` and then by `s` is translation by `s * t`. -/
@[reassoc (attr := simp)]
lemma sheafTranslationHom_comp (s t : (G.obj ⋙ forget GrpCat).sections) :
    P.sheafTranslationHom t ≫ P.sheafTranslationHom s = P.sheafTranslationHom (s * t) := by
  ext U p
  simp [mul_smul]

/-- Equivariant morphisms commute with translation of the underlying sheaves. -/
@[reassoc]
lemma sheafTranslationHom_naturality {Q : Torsor G} (f : P ⟶ Q)
    (s : (G.obj ⋙ forget GrpCat).sections) :
    P.sheafTranslationHom s ≫ f.hom = f.hom ≫ Q.sheafTranslationHom s := by
  ext U p
  simp [f.map_smul]

/-- Translation by a compatible global section, as an automorphism of the underlying sheaf. -/
def sheafTranslationIso (s : (G.obj ⋙ forget GrpCat).sections) : P.sheaf ≅ P.sheaf where
  hom := P.sheafTranslationHom s
  inv := P.sheafTranslationHom s⁻¹

/-- The isomorphism `P.sheafTranslationIso s` is translation by `s`. -/
@[simp]
lemma sheafTranslationIso_hom (s : (G.obj ⋙ forget GrpCat).sections) :
    (P.sheafTranslationIso s).hom = P.sheafTranslationHom s := (rfl)

/-- The inverse of `P.sheafTranslationIso s` is translation by `s⁻¹`. -/
@[simp]
lemma sheafTranslationIso_inv (s : (G.obj ⋙ forget GrpCat).sections) :
    (P.sheafTranslationIso s).inv = P.sheafTranslationHom s⁻¹ := (rfl)

variable [∀ U, IsMulCommutative (G.obj.obj U)]

/-- Positive translation by a compatible global section, as an equivariant morphism. -/
def translationHom (s : (G.obj ⋙ forget GrpCat).sections) : P ⟶ P where
  hom := P.sheafTranslationHom s
  map_smul U g p := by simp [← mul_smul, mul_comm']

@[simp]
lemma translationHom_hom_app (s : (G.obj ⋙ forget GrpCat).sections) (U : Cᵒᵖ)
    (p : P.sheaf.obj.obj U) : (P.translationHom s).hom.hom.app U p =
      GrpCat.sectionsπMonoidHom G.obj U s • p := (rfl)

/-- Translation by the unit section is the identity. -/
@[simp]
lemma translationHom_one : P.translationHom 1 = 𝟙 P :=
  hom_ext P.sheafTranslationHom_one

/-- Equivariant morphisms commute with translation by a global section. -/
@[reassoc]
lemma translationHom_naturality {Q : Torsor G} (f : P ⟶ Q) (s : (G.obj ⋙ forget GrpCat).sections) :
    P.translationHom s ≫ f = f ≫ Q.translationHom s :=
  hom_ext (P.sheafTranslationHom_naturality f s)

/-- Translation gives a homomorphism into the automorphism group of an abelian torsor. -/
def translation : (G.obj ⋙ forget GrpCat).sections →* Aut P where
  toFun s := .of (asIso (P.translationHom s))
  map_one' := by ext1; exact Iso.ext P.translationHom_one
  map_mul' s t := by ext U p; simp [translationHom, mul_smul]

/-- The arrow underlying the automorphism `P.translation s` is positive translation by `s`. -/
@[simp]
lemma translation_asIso_hom (s : (G.obj ⋙ forget GrpCat).sections) :
    (P.translation s).asIso.hom = P.translationHom s := (rfl)

lemma translation_hom_app (s : (G.obj ⋙ forget GrpCat).sections) (U : Cᵒᵖ)
    (p : P.sheaf.obj.obj U) : (P.translation s).asIso.hom.hom.hom.app U p =
      GrpCat.sectionsπMonoidHom G.obj U s • p := by
  rw [translation_asIso_hom, translationHom_hom_app]

/-- Conjugation by an isomorphism of torsors `e : P ≅ Q` sends the translation of `P` by a
compatible global section to the translation of `Q` by the same section. -/
@[simp]
lemma autMulEquivOfIso_translation {Q : Torsor G} (e : P ≅ Q)
    (s : (G.obj ⋙ forget GrpCat).sections) :
    Aut.autMulEquivOfIso e (P.translation s) = Q.translation s := by
  ext1
  refine Iso.ext ?_
  simp [translationHom_naturality]

omit [∀ U, IsMulCommutative (G.obj.obj U)] in
/-- The displacement of a local section `p` under `f`: the difference of `f p` and `p`. -/
def displacement (f : P ⟶ P) (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) : G.obj.obj U :=
  P.sdiv (f.hom.hom.app U p) p

omit [∀ U, IsMulCommutative (G.obj.obj U)] in
/-- The displacement acts by positive translation. -/
@[simp]
lemma displacement_smul (f : P ⟶ P) (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) :
    P.displacement f U p • p = f.hom.hom.app U p :=
  P.sdiv_smul _ p

omit [∀ U, IsMulCommutative (G.obj.obj U)] in
/-- Displacement commutes with restriction. -/
@[simp]
lemma map_displacement (f : P ⟶ P) {U V : Cᵒᵖ} (a : U ⟶ V) (p : P.sheaf.obj.obj U) :
    G.obj.map a (P.displacement f U p) = P.displacement f V (P.sheaf.obj.map a p) := by
  rw [displacement, displacement, map_sdiv, NatTrans.naturality_apply]

/-- Equivariance and commutativity make the displacement independent of a local section. -/
@[simp]
lemma displacement_smul_eq (f : P ⟶ P) (U : Cᵒᵖ) (g : G.obj.obj U)
    (p : P.sheaf.obj.obj U) : P.displacement f U (g • p) = P.displacement f U p := by
  apply P.smul_left_injective (g • p)
  dsimp only
  rw [displacement_smul, f.map_smul, ← displacement_smul P f U p]
  simp only [← mul_smul, mul_comm']

/-- The displacement of an equivariant endomorphism descends to a global section. -/
theorem exists_translationHom_eq (f : P ⟶ P) :
    ∃ s : (G.obj ⋙ forget GrpCat).sections, P.translationHom s = f := by
  let d : P.sheaf ⟶ (sheafCompose J (forget GrpCat.{w})).obj G := ObjectProperty.homMk
    { app U := ↾P.displacement f U
      naturality U V a := by ext p; exact (P.map_displacement f a p).symm }
  obtain ⟨s, hs⟩ := P.exists_sections_eq_of_smul_invariant d
    (fun U g p ↦ P.displacement_smul_eq f U g p)
  refine ⟨s, ?_⟩
  ext U p
  have hp : P.displacement f U p = GrpCat.sectionsπMonoidHom G.obj U s := hs U p
  exact (P.translationHom_hom_app s U p).trans
    ((congrArg (fun g : G.obj.obj U ↦ g • p) hp.symm).trans (P.displacement_smul f U p))

/-- Global translations are distinguished even when the torsor has no global section. -/
theorem translation_injective : Function.Injective P.translation := by
  intro s t h
  apply P.coversTop.sections_ext ((sheafCompose J (forget GrpCat.{w})).obj G)
  rintro ⟨U, ⟨p⟩⟩
  apply P.smul_left_injective p
  dsimp only
  simpa [GrpCat.sectionsπMonoidHom] using
    congrArg (fun e : Aut P ↦ e.asIso.hom.hom.hom.app (op U) p) h

/-- Positive translation identifies global sections with automorphisms of an abelian torsor. -/
def translationEquiv : (G.obj ⋙ forget GrpCat).sections ≃* Aut P :=
  MulEquiv.ofBijective P.translation ⟨P.translation_injective, fun f ↦ by
    obtain ⟨s, hs⟩ := P.exists_translationHom_eq f.asIso.hom
    exact ⟨s, by ext1; exact Iso.ext hs⟩⟩

@[simp]
lemma translationEquiv_apply (s : (G.obj ⋙ forget GrpCat).sections) :
    P.translationEquiv s = P.translation s := (rfl)

/-- The section attached to an automorphism is its displacement at any local section. -/
lemma translationEquiv_symm_apply_val (f : Aut P) (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) :
    (P.translationEquiv.symm f).val U = P.displacement f.asIso.hom U p := by
  apply P.smul_left_injective p
  dsimp only
  rw [displacement_smul]
  have h := congrArg (fun e : Aut P ↦ e.asIso.hom.hom.hom.app U p)
    (P.translationEquiv.apply_symm_apply f)
  rw [translationEquiv_apply, translation_hom_app] at h
  simpa using h

end CategoryTheory.Sheaf.Torsor
