/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Fiber
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Map

/-!
# The positive band of the groupoid of lifts

For a sequence `1 → A → B → D` exact at `A` and `B` with commutative `B`, the automorphism group of
any lift of a `D`-torsor is the group of compatible global sections of `A`. The identification
sends a section to positive translation through `A → B`. The statement applies to arbitrary
sites, without a terminal object and without assuming that the lifted torsor has global sections.

The displacement of an automorphism descends from the cover where its underlying torsor
has sections. Compatibility with the structure isomorphism kills its image in `D`, and
exactness then gives the unique section of `A`. For a monic exact sequence of abelian sheaves,
`ShortComplex.Exact.range_eq_ker` supplies precisely this kernel calculation. No local
surjectivity of `B → D` is needed.

## References

J. S. Milne, *Étale Cohomology*, IV §2, p. 9, for the lifting gerbe with its kernel band.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor.LiftingFiber

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

section Kernel

variable {A B D : Sheaf J GrpCat.{w}} {i : A ⟶ B} {φ : B ⟶ D}
  [∀ U, IsMulCommutative (B.obj.obj U)]
  (hi : ∀ U, Function.Injective (i.hom.app U))
  (hle : ∀ U, (i.hom.app U).hom.range ≤ (φ.hom.app U).hom.ker)
  (hker : ∀ U, (i.hom.app U).hom.range = (φ.hom.app U).hom.ker)
  {P : Torsor D} (L : LiftingFiber φ P)

section Translation

include hle

/-- Positive translation by a section mapping into the kernel is an endomorphism of a lift. -/
def kernelTranslationHom (a : (A.obj ⋙ forget GrpCat).sections) : L ⟶ L :=
  CostructuredArrow.homMk (L.left.translationHom (GrpCat.sectionsMap i.hom a)) (by
    rw [mapFunctor_map_translationHom_eq_id]
    · exact Category.id_comp _
    · intro U
      simpa using
        ((hle U) ⟨a.val U, rfl⟩ : φ.hom.app U (i.hom.app U (a.val U)) = 1))

@[simp]
lemma kernelTranslationHom_left (a : (A.obj ⋙ forget GrpCat).sections) :
    (kernelTranslationHom hle L a).left =
      L.left.translationHom (GrpCat.sectionsMap i.hom a) := (rfl)

lemma kernelTranslationHom_hom_app (a : (A.obj ⋙ forget GrpCat).sections) (U : Cᵒᵖ)
    (p : L.left.sheaf.obj.obj U) :
    (kernelTranslationHom hle L a).left.hom.hom.app U p = i.hom.app U (a.val U) • p := by
  simp

/-- Arrows of lifts commute with positive translation by a kernel section. -/
@[reassoc]
lemma kernelTranslationHom_naturality {M : LiftingFiber φ P} (f : L ⟶ M)
    (a : (A.obj ⋙ forget GrpCat).sections) :
    kernelTranslationHom hle L a ≫ f = f ≫ kernelTranslationHom hle M a :=
  CostructuredArrow.hom_ext _ _ (by
    simpa using L.left.translationHom_naturality f.left (GrpCat.sectionsMap i.hom a))

/-- The homomorphism from kernel sections to automorphisms, with the positive sign convention. -/
def kernelTranslation : (A.obj ⋙ forget GrpCat).sections →* Aut L where
  toFun a := .of (asIso (kernelTranslationHom hle L a))
  map_one' := by ext U p; simp
  map_mul' a b := by ext U p; simp [mul_smul]

@[simp]
lemma kernelTranslation_hom_app (a : (A.obj ⋙ forget GrpCat).sections) (U : Cᵒᵖ)
    (p : L.left.sheaf.obj.obj U) :
    (kernelTranslation hle L a).asIso.hom.left.hom.hom.app U p =
      i.hom.app U (a.val U) • p :=
  kernelTranslationHom_hom_app hle L a U p

/-- Conjugating by an isomorphism of lifts transports positive translation by a kernel section. -/
@[simp]
lemma conjAut_kernelTranslation {M : LiftingFiber φ P} (e : L ≅ M)
    (a : (A.obj ⋙ forget GrpCat).sections) :
    e.conjAut (kernelTranslation hle L a) = kernelTranslation hle M a := by
  apply Aut.ext
  apply Iso.ext
  simp [Iso.conjAut_apply, kernelTranslation, Torsor.translationHom_naturality]

include hi in
/-- Sections of the kernel act faithfully on every lift, even a nontrivial torsor. -/
theorem kernelTranslation_injective : Function.Injective (kernelTranslation hle L) := by
  intro a b hab
  have ht : L.left.translationHom (GrpCat.sectionsMap i.hom a) =
      L.left.translationHom (GrpCat.sectionsMap i.hom b) :=
    congrArg (fun e : Aut L ↦ e.asIso.hom.left) hab
  have hs : GrpCat.sectionsMap i.hom a = GrpCat.sectionsMap i.hom b :=
    L.left.translation_injective (by
      ext U p
      simpa using congrArg (fun k : L.left ⟶ L.left ↦ k.hom.hom.app U p) ht)
  apply Subtype.ext
  funext U
  exact hi U (by simpa using congrArg (fun s ↦ s.val U) hs)

end Translation

include hker

include hi in
/-- Every endomorphism of a lift is a positive translation by a kernel section. -/
theorem exists_kernelTranslationHom_eq (f : L ⟶ L) :
    ∃ a : (A.obj ⋙ forget GrpCat).sections, kernelTranslationHom (fun U ↦ (hker U).le) L a = f := by
  obtain ⟨s, hs⟩ := L.left.exists_translationHom_eq f.left
  have hm : (L.left.translationHom s).hom ≫ L.left.toMap φ = L.left.toMap φ := by
    rw [← toMap_mapFunctor_map, hs, mapFunctor_map_left_eq_id]
    exact Category.comp_id _
  have hk : ∀ (U : Cᵒᵖ) (_p : L.left.sheaf.obj.obj U),
      φ.hom.app U (GrpCat.sectionsπMonoidHom B.obj U s) = 1 := by
    intro U p
    apply (L.left.map φ).smul_left_injective ((L.left.toMap φ).hom.app U p)
    dsimp only
    rw [one_smul]
    exact (Torsor.toMap_smul φ L.left (GrpCat.sectionsπMonoidHom B.obj U s) p).symm.trans
      ((congrArg ((L.left.toMap φ).hom.app U) (L.left.translationHom_hom_app s U p)).symm.trans
        (congrArg (fun k ↦ k.hom.app U p) hm))
  have hzero : GrpCat.sectionsMap φ.hom s = 1 := by
    apply L.left.coversTop.sections_ext ((sheafCompose J (forget GrpCat.{w})).obj D)
    rintro ⟨U, ⟨p⟩⟩
    simpa using hk (op U) p
  obtain ⟨a, ha, -⟩ := (GrpCat.existsUnique_sections_iff hi hker s).mpr (fun U ↦ by
    simpa using congrArg (GrpCat.sectionsπMonoidHom D.obj U) hzero)
  refine ⟨a, CostructuredArrow.hom_ext _ _ ?_⟩
  have has : GrpCat.sectionsMap i.hom a = s := by ext U; simpa using ha U
  simpa only [kernelTranslationHom, CostructuredArrow.homMk_left, has] using hs

include hi in
/-- Kernel sections are exactly the automorphisms of each lift. -/
def kernelTranslationEquiv : (A.obj ⋙ forget GrpCat).sections ≃* Aut L :=
  MulEquiv.ofBijective (kernelTranslation (fun U ↦ (hker U).le) L)
    ⟨kernelTranslation_injective hi (fun U ↦ (hker U).le) L, fun f ↦ by
    obtain ⟨a, ha⟩ := exists_kernelTranslationHom_eq hi hker L f.asIso.hom
    exact ⟨a, by apply Aut.ext; exact Iso.ext ha⟩⟩

@[simp]
lemma kernelTranslationEquiv_apply (a : (A.obj ⋙ forget GrpCat).sections) :
    kernelTranslationEquiv hi hker L a = kernelTranslation (fun U ↦ (hker U).le) L a := (rfl)

/-- The kernel section attached to an automorphism of a lift maps to its displacement at any
local section. -/
lemma app_kernelTranslationEquiv_symm_apply_val (f : Aut L) (U : Cᵒᵖ)
    (p : L.left.sheaf.obj.obj U) :
    i.hom.app U (((kernelTranslationEquiv hi hker L).symm f).val U) =
      L.left.displacement f.asIso.hom.left U p := by
  apply L.left.smul_left_injective p
  dsimp only
  rw [Torsor.displacement_smul]
  have h := congrArg (fun e : Aut L ↦ e.asIso.hom.left.hom.hom.app U p)
    ((kernelTranslationEquiv hi hker L).apply_symm_apply f)
  rw [kernelTranslationEquiv_apply, kernelTranslation_hom_app] at h
  exact h

end Kernel

section Abelian

variable [HasSheafify J AddCommGrpCat.{w}]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
  [Mono S.f] (hS : S.Exact)
  {P : Torsor ((abelianSheafToGrpSheaf J).obj S.X₃)}
  (L : LiftingFiber ((abelianSheafToGrpSheaf J).map S.g) P)

/-- The automorphisms of a lift through a monic exact sequence of abelian sheaves are the
compatible global sections of its kernel, written multiplicatively, acting positively. -/
def abelianBandEquiv :
    (((abelianSheafToGrpSheaf J).obj S.X₁).obj ⋙ forget GrpCat).sections ≃* Aut L := by
  letI : ∀ U, IsMulCommutative (((abelianSheafToGrpSheaf J).obj S.X₂).obj.obj U) := fun U ↦
    (abelianSheafToGrpSheafObjEquiv S.X₂ U).isMulCommutative.mp ⟨⟨mul_comm⟩⟩
  refine kernelTranslationEquiv (fun U a b hab ↦ ?_) hS.range_eq_ker L
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv S.X₁ U).surjective a
  obtain ⟨b, rfl⟩ := (abelianSheafToGrpSheafObjEquiv S.X₁ U).surjective b
  apply congrArg (abelianSheafToGrpSheafObjEquiv S.X₁ U)
  apply Multiplicative.toAdd.injective
  apply Sheaf.injective_app_of_mono S.f U
  simpa only [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
    MulEquiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq] using hab

/-- The abelian band sends `a` to translation by its positive image under the kernel inclusion. -/
@[simp]
lemma abelianBandEquiv_hom_app
    (a : (((abelianSheafToGrpSheaf J).obj S.X₁).obj ⋙ forget GrpCat).sections)
    (U : Cᵒᵖ) (p : L.left.sheaf.obj.obj U) :
    (abelianBandEquiv hS L a).asIso.hom.left.hom.hom.app U p =
      ((abelianSheafToGrpSheaf J).map S.f).hom.app U (a.val U) • p := by
  simp [abelianBandEquiv, kernelTranslationEquiv, kernelTranslation]

/-- The kernel section attached to an automorphism of a lift maps to its displacement at any
local section. -/
lemma app_abelianBandEquiv_symm_apply_val (f : Aut L) (U : Cᵒᵖ) (p : L.left.sheaf.obj.obj U) :
    ((abelianSheafToGrpSheaf J).map S.f).hom.app U (((abelianBandEquiv hS L).symm f).val U) =
      L.left.displacement f.asIso.hom.left U p := by
  apply L.left.smul_left_injective p
  dsimp only
  rw [Torsor.displacement_smul]
  have h := congrArg (fun e : Aut L ↦ e.asIso.hom.left.hom.hom.app U p)
    ((abelianBandEquiv hS L).apply_symm_apply f)
  rw [abelianBandEquiv_hom_app] at h
  exact h

/-- Conjugating by an isomorphism of lifts transports the abelian band. -/
@[simp]
lemma conjAut_abelianBandEquiv {M : LiftingFiber ((abelianSheafToGrpSheaf J).map S.g) P}
    (e : L ≅ M) (a : (((abelianSheafToGrpSheaf J).obj S.X₁).obj ⋙ forget GrpCat).sections) :
    e.conjAut (abelianBandEquiv hS L a) = abelianBandEquiv hS M a := by
  simp only [abelianBandEquiv]
  exact conjAut_kernelTranslation _ L e a

end Abelian

end CategoryTheory.Sheaf.Torsor.LiftingFiber
