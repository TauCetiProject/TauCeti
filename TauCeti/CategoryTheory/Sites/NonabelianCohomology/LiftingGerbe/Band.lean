/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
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
exactness then gives the unique section of `A`. No local surjectivity of `B → D` is needed.
The specialization to abelian sheaves is in
`TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.AbelianBand`.

## References

J. S. Milne, *Étale Cohomology*, IV §2, p. 9, for the lifting gerbe with its kernel band.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf.Torsor.LiftingFiber

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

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
    have ha : GrpCat.sectionsMap φ.hom (GrpCat.sectionsMap i.hom a) = 1 := by
      ext U
      simpa using (hle U ⟨a.val U, rfl⟩ : φ.hom.app U (i.hom.app U (a.val U)) = 1)
    rw [(mapFunctor_map_translationHom_eq_id_iff φ L.left _).mpr ha]
    exact Category.id_comp _)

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

/-- The arrow underlying the automorphism `kernelTranslation hle L a` is positive translation by
`a`. -/
@[simp]
lemma kernelTranslation_asIso_hom (a : (A.obj ⋙ forget GrpCat).sections) :
    (kernelTranslation hle L a).asIso.hom = kernelTranslationHom hle L a := (rfl)

lemma kernelTranslation_hom_app (a : (A.obj ⋙ forget GrpCat).sections) (U : Cᵒᵖ)
    (p : L.left.sheaf.obj.obj U) :
    (kernelTranslation hle L a).asIso.hom.left.hom.hom.app U p =
      i.hom.app U (a.val U) • p := by
  rw [kernelTranslation_asIso_hom, kernelTranslationHom_hom_app]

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
  obtain ⟨a, rfl, -⟩ := (GrpCat.existsUnique_sections_iff hi hker s).mpr
    ((mapFunctor_map_translationHom_eq_id_iff φ L.left s).mp
      (hs ▸ mapFunctor_map_left_eq_id f))
  exact ⟨a, CostructuredArrow.hom_ext _ _ hs⟩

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

end CategoryTheory.Sheaf.Torsor.LiftingFiber
