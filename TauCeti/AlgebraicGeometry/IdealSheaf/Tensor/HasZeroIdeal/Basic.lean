/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Morphisms of modules with a given zero ideal

Let `I` be an ideal sheaf on a scheme `X`. We say that a morphism `u : A ⟶ B` of `𝒪_X`-modules has
*zero ideal* `I` (`AlgebraicGeometry.Scheme.Modules.Hom.HasZeroIdeal`) if it is the inclusion of
`I ⊆ 𝒪_X` tensored with `B`, that is, if there is an isomorphism `A ≅ B ⊗ I` that carries `u` to
`B ⊗ I ⟶ B ⊗ 𝒪_X ≅ B`.

For arbitrary modules this is a relation. For instance, the identity of a zero module has any ideal
as a zero ideal. The map obtained by tensoring the inclusion need not be a monomorphism.

## Main results

* `HasZeroIdeal.whiskerLeft`, `HasZeroIdeal.whiskerRight`: tensoring with a module keeps the zero
  ideal.
* `HasZeroIdeal.of_whiskerLeft`, `HasZeroIdeal.of_whiskerRight`: tensoring with a module
  admitting a tensor inverse reflects the zero ideal.
* `HasZeroIdeal.exists_iso_hom_comp_eq`: two maps into the same module with the same zero ideal
  differ by an isomorphism of their sources.
* `HasZeroIdeal.comp_of_isIso_sheafMul`: zero ideals multiply under composition when the
  multiplication map to the product ideal is invertible.
* `HasZeroIdeal.imageIdealSheaf_eq`: a zero ideal of a functional on a quasi-coherent module
  equals its image ideal.

The zero ideal relation, transport by isomorphisms, tensor and product laws, image criterion
and comparison of sources
are adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {A B C : X.Modules} {I : X.IdealSheafData}

/-- The morphism `u : A ⟶ B` *has zero ideal `I`* if there is an isomorphism `A ≅ B ⊗ I` that
carries `u` to `B` tensored with the inclusion `I ⟶ 𝒪_X`. -/
def HasZeroIdeal (u : A ⟶ B) (I : X.IdealSheafData) : Prop :=
  ∃ e : A ≅ B ⊗ I.sheaf, e.hom ≫ I.tensorSheafι B = u

/-- The defining property of `HasZeroIdeal`. -/
lemma hasZeroIdeal_iff {u : A ⟶ B} : u.HasZeroIdeal I ↔
    ∃ e : A ≅ B ⊗ I.sheaf, e.hom ≫ I.tensorSheafι B = u := Iff.rfl

/-- A functional has zero ideal `I` exactly when it identifies its source with `I` over `𝒪_X`. -/
lemma hasZeroIdeal_iff_exists_iso_sheaf {M : X.Modules} {φ : M ⟶ 𝟙_ X.Modules} :
    φ.HasZeroIdeal I ↔ ∃ e : M ≅ I.sheaf, e.hom ≫ I.sheafιUnit = φ := by
  rw [hasZeroIdeal_iff, Scheme.IdealSheafData.tensorSheafι_tensorUnit]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e ≪≫ λ_ I.sheaf, by rw [Iso.trans_hom, Category.assoc]⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e ≪≫ (λ_ I.sheaf).symm, by simp⟩

end AlgebraicGeometry.Scheme.Modules.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

-- At the unit ideal, simplify the canonical inclusion before `hasZeroIdeal_top_iff`.
/-- The inclusion of an ideal into the structure sheaf has that ideal as zero ideal. -/
@[simp high]
lemma hasZeroIdeal_sheafιUnit (I : X.IdealSheafData) : I.sheafιUnit.HasZeroIdeal I :=
  Modules.Hom.hasZeroIdeal_iff_exists_iso_sheaf.mpr ⟨Iso.refl _, by simp⟩

/-- The inclusion `I ⟶ 𝒪_X` tensored with `B` has zero ideal `I`. -/
@[simp high]
lemma hasZeroIdeal_tensorSheafι (I : X.IdealSheafData) (B : X.Modules) :
    (I.tensorSheafι B).HasZeroIdeal I :=
  Modules.Hom.hasZeroIdeal_iff.mpr ⟨Iso.refl _, by simp⟩

/-- When multiplication identifies `I ⊗ J` with `I * J`, the inclusion of `K = I * J` into `I`
has zero ideal `J`. -/
lemma hasZeroIdeal_sheafHomOfLE_of_isIso_sheafMul (K : X.IdealSheafData)
    {I J : X.IdealSheafData} [IsIso (sheafMul I J)] (h : K ≤ I) (hK : K = I * J) :
    (K.sheafHomOfLE h).HasZeroIdeal J := by
  subst hK
  refine Modules.Hom.hasZeroIdeal_iff.mpr ⟨(asIso (sheafMul I J)).symm, ?_⟩
  rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, ← cancel_mono I.sheafιUnit]
  rw [Category.assoc, sheafHomOfLE_sheafιUnit, sheafMul_sheafιUnit,
    tensorSheafι_eq_whiskerLeft_sheafιUnit]
  simp only [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {A B C : X.Modules} {I : X.IdealSheafData}

/-- A morphism has the unit ideal as zero ideal exactly when it is an isomorphism. -/
@[simp]
lemma hasZeroIdeal_top_iff (u : A ⟶ B) : u.HasZeroIdeal ⊤ ↔ IsIso u := by
  have : IsIso (⊤ : X.IdealSheafData).sheafιUnit := by
    rw [Scheme.IdealSheafData.sheafιUnit_def]
    infer_instance
  have : IsIso ((⊤ : X.IdealSheafData).tensorSheafι B) := by
    rw [Scheme.IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit]
    infer_instance
  rw [hasZeroIdeal_iff]
  constructor
  · rintro ⟨e, rfl⟩
    infer_instance
  · intro hu
    exact ⟨asIso u ≪≫ (asIso ((⊤ : X.IdealSheafData).tensorSheafι B)).symm, by simp⟩

namespace HasZeroIdeal

/-- Composing with an isomorphism of the source keeps the zero ideal. -/
lemma iso_comp {u : B ⟶ C} (hu : u.HasZeroIdeal I) (e : A ≅ B) :
    HasZeroIdeal (e.hom ≫ u) I := by
  obtain ⟨i, rfl⟩ := hasZeroIdeal_iff.mp hu
  exact hasZeroIdeal_iff.mpr ⟨e ≪≫ i, by simp⟩

/-- Composing with an isomorphism of the target keeps the zero ideal. -/
lemma comp_iso {u : A ⟶ B} (hu : u.HasZeroIdeal I) (e : B ≅ C) :
    HasZeroIdeal (u ≫ e.hom) I := by
  obtain ⟨i, rfl⟩ := hasZeroIdeal_iff.mp hu
  exact hasZeroIdeal_iff.mpr ⟨i ≪≫ whiskerRightIso e I.sheaf, by simp⟩

/-- Tensoring on the left keeps the zero ideal. -/
lemma whiskerLeft {u : A ⟶ B} (hu : u.HasZeroIdeal I) (E : X.Modules) :
    HasZeroIdeal (E ◁ u) I := by
  obtain ⟨i, rfl⟩ := hasZeroIdeal_iff.mp hu
  exact hasZeroIdeal_iff.mpr ⟨whiskerLeftIso E i ≪≫ (α_ E B I.sheaf).symm,
    by simp [Scheme.IdealSheafData.tensorSheafι_tensor]⟩

/-- Tensoring on the right keeps the zero ideal. -/
lemma whiskerRight {u : A ⟶ B} (hu : u.HasZeroIdeal I) (E : X.Modules) :
    HasZeroIdeal (u ▷ E) I := by
  have h := ((hu.whiskerLeft E).iso_comp (β_ A E)).comp_iso (β_ E B)
  simpa using h

/-- Two morphisms into `C` with the same zero ideal differ by an isomorphism of their sources. -/
lemma exists_iso_hom_comp_eq {u : A ⟶ C} {v : B ⟶ C} (hu : u.HasZeroIdeal I)
    (hv : v.HasZeroIdeal I) : ∃ e : A ≅ B, e.hom ≫ v = u := by
  obtain ⟨i, rfl⟩ := hasZeroIdeal_iff.mp hu
  obtain ⟨j, rfl⟩ := hasZeroIdeal_iff.mp hv
  exact ⟨i ≪≫ j.symm, by simp⟩

/-- A morphism that has zero ideal `I` after tensoring with an invertible module has zero ideal
`I`. -/
lemma of_whiskerRight {u : A ⟶ B} {E E' : X.Modules} (hu : HasZeroIdeal (u ▷ E) I)
    (e : E ⊗ E' ≅ 𝟙_ X.Modules) : u.HasZeroIdeal I := by
  let η := (tensorRightEquivalenceOfIso (β_ E' E ≪≫ e) e).counitIso
  rw [← Functor.id_map u, ← NatIso.naturality_1 η u]
  exact ((hu.whiskerRight E').comp_iso (η.app B)).iso_comp (η.app A).symm

/-- Tensoring on the left with a module admitting a tensor inverse reflects the zero ideal. -/
lemma of_whiskerLeft {u : A ⟶ B} {E E' : X.Modules} (hu : HasZeroIdeal (E ◁ u) I)
    (e : E ⊗ E' ≅ 𝟙_ X.Modules) : u.HasZeroIdeal I := by
  apply of_whiskerRight _ e
  simpa using (hu.iso_comp (β_ A E)).comp_iso (β_ E B)

/-- Maps with zero ideals `I` and `J` compose to a map with zero ideal `J * I` when multiplication
identifies `J ⊗ I` with `J * I`. -/
lemma comp_of_isIso_sheafMul {J : X.IdealSheafData} {u : A ⟶ B} {v : B ⟶ C}
    (hu : u.HasZeroIdeal I) (hv : v.HasZeroIdeal J)
    [IsIso (Scheme.IdealSheafData.sheafMul J I)] : HasZeroIdeal (u ≫ v) (J * I) := by
  obtain ⟨i, rfl⟩ := hasZeroIdeal_iff.mp hu
  obtain ⟨j, rfl⟩ := hasZeroIdeal_iff.mp hv
  have h : J * I ≤ J := mul_le_of_le_one_right bot_le le_top
  obtain ⟨k, hk⟩ := hasZeroIdeal_iff.mp
    ((J * I).hasZeroIdeal_sheafHomOfLE_of_isIso_sheafMul h rfl)
  refine hasZeroIdeal_iff.mpr ⟨i ≪≫ whiskerRightIso j I.sheaf ≪≫ α_ C J.sheaf I.sheaf ≪≫
    whiskerLeftIso C k.symm, ?_⟩
  -- Identify the map from J ⊗ I to J using the zero ideal of the inclusion J * I ⟶ J.
  have he : k.inv ≫ (J * I).sheafHomOfLE h = I.tensorSheafι J.sheaf := by
    rw [← hk, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Category.assoc, ← Scheme.IdealSheafData.tensorSheafι_naturality_assoc,
    Scheme.IdealSheafData.tensorSheafι_tensor]
  rw [← he, Scheme.IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit,
    Scheme.IdealSheafData.tensorSheafι_eq_whiskerLeft_sheafιUnit,
    ← Scheme.IdealSheafData.sheafHomOfLE_sheafιUnit _ h]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The image ideal of a functional on a quasi-coherent module equals any zero ideal it has. -/
theorem imageIdealSheaf_eq {M : X.Modules} [M.IsQuasicoherent] {φ : M ⟶ 𝟙_ X.Modules}
    (hφ : HasZeroIdeal φ I) : φ.imageIdealSheaf = I := by
  obtain ⟨e, rfl⟩ := hasZeroIdeal_iff_exists_iso_sheaf.mp hφ
  rw [imageIdealSheaf_comp_iso]
  rw [Scheme.IdealSheafData.sheafιUnit_def, Scheme.IdealSheafData.imageIdealSheaf_sheafι]

end HasZeroIdeal

end AlgebraicGeometry.Scheme.Modules.Hom
