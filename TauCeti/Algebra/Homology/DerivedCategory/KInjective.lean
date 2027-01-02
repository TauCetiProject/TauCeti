/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.Algebra.Homology.EssentiallySmall

/-!
# K-injective replacements in the derived category

Let `C` be an abelian category. A K-injective replacement of a cochain complex `K` is a
quasi-isomorphism `K ⟶ I` into a K-injective complex. Such replacements are unique up to
homotopy equivalence (`CochainComplex.IsKInjective.exists_homotopyEquiv`), and the comparison
map is unique up to homotopy (`CochainComplex.IsKInjective.nonempty_homotopy_of_comp`).

When every complex, bounded or not, has a K-injective replacement
(`TauCeti.HasKInjectiveResolutions`), the replacements assemble into a functor
`TauCeti.kInjectiveReplacement C : DerivedCategory C ⥤ HomotopyCategory C (.up ℤ)`. It is right
adjoint to the localization functor `DerivedCategory.Qh`
(`TauCeti.kInjectiveReplacementAdjunction`) and fully faithful, its values are K-injective, its
essential image consists exactly of the K-injective complexes, and the unit `K ⟶ I(K)` of the
adjunction is a quasi-isomorphism, natural in `K` up to homotopy
(`TauCeti.exists_quasiIso_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app`). As a right
adjoint of the triangulated functor `DerivedCategory.Qh`, it commutes with shifts and is
triangulated. Thus morphisms into an object of the derived category are computed as homotopy classes
of chain maps into its replacement, which is how unbounded right derived functors and derived `Hom`
are constructed. The isomorphism `DerivedCategory.QObjKInjectiveReplacementIso` identifies
the localization of the chosen replacement with the original object
(`DerivedCategory.Qh_map_quotient_map_comp_counit` expresses the counit through it, and
`DerivedCategory.quotient_map_comp_kInjectiveReplacement_map_eq_iff` detects commutative triangles
over a morphism of the derived category), and
`DerivedCategory.shiftKInjectiveReplacementIso` identifies the class of the shifted replacement
`I(M)[n]` with `M⟦n⟧`, naturally in `M`
(`DerivedCategory.shiftKInjectiveReplacementIso_naturality`); in degree `0` it is the counit
`I(M) ⟶ M` (`DerivedCategory.shiftKInjectiveReplacementIso_zero_hom`).

Since K-injective replacement is faithful, local smallness of `C` implies local smallness of
any choice of its derived category (`DerivedCategory.locallySmall_of_hasKInjectiveResolutions`).
The smallness universe can be smaller than the morphism universe of that choice.

The adjunction is built from Mathlib's `CochainComplex.IsKInjective.Qh_map_bijective`: maps in
the homotopy category into a K-injective complex are the maps in the derived category. In terms of
chain maps, every map in the derived category into a K-injective complex comes from a chain map
(`CochainComplex.IsKInjective.Q_map_surjective`), and a chain map into a K-injective complex
vanishes in the derived category exactly when it is null-homotopic
(`CochainComplex.IsKInjective.Q_map_eq_zero_iff`).

## References

* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154,
  §1.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace TauCeti

/-- A cochain map is a quasi-isomorphism exactly when its homotopy class becomes
invertible in the derived category. -/
theorem isIso_Qh_map_quotient_map_iff_quasiIso [HasDerivedCategory.{w} C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    IsIso (Qh.map ((HomotopyCategory.quotient C _).map f)) ↔ QuasiIso f :=
  (NatIso.isIso_map_iff (quotientCompQhIso C) f).trans (isIso_Q_map_iff_quasiIso C f)

end TauCeti

namespace CochainComplex.IsKInjective

/-- Precomposition with a quasi-isomorphism is injective on homotopy classes of maps into a
K-injective complex. -/
theorem nonempty_homotopy_of_comp {K K' I : CochainComplex C ℤ} [I.IsKInjective]
    (f : K ⟶ K') [QuasiIso f] (g₁ g₂ : K' ⟶ I) (h : Homotopy (f ≫ g₁) (f ≫ g₂)) :
    Nonempty (Homotopy g₁ g₂) := by
  let := HasDerivedCategory.standard C
  have hf := (TauCeti.isIso_Qh_map_quotient_map_iff_quasiIso f).2 inferInstance
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ((Qh_map_bijective _ I).injective ?_)⟩
  rw [← cancel_epi (Qh.map ((HomotopyCategory.quotient _ _).map f))]
  simp only [← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ h]

/-- K-injective replacements are unique up to homotopy equivalence: if `f₁ : K ⟶ I₁` and
`f₂ : K ⟶ I₂` are quasi-isomorphisms into K-injective complexes, there is a homotopy equivalence
`I₁ ≃ I₂` whose composition with `f₁` is homotopic to `f₂`. -/
theorem exists_homotopyEquiv {K I₁ I₂ : CochainComplex C ℤ} [I₁.IsKInjective] [I₂.IsKInjective]
    (f₁ : K ⟶ I₁) (f₂ : K ⟶ I₂) [QuasiIso f₁] [QuasiIso f₂] :
    ∃ e : HomotopyEquiv I₁ I₂, Nonempty (Homotopy (f₁ ≫ e.hom) f₂) := by
  let := HasDerivedCategory.standard C
  obtain ⟨g, hg⟩ := (Qh_map_bijective ((HomotopyCategory.quotient _ _).obj I₁) I₂).surjective
    ((quotientCompQhIso C).hom.app I₁ ≫ inv (Q.map f₁) ≫ Q.map f₂ ≫
      (quotientCompQhIso C).inv.app I₂)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  have hQ : Q.map g = inv (Q.map f₁) ≫ Q.map f₂ := by
    rw [← cancel_epi ((quotientCompQhIso C).hom.app I₁), ← quotientCompQhIso_hom_naturality, hg]
    simp
  have : QuasiIso g := by
    rw [← isIso_Q_map_iff_quasiIso, hQ]
    infer_instance
  obtain ⟨e, he⟩ := (quasiIso_iff g).1 this
  refine ⟨e, ⟨HomotopyCategory.homotopyOfEq _ _ ((Qh_map_bijective _ I₂).injective ?_)⟩⟩
  rw [← cancel_mono ((quotientCompQhIso C).hom.app I₂)]
  simp [he, hQ]

/-- A chain map into a K-injective complex vanishes in the derived category if and only if it is
null-homotopic. -/
theorem Q_map_eq_zero_iff [HasDerivedCategory.{w} C] {K L : CochainComplex C ℤ} [L.IsKInjective]
    (χ : K ⟶ L) : Q.map χ = 0 ↔ Nonempty (Homotopy χ 0) := by
  -- Transport along `quotientCompQhIso`, which identifies `Q` with `quotient ⋙ Qh`.
  have hQ : Q.map χ = (quotientCompQhIso C).inv.app K ≫
      Qh.map ((HomotopyCategory.quotient _ _).map χ) ≫ (quotientCompQhIso C).hom.app L :=
    (NatIso.naturality_1 _ χ).symm
  -- `Qh` is faithful on maps into the K-injective complex `L`.
  rw [hQ, Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero,
    ← HomotopyCategory.quotient_map_eq_zero_iff, ← (Qh_map_bijective _ L).1.eq_iff,
    Functor.map_zero]

/-- Every map in the derived category into a K-injective complex comes from a chain map. -/
theorem Q_map_surjective [HasDerivedCategory.{w} C] (K L : CochainComplex C ℤ) [L.IsKInjective] :
    Function.Surjective (Q.map : (K ⟶ L) → (Q.obj K ⟶ Q.obj L)) := by
  intro ψ
  obtain ⟨g, hg⟩ := (Qh_map_bijective ((HomotopyCategory.quotient _ _).obj K) L).2
    ((quotientCompQhIso C).hom.app K ≫ ψ ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨χ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨χ, ?_⟩
  rw [← cancel_epi ((quotientCompQhIso C).hom.app K), ← quotientCompQhIso_hom_naturality, hg]
  simp

end CochainComplex.IsKInjective

namespace TauCeti

variable (C) in
/-- An abelian category has K-injective resolutions if every cochain complex, with no
boundedness assumption, admits a quasi-isomorphism into a K-injective complex. -/
class HasKInjectiveResolutions : Prop where
  /-- Every cochain complex has a quasi-isomorphism into a K-injective complex. -/
  exists_quasiIso_isKInjective (K : CochainComplex C ℤ) :
    ∃ (I : CochainComplex C ℤ) (i : K ⟶ I), QuasiIso i ∧ I.IsKInjective

variable [HasKInjectiveResolutions C] [HasDerivedCategory.{w} C]

namespace KInjectiveReplacement

/-- The chosen K-injective replacement of a complex representing an object of `D(C)`. -/
private def complex (X : DerivedCategory C) : CochainComplex C ℤ :=
  (HasKInjectiveResolutions.exists_quasiIso_isKInjective (Q.objPreimage X)).choose

/-- The chosen quasi-isomorphism into the replacement. -/
private def ι (X : DerivedCategory C) : Q.objPreimage X ⟶ complex X :=
  (HasKInjectiveResolutions.exists_quasiIso_isKInjective (Q.objPreimage X)).choose_spec.choose

private instance quasiIso_ι (X : DerivedCategory C) : QuasiIso (ι X) :=
  (HasKInjectiveResolutions.exists_quasiIso_isKInjective
    (Q.objPreimage X)).choose_spec.choose_spec.1

private instance isKInjective_complex (X : DerivedCategory C) : (complex X).IsKInjective :=
  (HasKInjectiveResolutions.exists_quasiIso_isKInjective
    (Q.objPreimage X)).choose_spec.choose_spec.2

/-- The replacement represents the object it replaces. -/
private def iso (X : DerivedCategory C) :
    Qh.obj ((HomotopyCategory.quotient _ _).obj (complex X)) ≅ X :=
  (quotientCompQhIso C).app _ ≪≫ (asIso (Q.map (ι X))).symm ≪≫ Q.objObjPreimageIso X

/-- Maps in the derived category into `X` are homotopy classes of maps into its replacement. -/
private def homEquiv (Y : HomotopyCategory C (.up ℤ)) (X : DerivedCategory C) :
    (Qh.obj Y ⟶ X) ≃ (Y ⟶ (HomotopyCategory.quotient _ _).obj (complex X)) :=
  ((Iso.refl _).homCongr (iso X).symm).trans
    (Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective Y (complex X))).symm

private theorem Qh_map_homEquiv (Y : HomotopyCategory C (.up ℤ)) (X : DerivedCategory C)
    (g : Qh.obj Y ⟶ X) : Qh.map (homEquiv Y X g) = g ≫ (iso X).inv := by
  simp [homEquiv, Iso.homCongr_apply, Equiv.ofBijective_apply_symm_apply]

private theorem homEquiv_naturality (Y' Y : HomotopyCategory C (.up ℤ)) (X : DerivedCategory C)
    (f : Y' ⟶ Y) (g : Qh.obj Y ⟶ X) :
    homEquiv Y' X (Qh.map f ≫ g) = f ≫ homEquiv Y X g :=
  (CochainComplex.IsKInjective.Qh_map_bijective Y' (complex X)).injective (by
    simp [Qh_map_homEquiv])

private theorem homEquiv_symm_apply (Y : HomotopyCategory C (.up ℤ)) (X : DerivedCategory C)
    (h : Y ⟶ (HomotopyCategory.quotient _ _).obj (complex X)) :
    (homEquiv Y X).symm h = Qh.map h ≫ (iso X).hom := by
  rw [Equiv.symm_apply_eq]
  exact (CochainComplex.IsKInjective.Qh_map_bijective Y (complex X)).injective (by
    simp [Qh_map_homEquiv])

end KInjectiveReplacement

open KInjectiveReplacement

variable (C) in
/-- The K-injective replacement functor `D(C) ⥤ K(C)`. It sends an object of the derived category
to a K-injective complex representing it, viewed in the homotopy category. On morphisms it uses
that maps in the derived category into a K-injective complex are homotopy classes of chain
maps. -/
def kInjectiveReplacement : DerivedCategory C ⥤ HomotopyCategory C (.up ℤ) :=
  Adjunction.rightAdjointOfEquiv homEquiv homEquiv_naturality

variable (C) in
/-- The K-injective replacement functor is right adjoint to the localization functor
`DerivedCategory.Qh : K(C) ⥤ D(C)`. -/
def kInjectiveReplacementAdjunction : Qh ⊣ kInjectiveReplacement C :=
  Adjunction.adjunctionOfEquivRight homEquiv homEquiv_naturality

/-- The K-injective replacement functor sends `X` to its chosen replacement `complex X`. -/
private theorem kInjectiveReplacement_obj (X : DerivedCategory C) :
    (kInjectiveReplacement C).obj X = (HomotopyCategory.quotient _ _).obj (complex X) :=
  rfl

/-- The values of the K-injective replacement functor are K-injective complexes. -/
instance isKInjective_kInjectiveReplacement_obj_as (X : DerivedCategory C) :
    CochainComplex.IsKInjective ((kInjectiveReplacement C).obj X).as := by
  rw [kInjectiveReplacement_obj]
  exact isKInjective_complex X

private theorem kInjectiveReplacementAdjunction_counit_app (X : DerivedCategory C) :
    (kInjectiveReplacementAdjunction C).counit.app X = (iso X).hom := by
  rw [kInjectiveReplacementAdjunction, Adjunction.adjunctionOfEquivRight_counit_app,
    homEquiv_symm_apply, Qh.map_id, Category.id_comp]

instance : IsIso (kInjectiveReplacementAdjunction C).counit := by
  have (X : DerivedCategory C) : IsIso ((kInjectiveReplacementAdjunction C).counit.app X) := by
    rw [kInjectiveReplacementAdjunction_counit_app]
    exact (inferInstance : IsIso (iso X).hom)
  exact NatIso.isIso_of_isIso_app _

variable (C) in
/-- The K-injective replacement functor is fully faithful. -/
def fullyFaithfulKInjectiveReplacement : (kInjectiveReplacement C).FullyFaithful :=
  (kInjectiveReplacementAdjunction C).fullyFaithfulROfIsIsoCounit

instance : (kInjectiveReplacement C).Full :=
  (fullyFaithfulKInjectiveReplacement C).full

instance : (kInjectiveReplacement C).Faithful :=
  (fullyFaithfulKInjectiveReplacement C).faithful

/-- The unit `K ⟶ I(K)` of the adjunction, from a complex to the K-injective replacement of its
image in the derived category, is a quasi-isomorphism. -/
theorem quasiIso_kInjectiveReplacementAdjunction_unit_app (K : HomotopyCategory C (.up ℤ)) :
    HomotopyCategory.quasiIso C _ ((kInjectiveReplacementAdjunction C).unit.app K) :=
  (isIso_Qh_map_iff _).1 inferInstance

/-- A chain map `K ⟶ I(K)` representing the unit of the adjunction is a quasi-isomorphism of
complexes into the K-injective replacement of `K`. -/
theorem quasiIso_of_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app
    {K : CochainComplex C ℤ}
    (f : K ⟶ ((kInjectiveReplacement C).obj (Qh.obj ((HomotopyCategory.quotient _ _).obj K))).as)
    (hf : (HomotopyCategory.quotient _ _).map f =
      (kInjectiveReplacementAdjunction C).unit.app ((HomotopyCategory.quotient _ _).obj K)) :
    QuasiIso f := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff, hf]
  exact quasiIso_kInjectiveReplacementAdjunction_unit_app _

/-- The unit `K ⟶ I(K)` of the adjunction is represented by a quasi-isomorphism of complexes. -/
theorem exists_quasiIso_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app
    (K : CochainComplex C ℤ) :
    ∃ f : K ⟶ ((kInjectiveReplacement C).obj (Qh.obj ((HomotopyCategory.quotient _ _).obj K))).as,
      QuasiIso f ∧ (HomotopyCategory.quotient _ _).map f =
        (kInjectiveReplacementAdjunction C).unit.app ((HomotopyCategory.quotient _ _).obj K) :=
  have ⟨f, hf⟩ := (HomotopyCategory.quotient C _).map_surjective _
  ⟨f, quasiIso_of_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app f hf, hf⟩

/-- The essential image of the K-injective replacement functor consists exactly of the
K-injective complexes. -/
theorem mem_essImage_kInjectiveReplacement_iff (K : HomotopyCategory C (.up ℤ)) :
    (kInjectiveReplacement C).essImage K ↔ CochainComplex.IsKInjective K.as := by
  refine ⟨fun ⟨X, ⟨e⟩⟩ ↦ (HomotopyCategory.homotopyEquivOfIso e).isKInjective, fun _ ↦ ?_⟩
  rw [← (kInjectiveReplacementAdjunction C).isIso_unit_app_iff_mem_essImage]
  obtain ⟨f, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective
    ((kInjectiveReplacementAdjunction C).unit.app K)
  have := quasiIso_of_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app f hf
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1 this
  rw [← hf]
  exact (HomotopyCategory.isoOfHomotopyEquiv e).isIso_hom

/-- The unit `K ⟶ I(K)` of the adjunction is an isomorphism when `K` is already K-injective. -/
instance (K : HomotopyCategory C (.up ℤ)) [CochainComplex.IsKInjective K.as] :
    IsIso ((kInjectiveReplacementAdjunction C).unit.app K) :=
  (kInjectiveReplacementAdjunction C).isIso_unit_app_iff_mem_essImage.2
    ((mem_essImage_kInjectiveReplacement_iff K).2 inferInstance)

/-- The K-injective replacement functor commutes with shifts: this is the structure induced by
the adjunction `DerivedCategory.Qh ⊣ kInjectiveReplacement C` from that of `DerivedCategory.Qh`. -/
noncomputable instance : (kInjectiveReplacement C).CommShift ℤ :=
  (kInjectiveReplacementAdjunction C).rightAdjointCommShift ℤ

instance : (kInjectiveReplacementAdjunction C).CommShift ℤ :=
  (kInjectiveReplacementAdjunction C).commShift_of_leftAdjoint ℤ

/-- The K-injective replacement functor is triangulated. -/
instance : (kInjectiveReplacement C).IsTriangulated :=
  (kInjectiveReplacementAdjunction C).isTriangulated_rightAdjoint

end TauCeti

namespace DerivedCategory

universe w'

/-- An abelian category with K-injective resolutions has a locally small unbounded derived
category whenever the original category is locally small. This applies to any choice of
the localization, including a choice with morphism types in a larger universe. -/
instance locallySmall_of_hasKInjectiveResolutions [LocallySmall.{w} C]
    [TauCeti.HasKInjectiveResolutions C] [HasDerivedCategory.{w'} C] :
    LocallySmall.{w} (DerivedCategory C) :=
  locallySmall_of_faithful (TauCeti.kInjectiveReplacement C)

open TauCeti

variable [HasKInjectiveResolutions C] [HasDerivedCategory.{w} C]

/-- The localization of the chosen K-injective replacement represents the original object. -/
def QObjKInjectiveReplacementIso (X : DerivedCategory C) :
    Q.obj ((kInjectiveReplacement C).obj X).as ≅ X :=
  ((quotientCompQhIso C).app ((kInjectiveReplacement C).obj X).as).symm ≪≫
    (asIso (kInjectiveReplacementAdjunction C).counit).app X

/-- The comparison to the original object is induced by the counit of the adjunction. -/
@[simp, reassoc]
lemma QObjKInjectiveReplacementIso_hom (X : DerivedCategory C) :
    (QObjKInjectiveReplacementIso X).hom =
      (quotientCompQhIso C).inv.app ((kInjectiveReplacement C).obj X).as ≫
        (kInjectiveReplacementAdjunction C).counit.app X := by
  simp [QObjKInjectiveReplacementIso]

/-- Let `I(L)` be the K-injective replacement of `L`. For a chain map `x : Z ⟶ I(L)`, the image
under `Qh` of the homotopy class of `x`, followed by the counit `I(L) ⟶ L`, is `Q.map x` followed by
`QObjKInjectiveReplacementIso L`, up to the identification `quotientCompQhIso` at `Z`. -/
lemma Qh_map_quotient_map_comp_counit (L : DerivedCategory C) {Z : CochainComplex C ℤ}
    (x : Z ⟶ ((kInjectiveReplacement C).obj L).as) :
    Qh.map ((HomotopyCategory.quotient _ _).map x) ≫
        (kInjectiveReplacementAdjunction C).counit.app L =
      (quotientCompQhIso C).hom.app Z ≫ Q.map x ≫ (QObjKInjectiveReplacementIso L).hom := by
  rw [QObjKInjectiveReplacementIso_hom]
  -- The naturality square is stated for `(quotient _ _ ⋙ Qh).map x`, which is
  -- `Qh.map ((quotient _ _).map x)` by `Functor.comp_map`. The counit starts at `Qh.obj I(L)`,
  -- where `I(L)` is identified with the class `(quotient _ _).obj I(L).as` of its underlying
  -- complex. The two are equal by definition, but not syntactically.
  exact (NatIso.naturality_2_assoc (quotientCompQhIso C) x _).symm

/-- Let `f : L' ⟶ L` be a morphism of the derived category, and let `x' : Z ⟶ I(L')` and
`x : Z ⟶ I(L)` be chain maps to the K-injective replacements. The triangle formed by `x'`, `x` and
`kInjectiveReplacement.map f` commutes up to homotopy if and only if the triangle formed by the
induced morphisms `Q.obj Z ⟶ L'` and `Q.obj Z ⟶ L` and by `f` commutes in the derived category. -/
lemma quotient_map_comp_kInjectiveReplacement_map_eq_iff {L L' : DerivedCategory C} (f : L' ⟶ L)
    {Z : CochainComplex C ℤ} (x' : Z ⟶ ((kInjectiveReplacement C).obj L').as)
    (x : Z ⟶ ((kInjectiveReplacement C).obj L).as) :
    (HomotopyCategory.quotient _ _).map x' ≫ (kInjectiveReplacement C).map f =
        (HomotopyCategory.quotient _ _).map x ↔
      Q.map x' ≫ (QObjKInjectiveReplacementIso L').hom ≫ f =
        Q.map x ≫ (QObjKInjectiveReplacementIso L).hom := by
  -- The replacement `I(L)`, an object of the homotopy category, is identified with the class
  -- `(quotient _ _).obj I(L).as` of its underlying complex, and the same for `L'`. The two are
  -- equal by definition, but not syntactically.
  refine ((kInjectiveReplacementAdjunction C).homEquiv _ _).symm.injective.eq_iff.symm.trans ?_
  rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_counit,
    Adjunction.homEquiv_counit, Qh_map_quotient_map_comp_counit, Qh_map_quotient_map_comp_counit,
    Category.assoc, Category.assoc]
  -- `(quotientCompQhIso C).hom.app Z` starts at `(quotient _ _ ⋙ Qh).obj Z`, which is
  -- `Qh.obj ((quotient _ _).obj Z)` by `Functor.comp_obj`.
  exact cancel_epi ((quotientCompQhIso C).hom.app Z)

/-- The inverse comparison first applies the inverse of the counit. -/
@[simp, reassoc]
lemma QObjKInjectiveReplacementIso_inv (X : DerivedCategory C) :
    (QObjKInjectiveReplacementIso X).inv =
      inv ((kInjectiveReplacementAdjunction C).counit.app X) ≫
        (quotientCompQhIso C).hom.app ((kInjectiveReplacement C).obj X).as := by
  simp only [QObjKInjectiveReplacementIso, Iso.trans_inv, Iso.symm_inv, Iso.app_hom,
    Iso.app_inv, asIso_inv]
  -- The quotient object uses the underlying complex `.as` of the chosen replacement.
  exact congrArg (fun f ↦ f ≫ (quotientCompQhIso C).hom.app ((kInjectiveReplacement C).obj X).as)
    (NatIso.isIso_inv_app (kInjectiveReplacementAdjunction C).counit X)

/-- The shift of the K-injective replacement of `M` represents `M⟦n⟧`. -/
def shiftKInjectiveReplacementIso (M : DerivedCategory C) (n : ℤ) :
    Qh.obj ((HomotopyCategory.quotient C _).obj (((kInjectiveReplacement C).obj M).as⟦n⟧)) ≅
      M⟦n⟧ :=
  Qh.mapIso (((HomotopyCategory.quotient C _).commShiftIso n).app _) ≪≫
    (Qh.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso ((asIso (kInjectiveReplacementAdjunction C).counit).app M)

/-- The shift of the K-injective replacement of `M` is identified with `M⟦n⟧` through the
commutation of the localization functors with the shift and the counit `I(M) ⟶ M`. -/
lemma shiftKInjectiveReplacementIso_hom (M : DerivedCategory C) (n : ℤ) :
    (shiftKInjectiveReplacementIso M n).hom =
      Qh.map (((HomotopyCategory.quotient C _).commShiftIso n).hom.app
          ((kInjectiveReplacement C).obj M).as) ≫
        (Qh.commShiftIso n).hom.app ((kInjectiveReplacement C).obj M) ≫
          ((kInjectiveReplacementAdjunction C).counit.app M)⟦n⟧' :=
  (rfl)

/-- In degree `0`, the identification `shiftKInjectiveReplacementIso` is the counit `I(M) ⟶ M`,
up to the identifications of the replacement and of `M` with their shifts by `0`. -/
lemma shiftKInjectiveReplacementIso_zero_hom (M : DerivedCategory C) :
    (shiftKInjectiveReplacementIso M 0).hom =
      Qh.map ((HomotopyCategory.quotient C _).map ((shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app
          ((kInjectiveReplacement C).obj M).as)) ≫
        (kInjectiveReplacementAdjunction C).counit.app M ≫
          (shiftFunctorZero (DerivedCategory C) ℤ).inv.app M := by
  -- The class of the underlying complex of the replacement is the replacement itself, by
  -- definition of the homotopy category, so the two shift isomorphisms of the homotopy category
  -- are mutually inverse.
  have h : (shiftFunctorZero (HomotopyCategory C (ComplexShape.up ℤ)) ℤ).inv.app
        ((HomotopyCategory.quotient C _).obj ((kInjectiveReplacement C).obj M).as) ≫
      (shiftFunctorZero (HomotopyCategory C (ComplexShape.up ℤ)) ℤ).hom.app
        ((kInjectiveReplacement C).obj M) =
        𝟙 ((HomotopyCategory.quotient C _).obj ((kInjectiveReplacement C).obj M).as) :=
    Iso.inv_hom_id_app _ _
  rw [shiftKInjectiveReplacementIso_hom, Functor.commShiftIso_zero, Functor.commShiftIso_zero,
    Functor.CommShift.isoZero_hom_app, Functor.CommShift.isoZero_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, h, Category.comp_id]
  exact congrArg (_ ≫ ·) ((shiftFunctorZero (DerivedCategory C) ℤ).inv.naturality
    ((kInjectiveReplacementAdjunction C).counit.app M)).symm

/-- Let the chain map `f : P ⟶ I(M)` represent `g : P ⟶ M` in the derived category. Then `f⟦n⟧`
represents `g⟦n⟧`, up to the commutation of the localization functors with the shift. -/
lemma Qh_map_shift_comp_shiftKInjectiveReplacementIso_hom {P : CochainComplex C ℤ}
    {M : DerivedCategory C} (f : P ⟶ ((kInjectiveReplacement C).obj M).as)
    (g : Qh.obj ((HomotopyCategory.quotient C _).obj P) ⟶ M)
    (h : Qh.map ((HomotopyCategory.quotient C _).map f) ≫
      (kInjectiveReplacementAdjunction C).counit.app M = g) (n : ℤ) :
    Qh.map ((HomotopyCategory.quotient C _).map (f⟦n⟧')) ≫
        (shiftKInjectiveReplacementIso M n).hom =
      Qh.map (((HomotopyCategory.quotient C _).commShiftIso n).hom.app P) ≫
        (Qh.commShiftIso n).hom.app ((HomotopyCategory.quotient C _).obj P) ≫ g⟦n⟧' := by
  rw [shiftKInjectiveReplacementIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Qh.map_comp_assoc, Functor.commShiftIso_hom_naturality, Qh.map_comp_assoc,
    Functor.commShiftIso_hom_naturality_assoc]
  congr 2
  -- `h` writes the K-injective replacement of `M` as the class of its underlying complex, so
  -- `rw [← Functor.map_comp]` does not apply.
  exact ((shiftFunctor _ n).map_comp _ _).symm.trans (congrArg (shiftFunctor _ n).map h)

/-- Let the chain map `g' : I(M) ⟶ I(M')` represent the map of K-injective replacements induced by
`g : M ⟶ M'`. Then `g'⟦n⟧` represents `g⟦n⟧` under the identifications of the shifted
replacements with `M⟦n⟧` and `M'⟦n⟧`. -/
lemma shiftKInjectiveReplacementIso_naturality {M M' : DerivedCategory C} (g : M ⟶ M')
    (g' : ((kInjectiveReplacement C).obj M).as ⟶ ((kInjectiveReplacement C).obj M').as)
    (hg' : (HomotopyCategory.quotient C _).map g' = (kInjectiveReplacement C).map g) (n : ℤ) :
    Qh.map ((HomotopyCategory.quotient C _).map (g'⟦n⟧')) ≫
        (shiftKInjectiveReplacementIso M' n).hom =
      (shiftKInjectiveReplacementIso M n).hom ≫ g⟦n⟧' := by
  have h : Qh.map ((HomotopyCategory.quotient C _).map g') ≫
      (kInjectiveReplacementAdjunction C).counit.app M' =
        (kInjectiveReplacementAdjunction C).counit.app M ≫ g := by
    rw [hg']
    exact (kInjectiveReplacementAdjunction C).counit.naturality g
  rw [Qh_map_shift_comp_shiftKInjectiveReplacementIso_hom g' _ h, shiftKInjectiveReplacementIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, asIso_hom, Category.assoc]
  rw [Functor.map_comp]

end DerivedCategory
