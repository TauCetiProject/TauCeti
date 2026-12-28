/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.Analysis.Normed.Ring.Completion
public import TauCeti.Analysis.Normed.Ring.IsBounded

/-!
# Contractive maps and separated completion of commutative rings

A seminorm is part of the object in `TauCeti.SeminormedCommRingCat`. We impose the weak unit
bound so that the zero ring is allowed and the integers with their usual norm are initial.
The full subcategory `TauCeti.BanachCommRingCat` consists of the separated complete objects.

The adjunction `TauCeti.SeminormedCommRingCat.completionAdjunction` allows one to construct
colimits of Banach rings by first forming a seminormed colimit and then completing it.
The hom-set equivalence restricts along the norm-preserving map to the completion, even
when that map has a kernel.

## References

* Peter Scholze, *Berkovich Motives*, Definitions 2.1–2.2 and Proposition 2.4.
* The bundled presentation follows Mathlib's `SemiNormedGrp₁`.
-/

public section

open CategoryTheory CategoryTheory.Limits UniformSpace

universe u

namespace TauCeti

/-- A commutative seminormed ring with unit of norm at most one. -/
structure SeminormedCommRingCat where
  /-- Bundle a seminormed commutative ring satisfying the unit bound. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [str : SeminormedCommRing carrier]
  /-- The normalization allows the seminorm to vanish identically. -/
  norm_one_le : ‖(1 : carrier)‖ ≤ 1

attribute [instance] SeminormedCommRingCat.str

namespace SeminormedCommRingCat

instance : CoeSort SeminormedCommRingCat Type* := ⟨carrier⟩

/-- A contractive unital ring map. -/
@[ext]
structure Hom (A B : SeminormedCommRingCat.{u}) where
  /-- The underlying ring homomorphism. -/
  hom : A →+* B
  /-- The seminorm does not increase. -/
  norm_le : ∀ a, ‖hom a‖ ≤ ‖a‖

instance : LargeCategory.{u} SeminormedCommRingCat where
  Hom := Hom
  id A := ⟨RingHom.id A, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun a ↦ (g.norm_le _).trans (f.norm_le a)⟩

variable {A B C : SeminormedCommRingCat.{u}}

@[ext]
lemma ext {f g : A ⟶ B} (h : ∀ a, f.hom a = g.hom a) : f = g :=
  Hom.ext (RingHom.ext h)

@[simp]
lemma hom_id (A : SeminormedCommRingCat) : (𝟙 A : A ⟶ A).hom = RingHom.id A := rfl

@[simp]
lemma hom_comp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Contractive morphisms are bounded, so they act on the Berkovich spectrum. -/
lemma Hom.isBounded (f : Hom A B) : f.hom.IsBounded :=
  RingHom.isBounded_of_norm_le f.norm_le

/-- The full subcategory condition for Banach rings. -/
abbrev isBanach : ObjectProperty SeminormedCommRingCat :=
  fun A ↦ T0Space A ∧ CompleteSpace A

end SeminormedCommRingCat

/-- The category of separated complete commutative seminormed rings with contractive maps. -/
abbrev BanachCommRingCat := SeminormedCommRingCat.isBanach.FullSubcategory

namespace BanachCommRingCat

/-- Separation promotes the specified seminorm to a norm without changing the uniformity. -/
instance (B : BanachCommRingCat) : NormedCommRing B.obj :=
  letI : T0Space B.obj := B.property.1
  { B.obj.str, MetricSpace.ofT0PseudoMetricSpace B.obj with }

instance (B : BanachCommRingCat) : CompleteSpace B.obj := B.property.2

/-- Bundle a complete normed commutative ring with unit of norm at most one. -/
abbrev of (R : Type u) [NormedCommRing R] [CompleteSpace R] (h : ‖(1 : R)‖ ≤ 1) :
    BanachCommRingCat :=
  ⟨.of R h, inferInstance, inferInstance⟩

end BanachCommRingCat

namespace SeminormedCommRingCat

noncomputable section

/-- Separated completion with the original seminorm on the dense image. -/
abbrev completionObj (A : SeminormedCommRingCat) : BanachCommRingCat :=
  .of (Completion A) (by rw [← Completion.coe_one, Completion.norm_coe]; exact A.norm_one_le)

/-- The canonical contractive homomorphism to separated completion. -/
def toCompletion (A : SeminormedCommRingCat) : A ⟶ (completionObj A).obj :=
  ⟨Completion.coeRingHom, fun a ↦ (Completion.norm_coe a).le⟩

@[simp]
lemma toCompletion_hom (A : SeminormedCommRingCat) :
    (toCompletion A).hom = Completion.coeRingHom := (rfl)

variable (A : SeminormedCommRingCat.{u}) (B : BanachCommRingCat.{u})

/-- Contractive homomorphisms to a Banach ring extend uniquely to separated completion. -/
def completionHomEquiv : (completionObj A ⟶ B) ≃ (A ⟶ B.obj) where
  toFun g := toCompletion A ≫ g.hom
  invFun f := ObjectProperty.homMk
    ⟨Completion.extensionHom f.hom f.isBounded.continuous, fun x ↦ by
      induction x using Completion.induction_on with
      | hp => exact isClosed_le Completion.continuous_extension.norm continuous_norm
      | ih a => simpa only [Completion.extensionHom_coe, Completion.norm_coe] using f.norm_le a⟩
  left_inv g := by
    apply ObjectProperty.hom_ext
    apply Hom.ext
    -- The function underlying extensionHom is the uniform space extension.
    refine RingHom.coe_inj (Completion.ext Completion.continuous_extension
      g.hom.isBounded.continuous ?_)
    intro a
    exact Completion.extensionHom_coe (toCompletion A ≫ g.hom).hom
      (toCompletion A ≫ g.hom).isBounded.continuous a
  right_inv f := by
    apply Hom.ext
    exact RingHom.ext fun a ↦ Completion.extensionHom_coe f.hom f.isBounded.continuous a

-- Keep this as a rewrite so that simp can cancel the equivalence with its inverse.
lemma completionHomEquiv_apply (g : completionObj A ⟶ B) :
    completionHomEquiv A B g = toCompletion A ≫ g.hom := (rfl)

@[simp↓]
lemma completionHomEquiv_symm_apply_coe (f : A ⟶ B.obj) (a : A) :
    ((completionHomEquiv A B).symm f).hom.hom (a : Completion A) = f.hom a :=
  Completion.extensionHom_coe f.hom f.isBounded.continuous a

lemma completionHomEquiv_naturality (C : BanachCommRingCat.{u}) (g : B ⟶ C)
    (h : completionObj A ⟶ B) :
    completionHomEquiv A C (h ≫ g) = completionHomEquiv A B h ≫ isBanach.ι.map g := by
  simp [completionHomEquiv_apply]

/-- Separated completion as a functor, with the concrete completion as its object part.
The object must reduce so callers can apply the mapped homomorphism to a completed element. -/
@[expose, implicit_reducible] def completion : SeminormedCommRingCat ⥤ BanachCommRingCat :=
  Adjunction.leftAdjointOfEquiv (G := isBanach.ι) completionHomEquiv
    completionHomEquiv_naturality

/-- Separated completion is left adjoint to the inclusion of Banach rings. -/
def completionAdjunction : completion ⊣ isBanach.ι :=
  Adjunction.adjunctionOfEquivLeft (G := isBanach.ι) completionHomEquiv
    completionHomEquiv_naturality

/-- The adjunction uses restriction along the canonical dense map. -/
@[simp]
lemma completionAdjunction_homEquiv :
    completionAdjunction.homEquiv A B = completionHomEquiv A B := by
  unfold completionAdjunction completion Adjunction.adjunctionOfEquivLeft
  rw [Adjunction.mkOfHomEquiv_homEquiv]

/-- The unit of the adjunction is the canonical map to the completion. -/
@[simp]
lemma completionAdjunction_unit_app : completionAdjunction.unit.app A = toCompletion A := by
  rw [← completionAdjunction.homEquiv_id, completionAdjunction_homEquiv]
  exact (completionHomEquiv_apply A (completionObj A) (𝟙 _)).trans (Category.comp_id _)

@[simp]
lemma completion_map_coe {X Y : SeminormedCommRingCat.{u}} (f : X ⟶ Y) (a : X) :
    (completion.map f).hom.hom (a : Completion X) = (f.hom a : Completion Y) := by
  have h := completionAdjunction.unit.naturality f
  simp only [Functor.id_obj, Functor.comp_obj, ObjectProperty.ι_obj, Functor.id_map,
    Functor.comp_map, completionAdjunction_unit_app,
    ObjectProperty.ι_map] at h
  -- The inclusion into the completion is the function underlying coeRingHom.
  simpa only [hom_comp, RingHom.comp_apply, toCompletion_hom]
    using! DFunLike.congr_fun (congrArg Hom.hom h.symm) a

/-- The integers with their usual norm are initial among normalized seminormed rings.
The universe lift and uniqueness argument follow Mathlib's `CommRingCat.isInitial`. -/
def intIsInitial : IsInitial (of (ULift.{u} ℤ) norm_one.le) := by
  refine IsInitial.ofUniqueHom (fun R ↦
    ⟨(Int.castRingHom R).comp ULift.ringEquiv.toRingHom, fun n ↦ ?_⟩) ?_
  · -- The lifted norm and the ring equivalence both project to the underlying integer.
    simpa only [zsmul_one] using! (norm_zsmul_le n.down (1 : R)).trans
      (mul_le_of_le_one_right (norm_nonneg _) R.norm_one_le)
  · intro R f
    apply Hom.ext
    rw [← RingHom.cancel_right (f := (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom)
      (hf := ULift.ringEquiv.symm.surjective)]
    apply RingHom.ext_int

end

end SeminormedCommRingCat

/-- The integers with their usual norm are initial among commutative Banach rings. -/
noncomputable def BanachCommRingCat.intIsInitial :
    IsInitial (BanachCommRingCat.of (ULift.{u} ℤ) norm_one.le) :=
  IsInitial.ofUniqueHom (fun R ↦ ObjectProperty.homMk
    (SeminormedCommRingCat.intIsInitial.to R.obj)) fun _ _ ↦
      ObjectProperty.hom_ext _ (SeminormedCommRingCat.intIsInitial.hom_ext _ _)

end TauCeti
