/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.Analysis.Normed.Ring.Completion
public import TauCeti.Analysis.Normed.Ring.IsBounded

/-!
# Contractive maps and separated completion of commutative rings

A seminorm is part of the object in `TauCeti.SeminormedCommRingCat₁`. We impose the weak unit
bound so that the zero ring is allowed and the integers with their usual norm are initial.
The full subcategory `TauCeti.BanachCommRingCat₁` consists of the separated complete objects.

The adjunction `TauCeti.SeminormedCommRingCat₁.completionAdjunction` allows one to construct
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
structure SeminormedCommRingCat₁ where
  /-- Bundle a seminormed commutative ring satisfying the unit bound. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [str : SeminormedCommRing carrier]
  /-- The normalization allows the seminorm to vanish identically. -/
  norm_one_le : ‖(1 : carrier)‖ ≤ 1

attribute [instance] SeminormedCommRingCat₁.str

namespace SeminormedCommRingCat₁

instance : CoeSort SeminormedCommRingCat₁ Type* := ⟨carrier⟩

/-- A contractive unital ring map. -/
@[ext]
structure Hom (A B : SeminormedCommRingCat₁.{u}) where
  /-- The underlying ring homomorphism. -/
  hom : A →+* B
  /-- The seminorm does not increase. -/
  norm_le : ∀ a, ‖hom a‖ ≤ ‖a‖

instance : LargeCategory.{u} SeminormedCommRingCat₁ where
  Hom := Hom
  id A := ⟨RingHom.id A, fun _ ↦ le_rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun a ↦ (g.norm_le _).trans (f.norm_le a)⟩

variable {A B C : SeminormedCommRingCat₁.{u}}

instance instFunLike (A B : SeminormedCommRingCat₁) :
    FunLike {f : A →+* B // ∀ a, ‖f a‖ ≤ ‖a‖} A B where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext (RingHom.coe_inj h)

instance : ConcreteCategory SeminormedCommRingCat₁
    (fun A B ↦ {f : A →+* B // ∀ a, ‖f a‖ ≤ ‖a‖}) where
  hom f := ⟨f.hom, f.norm_le⟩
  ofHom f := ⟨f.val, f.property⟩

/-- Bundle a contractive ring homomorphism as a morphism. -/
abbrev mkHom (f : A →+* B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) : A ⟶ B :=
  ConcreteCategory.ofHom ⟨f, hf⟩

@[simp]
lemma hom_apply (f : A ⟶ B) (a : A) : f a = f.hom a := rfl

-- Simplify before ConcreteCategory.hom_ofHom exposes the subtype constructor.
@[simp↓]
lemma mkHom_apply (f : A →+* B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) (a : A) :
    mkHom f hf a = f a := rfl

@[simp]
lemma hom_mkHom (f : A →+* B) (hf : ∀ a, ‖f a‖ ≤ ‖a‖) : (mkHom f hf).hom = f := rfl

@[simp]
lemma mkHom_hom (f : A ⟶ B) : mkHom f.hom f.norm_le = f := rfl

@[ext]
lemma ext {f g : A ⟶ B} (h : ∀ a, f.hom a = g.hom a) : f = g :=
  Hom.ext (RingHom.ext h)

@[simp]
lemma hom_id (A : SeminormedCommRingCat₁) : (𝟙 A : A ⟶ A).hom = RingHom.id A := rfl

@[simp]
lemma hom_comp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Contractive morphisms are bounded, so they act on the Berkovich spectrum. -/
lemma Hom.isBounded (f : Hom A B) : f.hom.IsBounded :=
  RingHom.isBounded_of_norm_le f.norm_le

/-- The full subcategory condition for Banach rings. -/
abbrev isBanach : ObjectProperty SeminormedCommRingCat₁ :=
  fun A ↦ T0Space A ∧ CompleteSpace A

end SeminormedCommRingCat₁

/-- The category of separated complete commutative seminormed rings with contractive maps. -/
abbrev BanachCommRingCat₁ := SeminormedCommRingCat₁.isBanach.FullSubcategory

namespace BanachCommRingCat₁
@[simp]
lemma hom_apply {X Y : BanachCommRingCat₁} (f : X ⟶ Y) (a : X.obj) :
    f a = f.hom.hom a := rfl

/-- Separation promotes the specified seminorm to a norm without changing the uniformity. -/
instance (B : BanachCommRingCat₁) : NormedCommRing B.obj :=
  letI : T0Space B.obj := B.property.1
  { B.obj.str, MetricSpace.ofT0PseudoMetricSpace B.obj with }

instance (B : BanachCommRingCat₁) : CompleteSpace B.obj := B.property.2

/-- Bundle a complete normed commutative ring with unit of norm at most one. -/
abbrev of (R : Type u) [NormedCommRing R] [CompleteSpace R] (h : ‖(1 : R)‖ ≤ 1) :
    BanachCommRingCat₁ :=
  ⟨.of R h, inferInstance, inferInstance⟩

end BanachCommRingCat₁

namespace SeminormedCommRingCat₁

noncomputable section

/-- Separated completion with the original seminorm on the dense image. -/
abbrev completionObj (A : SeminormedCommRingCat₁) : BanachCommRingCat₁ :=
  .of (Completion A) (by rw [← Completion.coe_one, Completion.norm_coe]; exact A.norm_one_le)

/-- The canonical contractive homomorphism to separated completion. -/
def toCompletion (A : SeminormedCommRingCat₁) : A ⟶ (completionObj A).obj :=
  ⟨Completion.coeRingHom, fun a ↦ (Completion.norm_coe a).le⟩

@[simp]
lemma toCompletion_hom (A : SeminormedCommRingCat₁) :
    (toCompletion A).hom = Completion.coeRingHom := (rfl)

variable (A : SeminormedCommRingCat₁.{u}) (B : BanachCommRingCat₁.{u})

/-- Contractive homomorphisms to a Banach ring extend uniquely to separated completion. -/
def completionHomEquiv : (completionObj A ⟶ B) ≃ (A ⟶ B.obj) where
  toFun g := toCompletion A ≫ g.hom
  invFun f := ObjectProperty.homMk
    (mkHom (Completion.extensionHom f.hom f.isBounded.continuous)
      (Completion.norm_extensionHom_le f.norm_le))
  left_inv g := by
    apply ObjectProperty.hom_ext
    apply Hom.ext
    -- Restriction along toCompletion composes the underlying function with the coercion.
    exact RingHom.coe_inj (Completion.extension_comp_coe
      (uniformContinuous_addMonoidHom_of_continuous g.hom.isBounded.continuous))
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

lemma completionHomEquiv_naturality (C : BanachCommRingCat₁.{u}) (g : B ⟶ C)
    (h : completionObj A ⟶ B) :
    completionHomEquiv A C (h ≫ g) = completionHomEquiv A B h ≫ isBanach.ι.map g := by
  simp [completionHomEquiv_apply]

/-- Separated completion as a functor, with the concrete completion as its object part.
The object must reduce so callers can apply the mapped homomorphism to a completed element. -/
@[expose, implicit_reducible] def completionFunctor : SeminormedCommRingCat₁ ⥤ BanachCommRingCat₁ :=
  Adjunction.leftAdjointOfEquiv (G := isBanach.ι) completionHomEquiv
    completionHomEquiv_naturality

/-- Separated completion is left adjoint to the inclusion of Banach rings. -/
def completionAdjunction : completionFunctor ⊣ isBanach.ι :=
  Adjunction.adjunctionOfEquivLeft (G := isBanach.ι) completionHomEquiv
    completionHomEquiv_naturality

instance : completionFunctor.IsLeftAdjoint := completionAdjunction.isLeftAdjoint

instance : isBanach.ι.IsRightAdjoint := completionAdjunction.isRightAdjoint

/-- The unit of the adjunction is the canonical map to the completion. -/
@[simp]
lemma completionAdjunction_unit_app : completionAdjunction.unit.app A = toCompletion A := by
  rw [completionAdjunction, Adjunction.adjunctionOfEquivLeft_unit_app]
  exact (completionHomEquiv_apply A (completionObj A) (𝟙 _)).trans (Category.comp_id _)

/-- The adjunction uses restriction along the canonical dense map. -/
@[simp]
lemma completionAdjunction_homEquiv :
    completionAdjunction.homEquiv A B = completionHomEquiv A B := by
  apply Equiv.ext
  intro g
  rw [Adjunction.homEquiv_unit, completionAdjunction_unit_app, completionHomEquiv_apply]
  rfl

/-- The counit recovers each element of the Banach ring on the dense image. -/
@[simp↓]
lemma completionAdjunction_counit_app_coe (b : B.obj) :
    (completionAdjunction.counit.app B).hom.hom (b : Completion B.obj) = b := by
  rw [completionAdjunction, Adjunction.adjunctionOfEquivLeft_counit_app]
  exact completionHomEquiv_symm_apply_coe B.obj B (𝟙 _) b

@[simp]
lemma completionFunctor_map_coe {X Y : SeminormedCommRingCat₁.{u}} (f : X ⟶ Y) (a : X) :
    (completionFunctor.map f).hom.hom (a : Completion X) = (f.hom a : Completion Y) :=
  -- The left adjoint extends f followed by the dense inclusion, as does mapRingHom.
  Completion.mapRingHom_coe f.isBounded.continuous a

/-- The integers with their usual norm are initial among normalized seminormed rings.
The universe lift and uniqueness argument follow Mathlib's `CommRingCat.isInitial`. -/
def isInitial : IsInitial (of (ULift.{u} ℤ) norm_one.le) := by
  refine IsInitial.ofUniqueHom (fun R ↦
    ⟨(Int.castRingHom R).comp ULift.ringEquiv.toRingHom, fun n ↦ ?_⟩) ?_
  · -- The lifted norm and the ring equivalence both project to the underlying integer.
    simpa only [zsmul_one] using! (norm_zsmul_le n.down (1 : R)).trans
      (mul_le_of_le_one_right (norm_nonneg _) R.norm_one_le)
  · intro R f
    apply Hom.ext
    exact congrArg CommRingCat.Hom.hom
      (CommRingCat.isInitial.hom_ext (CommRingCat.ofHom _) (CommRingCat.ofHom _))

end

end SeminormedCommRingCat₁

/-- The integers with their usual norm are initial among commutative Banach rings. -/
noncomputable def BanachCommRingCat₁.isInitial :
    IsInitial (BanachCommRingCat₁.of (ULift.{u} ℤ) norm_one.le) :=
  IsInitial.isInitialOfObj SeminormedCommRingCat₁.isBanach.ι _ SeminormedCommRingCat₁.isInitial

end TauCeti
