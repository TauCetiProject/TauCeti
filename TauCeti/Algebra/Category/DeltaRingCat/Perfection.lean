/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import TauCeti.Algebra.Category.DeltaRingCat.Basic
public import TauCeti.RingTheory.DeltaRing.ColimPerfection
public import TauCeti.RingTheory.DeltaRing.Perfection

/-!
# Perfect `δ`-rings are reflective and coreflective

A `δ`-ring is perfect if its Frobenius lift `φ` is bijective. The inclusion of the perfect
`δ`-rings into all `δ`-rings has a left adjoint, `A ↦ colim_φ A`, and a right adjoint,
`A ↦ lim_φ A` (Bhatt and Scholze, Remark 2.27). On hom-sets these are the bijections
`TauCeti.DeltaRing.ColimPerfection.lift` and `TauCeti.DeltaRing.limPerfection.lift`; here they are
shown to be natural, so perfect `δ`-rings form a reflective and coreflective subcategory of
`TauCeti.DeltaRingCat p`.

## Main declarations

* `TauCeti.DeltaRingCat.isPerfect`: the property of being perfect. Its full subcategory is the
  category of perfect `δ`-rings.
* `TauCeti.DeltaRingCat.colimPerfectionFunctor`,
  `TauCeti.DeltaRingCat.colimPerfectionAdjunction`: the left adjoint `A ↦ colim_φ A`.
* `TauCeti.DeltaRingCat.limPerfectionFunctor`,
  `TauCeti.DeltaRingCat.limPerfectionAdjunction`: the right adjoint `A ↦ lim_φ A`.
* `TauCeti.DeltaRingCat.instReflectiveIsPerfectι`,
  `TauCeti.DeltaRingCat.instCoreflectiveIsPerfectι`: the inclusion is reflective and coreflective.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 2.26 and Remark 2.27.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.DeltaRingCat

open DeltaRing RingHom

variable (p : ℕ) [Fact p.Prime]

/-- The property of a `δ`-ring of being perfect: its Frobenius lift is bijective. -/
def isPerfect : ObjectProperty (DeltaRingCat.{u} p) := fun A ↦ IsPerfect p A

variable {p} in
theorem isPerfect_iff {A : DeltaRingCat.{u} p} : isPerfect p A ↔ IsPerfect p A :=
  (Iff.rfl)

/-! ### The left adjoint -/

-- Exposed because the statements below need `((colimPerfectionFunctor p).obj A).obj` to unfold to
-- `of (ColimPerfection p A)`.
/-- The functor `A ↦ colim_φ A` from `δ`-rings to perfect `δ`-rings. -/
@[expose, simps! obj_obj]
def colimPerfectionFunctor : DeltaRingCat.{u} p ⥤ (isPerfect.{u} p).FullSubcategory where
  obj A := ⟨of (ColimPerfection p A), isPerfect_iff.2 (ColimPerfection.isPerfect p A)⟩
  map f := ObjectProperty.homMk <|
    ofHom (ColimPerfection.map _ (Hom.isDeltaMap f))
      (ColimPerfection.isDeltaMap_map _ (Hom.isDeltaMap f))
  map_id A := by
    ext1; ext1
    exact ColimPerfection.map_id p A
  map_comp f g := by
    ext1; ext1
    exact ColimPerfection.map_comp _ _ _ _

/-- `colim_φ` acts on morphisms stagewise. -/
@[simp]
theorem hom_colimPerfectionFunctor_map {A B : DeltaRingCat.{u} p} (f : A ⟶ B) :
    Hom.hom ((colimPerfectionFunctor p).map f).hom =
      ColimPerfection.map (Hom.hom f) (Hom.isDeltaMap f) :=
  rfl

variable {p} in
/-- The canonical map `A → colim_φ A` as a morphism of `δ`-rings. -/
private def toColimPerfection (A : DeltaRingCat.{u} p) :
    A ⟶ ((colimPerfectionFunctor p).obj A).obj :=
  ofHom (IterateColimit.of (frobenius p A)) (ColimPerfection.isDeltaMap_of p A)

variable {p} in
/-- The canonical map is natural. The proof unfolds `(colimPerfectionFunctor p).obj` to
`ColimPerfection`, and composition in `DeltaRingCat p` to composition of ring homomorphisms. -/
private theorem toColimPerfection_naturality {A B : DeltaRingCat.{u} p} (f : A ⟶ B) :
    toColimPerfection A ≫ ((colimPerfectionFunctor p).map f).hom = f ≫ toColimPerfection B :=
  hom_ext <| RingHom.ext fun x ↦ ColimPerfection.map_of (Hom.hom f) (Hom.isDeltaMap f) x

variable {p} in
/-- The bijection `TauCeti.DeltaRing.ColimPerfection.lift` on morphisms of `DeltaRingCat p`. -/
private def colimPerfectionHomEquiv (A : DeltaRingCat.{u} p)
    (P : (isPerfect.{u} p).FullSubcategory) :
    ((colimPerfectionFunctor p).obj A ⟶ P) ≃ (A ⟶ P.obj) :=
  (InducedCategory.homEquiv.trans ConcreteCategory.homEquiv).trans <|
    (ColimPerfection.lift p A (isPerfect_iff.1 P.property)).symm.trans
      (ConcreteCategory.homEquiv (X := A) (Y := P.obj)).symm

variable {p} in
/-- The bijection is composition with the canonical map. The proof unfolds
`colimPerfectionHomEquiv` to the inverse of `TauCeti.DeltaRing.ColimPerfection.lift`. -/
private theorem colimPerfectionHomEquiv_apply {A : DeltaRingCat.{u} p}
    {P : (isPerfect.{u} p).FullSubcategory} (f : (colimPerfectionFunctor p).obj A ⟶ P) :
    colimPerfectionHomEquiv A P f = toColimPerfection A ≫ f.hom :=
  hom_ext <| RingHom.ext fun x ↦
    ColimPerfection.lift_symm_apply (isPerfect_iff.1 P.property) (ConcreteCategory.hom f.hom) x

/-- **`A ↦ colim_φ A` is left adjoint to the inclusion of perfect `δ`-rings into `δ`-rings**
(Bhatt and Scholze, Remark 2.27). -/
def colimPerfectionAdjunction : colimPerfectionFunctor.{u} p ⊣ (isPerfect p).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := colimPerfectionHomEquiv
      homEquiv_naturality_left_symm f g := by
        rw [Equiv.symm_apply_eq, colimPerfectionHomEquiv_apply,
          ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, toColimPerfection_naturality,
          Category.assoc, ← colimPerfectionHomEquiv_apply, Equiv.apply_symm_apply]
      homEquiv_naturality_right f g := by
        rw [colimPerfectionHomEquiv_apply, colimPerfectionHomEquiv_apply,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.ι_map, Category.assoc] }

/-- The unit of the adjunction is the canonical map `A → colim_φ A`. -/
@[simp]
theorem hom_colimPerfectionAdjunction_unit_app (A : DeltaRingCat.{u} p) :
    Hom.hom ((colimPerfectionAdjunction p).unit.app A) = IterateColimit.of (frobenius p A) := by
  have h : (colimPerfectionAdjunction p).unit.app A = toColimPerfection A := by
    rw [← Adjunction.homEquiv_id, colimPerfectionAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
      colimPerfectionHomEquiv_apply, ObjectProperty.FullSubcategory.id_hom, Category.comp_id]
  rw [h]
  exact hom_ofHom _ (ColimPerfection.isDeltaMap_of p A)

/-- Perfect `δ`-rings are a reflective subcategory of `δ`-rings, with reflector `colim_φ`. -/
instance instReflectiveIsPerfectι : Reflective (isPerfect.{u} p).ι where
  L := colimPerfectionFunctor p
  adj := colimPerfectionAdjunction p

/-! ### The right adjoint -/

-- Exposed because the statements below need `((limPerfectionFunctor p).obj A).obj` to unfold to
-- `of (limPerfection p A)`.
/-- The functor `A ↦ lim_φ A` from `δ`-rings to perfect `δ`-rings. On morphisms it is
coefficientwise (`TauCeti.DeltaRing.limPerfection.map`). -/
@[expose, simps! obj_obj]
def limPerfectionFunctor : DeltaRingCat.{u} p ⥤ (isPerfect.{u} p).FullSubcategory where
  obj A := ⟨of (limPerfection p A), isPerfect_iff.2 (limPerfection.isPerfect p A)⟩
  map {A B} f := ObjectProperty.homMk <|
    ofHom (limPerfection.map _ (Hom.isDeltaMap f))
      (limPerfection.isDeltaMap_map _ (Hom.isDeltaMap f))
  map_id A := by
    ext1; ext1
    exact limPerfection.map_id p A
  map_comp f g := by
    ext1; ext1
    exact limPerfection.map_comp _ _ _ _

/-- `lim_φ` acts on morphisms coefficientwise. -/
@[simp]
theorem hom_limPerfectionFunctor_map {A B : DeltaRingCat.{u} p} (f : A ⟶ B) :
    Hom.hom ((limPerfectionFunctor p).map f).hom =
      limPerfection.map (Hom.hom f) (Hom.isDeltaMap f) :=
  rfl

variable {p} in
/-- The zeroth coefficient `lim_φ A → A` as a morphism of `δ`-rings. -/
private def ofLimPerfection (A : DeltaRingCat.{u} p) :
    ((limPerfectionFunctor p).obj A).obj ⟶ A :=
  ofHom (limPerfection.coeff p A 0) (limPerfection.isDeltaMap_coeff p A 0)

variable {p} in
/-- The zeroth coefficient is natural. The proof unfolds `(limPerfectionFunctor p).obj` to
`limPerfection`, and composition in `DeltaRingCat p` to composition of ring homomorphisms. -/
private theorem ofLimPerfection_naturality {A B : DeltaRingCat.{u} p} (f : A ⟶ B) :
    ((limPerfectionFunctor p).map f).hom ≫ ofLimPerfection B = ofLimPerfection A ≫ f :=
  hom_ext <| RingHom.ext fun a ↦ limPerfection.coeff_map (Hom.hom f) (Hom.isDeltaMap f) 0 a

variable {p} in
/-- The bijection `TauCeti.DeltaRing.limPerfection.lift` on morphisms of `DeltaRingCat p`. -/
private def limPerfectionHomEquiv (P : (isPerfect.{u} p).FullSubcategory)
    (A : DeltaRingCat.{u} p) :
    (P.obj ⟶ A) ≃ (P ⟶ (limPerfectionFunctor p).obj A) :=
  (ConcreteCategory.homEquiv.trans (limPerfection.lift p A (isPerfect_iff.1 P.property))).trans
    (InducedCategory.homEquiv.trans ConcreteCategory.homEquiv).symm

variable {p} in
/-- The inverse of the bijection is composition with the zeroth coefficient. The proof unfolds
`limPerfectionHomEquiv` to `TauCeti.DeltaRing.limPerfection.lift`. -/
private theorem limPerfectionHomEquiv_symm_apply {P : (isPerfect.{u} p).FullSubcategory}
    {A : DeltaRingCat.{u} p} (f : P ⟶ (limPerfectionFunctor p).obj A) :
    (limPerfectionHomEquiv P A).symm f = f.hom ≫ ofLimPerfection A :=
  hom_ext <| RingHom.ext fun x ↦
    limPerfection.lift_symm_apply (isPerfect_iff.1 P.property) (ConcreteCategory.hom f.hom) x

/-- **`A ↦ lim_φ A` is right adjoint to the inclusion of perfect `δ`-rings into `δ`-rings**
(Bhatt and Scholze, Remark 2.27). -/
def limPerfectionAdjunction : (isPerfect p).ι ⊣ limPerfectionFunctor.{u} p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := limPerfectionHomEquiv
      homEquiv_naturality_left_symm f g := by
        rw [limPerfectionHomEquiv_symm_apply, limPerfectionHomEquiv_symm_apply,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.ι_map, Category.assoc]
      homEquiv_naturality_right f g := by
        rw [← Equiv.eq_symm_apply, limPerfectionHomEquiv_symm_apply,
          ObjectProperty.FullSubcategory.comp_hom, Category.assoc, ofLimPerfection_naturality,
          ← Category.assoc, ← limPerfectionHomEquiv_symm_apply, Equiv.symm_apply_apply] }

/-- The counit of the adjunction is the zeroth coefficient `lim_φ A → A`. -/
@[simp]
theorem hom_limPerfectionAdjunction_counit_app (A : DeltaRingCat.{u} p) :
    Hom.hom ((limPerfectionAdjunction p).counit.app A) = limPerfection.coeff p A 0 := by
  have h : (limPerfectionAdjunction p).counit.app A = ofLimPerfection A := by
    rw [← Adjunction.homEquiv_symm_id, limPerfectionAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
      limPerfectionHomEquiv_symm_apply, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  rw [h]
  exact hom_ofHom _ (limPerfection.isDeltaMap_coeff p A 0)

/-- Perfect `δ`-rings are a coreflective subcategory of `δ`-rings, with coreflector `lim_φ`. -/
instance instCoreflectiveIsPerfectι : Coreflective (isPerfect.{u} p).ι where
  R := limPerfectionFunctor p
  adj := limPerfectionAdjunction p

end TauCeti.DeltaRingCat
