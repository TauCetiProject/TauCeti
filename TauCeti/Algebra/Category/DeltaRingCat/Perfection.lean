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
@[expose]
def isPerfect : ObjectProperty (DeltaRingCat.{u} p) := fun A ↦ IsPerfect p A

variable {p} in
theorem isPerfect_iff {A : DeltaRingCat.{u} p} : isPerfect p A ↔ IsPerfect p A :=
  Iff.rfl

/-! ### The left adjoint -/

/-- The functor `A ↦ colim_φ A` from `δ`-rings to perfect `δ`-rings. -/
@[expose, simps! obj_obj]
def colimPerfectionFunctor : DeltaRingCat.{u} p ⥤ (isPerfect.{u} p).FullSubcategory where
  obj A := ⟨of (ColimPerfection p A), ColimPerfection.isPerfect p A⟩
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

/-- **`A ↦ colim_φ A` is left adjoint to the inclusion of perfect `δ`-rings into `δ`-rings**
(Bhatt and Scholze, Remark 2.27). -/
def colimPerfectionAdjunction : colimPerfectionFunctor.{u} p ⊣ (isPerfect p).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv A P :=
        { toFun f := ConcreteCategory.ofHom (C := DeltaRingCat p)
            ((ColimPerfection.lift p A P.property).symm (ConcreteCategory.hom f.hom))
          invFun g := ObjectProperty.homMk <| ConcreteCategory.ofHom (C := DeltaRingCat p)
            (ColimPerfection.lift p A P.property (ConcreteCategory.hom g))
          left_inv f := by
            ext1; ext1
            exact congr(($((ColimPerfection.lift p A P.property).apply_symm_apply
              (ConcreteCategory.hom f.hom))).val)
          right_inv g := by
            ext1
            exact congr(($((ColimPerfection.lift p A P.property).symm_apply_apply
              (ConcreteCategory.hom g))).val) }
      homEquiv_naturality_left_symm {A A' P} f g := by
        ext1; ext1
        refine IterateColimit.hom_ext fun n ↦ RingHom.ext fun x ↦ ?_
        -- both sides send `mk n x` to `φ⁻ⁿ (g (f x))`
        refine (ColimPerfection.lift_apply_mk P.property _ n x).trans ?_
        exact ((congrArg _ (ColimPerfection.map_mk _ (Hom.isDeltaMap f) n x)).trans
          (ColimPerfection.lift_apply_mk P.property _ n _)).symm
      homEquiv_naturality_right {A P P'} f g := by
        ext1
        -- both sides send `x` to `g (f (of x))`
        exact RingHom.ext fun x ↦ (ColimPerfection.lift_symm_apply P'.property _ x).trans
          (congrArg (Hom.hom g.hom) (ColimPerfection.lift_symm_apply P.property _ x)).symm }

/-- The unit of the adjunction is the canonical map `A → colim_φ A`. -/
@[simp]
theorem hom_colimPerfectionAdjunction_unit_app (A : DeltaRingCat.{u} p) :
    Hom.hom ((colimPerfectionAdjunction p).unit.app A) = IterateColimit.of (frobenius p A) :=
  RingHom.ext fun x ↦ ColimPerfection.lift_symm_apply (ColimPerfection.isPerfect p A) _ x

/-- Perfect `δ`-rings are a reflective subcategory of `δ`-rings, with reflector `colim_φ`. -/
instance instReflectiveIsPerfectι : Reflective (isPerfect.{u} p).ι where
  L := colimPerfectionFunctor p
  adj := colimPerfectionAdjunction p

/-! ### The right adjoint -/

/-- The functor `A ↦ lim_φ A` from `δ`-rings to perfect `δ`-rings. On morphisms it is
coefficientwise (`TauCeti.DeltaRing.limPerfection.map`). -/
@[expose, simps! obj_obj]
def limPerfectionFunctor : DeltaRingCat.{u} p ⥤ (isPerfect.{u} p).FullSubcategory where
  obj A := ⟨of (limPerfection p A), limPerfection.isPerfect p A⟩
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

/-- **`A ↦ lim_φ A` is right adjoint to the inclusion of perfect `δ`-rings into `δ`-rings**
(Bhatt and Scholze, Remark 2.27). -/
def limPerfectionAdjunction : (isPerfect p).ι ⊣ limPerfectionFunctor.{u} p :=
  Adjunction.mkOfHomEquiv
    { homEquiv P A :=
        { toFun g := ObjectProperty.homMk <| ConcreteCategory.ofHom (C := DeltaRingCat p)
            (limPerfection.lift p A P.property (ConcreteCategory.hom g))
          invFun f := ConcreteCategory.ofHom (C := DeltaRingCat p)
            ((limPerfection.lift p A P.property).symm (ConcreteCategory.hom f.hom))
          left_inv g := by
            ext1
            exact congr(($((limPerfection.lift p A P.property).symm_apply_apply
              (ConcreteCategory.hom g))).val)
          right_inv f := by
            ext1; ext1
            exact congr(($((limPerfection.lift p A P.property).apply_symm_apply
              (ConcreteCategory.hom f.hom))).val) }
      homEquiv_naturality_left_symm {P P' A} f g := by
        ext1
        -- both sides send `x` to the zeroth coefficient of `g (f x)`
        exact RingHom.ext fun x ↦ (limPerfection.lift_symm_apply P.property _ x).trans
          (limPerfection.lift_symm_apply P'.property _ _).symm
      homEquiv_naturality_right {P A B} f g := by
        ext1; ext1
        refine RingHom.ext fun x ↦ limPerfection.ext fun n ↦ ?_
        refine (limPerfection.coeff_lift P.property _ n x).trans ?_
        refine Eq.trans ?_ (limPerfection.coeff_map _ (Hom.isDeltaMap g) n _).symm
        exact congrArg (Hom.hom g) (limPerfection.coeff_lift P.property _ n x).symm }

/-- The counit of the adjunction is the zeroth coefficient `lim_φ A → A`. -/
@[simp]
theorem hom_limPerfectionAdjunction_counit_app (A : DeltaRingCat.{u} p) :
    Hom.hom ((limPerfectionAdjunction p).counit.app A) = limPerfection.coeff p A 0 :=
  RingHom.ext fun x ↦ limPerfection.lift_symm_apply (limPerfection.isPerfect p A) _ x

/-- Perfect `δ`-rings are a coreflective subcategory of `δ`-rings, with coreflector `lim_φ`. -/
instance instCoreflectiveIsPerfectι : Coreflective (isPerfect.{u} p).ι where
  R := limPerfectionFunctor p
  adj := limPerfectionAdjunction p

end TauCeti.DeltaRingCat
