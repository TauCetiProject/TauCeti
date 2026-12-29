/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Scalars in a monoidal category

A *scalar* in a monoidal category `C` is an endomorphism `a : 𝟙_ C ⟶ 𝟙_ C` of the unit. Whiskering
an object by a scalar is compatible with every morphism to or from the unit: a scalar acting on
the unit factor of `Y ⊗ 𝟙_ C` can be moved past any morphism `Y ⊗ 𝟙_ C ⟶ 𝟙_ C`
(`TauCeti.whiskerLeft_scalar_comp`), and dually a scalar acting on the unit factor of `𝟙_ C ⊗ Y`
can be moved past any morphism `𝟙_ C ⟶ 𝟙_ C ⊗ Y` (`TauCeti.comp_scalar_whiskerRight`). In
particular scalars commute with each other (`TauCeti.scalar_comm`), so the automorphisms of the
unit form a commutative group. With preadditivity, the endomorphisms of the unit form a
commutative ring (`TauCeti.commRingEndTensorUnit`).

A scalar `a` acts on every object `Y` in two ways, from the left as
`(λ_ Y).inv ≫ a ▷ Y ≫ (λ_ Y).hom` and from the right as `(ρ_ Y).inv ≫ Y ◁ a ≫ (ρ_ Y).hom`. The two
actions need not agree in a general monoidal category, but they do in a braided one
(`TauCeti.leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom`). They also agree in an `R`-linear
one, for a commutative semiring `R`, in which every scalar is a multiple of the identity
(`TauCeti.leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom_of_surjective`); by Schur's lemma
(`TauCeti.bijective_algebraMap_end_of_simple`) this holds over an algebraically closed field when
the unit is simple with finite-dimensional endomorphisms.

The action from the right is the monoid homomorphism `TauCeti.scalarRightHom Y` from the
endomorphisms of the unit to those of `Y`. It is natural in `Y`
(`CategoryTheory.End.scalarRightHom_naturality`). On a tensor product it is the action on the
right factor (`CategoryTheory.End.whiskerLeft_scalarRightHom`), and in a braided category also the
action on the left factor (`CategoryTheory.End.scalarRightHom_whiskerRight`). Monoidal functors
preserve it (`CategoryTheory.Functor.map_scalarRightHom`), and induce a homomorphism between the
monoids of endomorphisms of the units (`CategoryTheory.Functor.mapEndTensorUnit`).

`TauCeti.CirclesCommuteAt d X` records agreement of the two actions of a particular scalar `d`
on a particular object `X`. These objects form a replete monoidal full subcategory: agreement
holds at the unit, is preserved by isomorphisms, and is closed under tensor products. Thus a
circle value central on a generating object is central on every interpreted tensor word in that
object, without requiring it to be central on every object of the ambient category. Agreement is
also closed under composition of scalars, so any finite number of such circles can be moved
between the two sides, and it is carried along strong monoidal functors, the image of a scalar
being read through the unit comparisons (`TauCeti.CirclesCommuteAt.map`). For a strong monoidal
functor, centrality of the image scalar at the image object is the equality of the images of the
two actions (`TauCeti.circlesCommuteAt_map_iff`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.2.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A scalar acting on the unit factor of `Y ⊗ 𝟙_ C` can be moved past any morphism to the unit:
`Y ◁ a ≫ e = e ≫ a`. -/
@[reassoc]
theorem whiskerLeft_scalar_comp {Y : C} (a : 𝟙_ C ⟶ 𝟙_ C) (e : Y ⊗ 𝟙_ C ⟶ 𝟙_ C) :
    Y ◁ a ≫ e = e ≫ a := by
  -- On the unit, `a` is conjugate to `𝟙_ C ◁ a` by the right unitor, which commutes with `Y ◁ a`.
  have ha : a = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ a ≫ (ρ_ (𝟙_ C)).hom := by
    rw [← unitors_equal, ← unitors_inv_equal, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  conv_rhs => rw [ha, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]
  simp

/-- A scalar acting on the unit factor of `𝟙_ C ⊗ Y` can be moved past any morphism from the
unit: `e ≫ a ▷ Y = a ≫ e`. -/
@[reassoc]
theorem comp_scalar_whiskerRight {Y : C} (a : 𝟙_ C ⟶ 𝟙_ C) (e : 𝟙_ C ⟶ 𝟙_ C ⊗ Y) :
    e ≫ a ▷ Y = a ≫ e := by
  -- On the unit, `a` is conjugate to `a ▷ 𝟙_ C` by the left unitor, which commutes with `a ▷ Y`.
  have ha : a = (λ_ (𝟙_ C)).inv ≫ a ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
    rw [unitors_equal, unitors_inv_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  conv_rhs => rw [ha, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  simp

/-- A scalar acting on the left of the first tensor factor moves past any morphism
from the unit. No rigidity or pivotal structure is needed. -/
@[reassoc]
theorem comp_leftScalar_whiskerRight {X Z : C} (a : 𝟙_ C ⟶ 𝟙_ C)
    (e : 𝟙_ C ⟶ X ⊗ Z) :
    e ≫ ((λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom) ▷ Z = a ≫ e := by
  calc
    _ = (e ≫ (λ_ (X ⊗ Z)).inv) ≫ a ▷ (X ⊗ Z) ≫ (λ_ (X ⊗ Z)).hom := by monoidal
    _ = _ := by rw [comp_scalar_whiskerRight_assoc]; simp

/-- A scalar acting on the right of the second tensor factor moves past any morphism
to the unit. No rigidity or pivotal structure is needed. -/
@[reassoc]
theorem whiskerLeft_rightScalar_comp {X Z : C} (a : 𝟙_ C ⟶ 𝟙_ C)
    (e : Z ⊗ X ⟶ 𝟙_ C) :
    Z ◁ ((ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom) ≫ e = e ≫ a := by
  calc
    _ = (ρ_ (Z ⊗ X)).inv ≫ (Z ⊗ X) ◁ a ≫ ((ρ_ (Z ⊗ X)).hom ≫ e) := by monoidal
    _ = _ := by rw [whiskerLeft_scalar_comp]; simp

/-- **Scalars commute**: the endomorphisms of the unit form a commutative monoid. -/
theorem scalar_comm (a b : 𝟙_ C ⟶ 𝟙_ C) : a ≫ b = b ≫ a := by
  rw [← cancel_epi (λ_ (𝟙_ C)).hom, ← leftUnitor_naturality_assoc, unitors_equal,
    whiskerLeft_scalar_comp, Category.assoc]

/-- The automorphisms of the unit of a monoidal category form a commutative group, since scalars
commute. -/
instance commGroupAutTensorUnit : CommGroup (Aut (𝟙_ C)) where
  mul_comm a b := Aut.ext (Iso.ext (scalar_comm b.asIso.hom a.asIso.hom))

/-- The central ring of a preadditive monoidal category is commutative by the scalar
commutation theorem. -/
instance commRingEndTensorUnit [Preadditive C] : CommRing (End (𝟙_ C)) where
  mul_comm a b := End.homEquiv.injective (scalar_comm b.asHom a.asHom)

/-- In a braided monoidal category, a scalar acts on every object in the same way from the left
and from the right. -/
theorem leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom [BraidedCategory C]
    (a : 𝟙_ C ⟶ 𝟙_ C) (Y : C) :
    (λ_ Y).inv ≫ a ▷ Y ≫ (λ_ Y).hom = (ρ_ Y).inv ≫ Y ◁ a ≫ (ρ_ Y).hom := by
  -- The braiding `𝟙_ C ⊗ Y ≅ Y ⊗ 𝟙_ C` is natural and identifies the two unitors.
  rw [← braiding_rightUnitor, BraidedCategory.braiding_naturality_left_assoc,
    leftUnitor_inv_braiding_assoc]

/-- The action of the scalars on an object `X` from the right, as a monoid homomorphism: `r` acts as
`X ≅ X ⊗ 𝟙_ C ⟶ X ⊗ 𝟙_ C ≅ X`. In a preadditive category in which tensoring is additive, this is
the component at `X` of `TauCeti.scalarRightRingHom`
(`CategoryTheory.End.scalarRightRingHom_app_eq_scalarRightHom`). -/
def scalarRightHom (X : C) : End (𝟙_ C) →* End X :=
  (ρ_ X).conj.toMonoidHom.comp ((tensorLeft X).mapEnd (𝟙_ C))

theorem scalarRightHom_apply_asHom (X : C) (r : End (𝟙_ C)) :
    (scalarRightHom X r).asHom = (ρ_ X).inv ≫ X ◁ r.asHom ≫ (ρ_ X).hom := by
  rw [scalarRightHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Iso.conj_apply_asHom,
    Functor.mapEnd_apply_asHom, curriedTensor_obj_map]

/-- A scalar acts on the unit as itself. -/
@[simp]
theorem scalarRightHom_tensorUnit : scalarRightHom (𝟙_ C) = MonoidHom.id (End (𝟙_ C)) := by
  ext r
  simp [scalarRightHom_apply_asHom, ← unitors_equal, ← unitors_inv_equal]

end TauCeti

namespace CategoryTheory.End

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of the scalars is natural. -/
@[reassoc]
theorem scalarRightHom_naturality (r : End (𝟙_ C)) {X Y : C} (f : X ⟶ Y) :
    (scalarRightHom X r).asHom ≫ f = f ≫ (scalarRightHom Y r).asHom := by
  simp only [scalarRightHom_apply_asHom, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- A scalar acts on a tensor product through its action on the right factor. -/
@[simp, reassoc]
theorem whiskerLeft_scalarRightHom (r : End (𝟙_ C)) (X Y : C) :
    X ◁ (scalarRightHom Y r).asHom = (scalarRightHom (X ⊗ Y) r).asHom := by
  simp [scalarRightHom_apply_asHom]

/-- In a braided category, a scalar acts on a tensor product through its action on the left
factor. -/
@[simp, reassoc]
theorem scalarRightHom_whiskerRight [BraidedCategory C] (r : End (𝟙_ C)) (X Y : C) :
    (scalarRightHom X r).asHom ▷ Y = (scalarRightHom (X ⊗ Y) r).asHom := by
  rw [← cancel_mono (β_ X Y).hom, BraidedCategory.braiding_naturality_left,
    whiskerLeft_scalarRightHom, scalarRightHom_naturality]

end CategoryTheory.End

/-- A monoidal functor `F` takes the action of a scalar `r` on `X` to the action on `F.obj X` of the
image of `r`, read through the unit comparisons of `F`. -/
theorem CategoryTheory.Functor.map_scalarRightHom {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (r : End (𝟙_ C)) (X : C) :
    F.map (TauCeti.scalarRightHom X r).asHom =
      (TauCeti.scalarRightHom (F.obj X)
        (.of (LaxMonoidal.ε F ≫ F.map r.asHom ≫ OplaxMonoidal.η F))).asHom := by
  simp only [TauCeti.scalarRightHom_apply_asHom, Functor.map_comp,
    Functor.Monoidal.map_rightUnitor_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_rightUnitor, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]

namespace CategoryTheory.Functor

open LaxMonoidal OplaxMonoidal

section Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The homomorphism of the endomorphisms of the unit objects that a monoidal functor induces. -/
def mapEndTensorUnit : End (𝟙_ C) →* End (𝟙_ D) :=
  (Monoidal.εIso F).symm.conj.toMonoidHom.comp (F.mapEnd (𝟙_ C))

/-- The morphism underlying the image of an endomorphism of the unit under `F.mapEndTensorUnit`. -/
@[simp]
theorem mapEndTensorUnit_apply_asHom (e : End (𝟙_ C)) :
    (F.mapEndTensorUnit e).asHom = ε F ≫ F.map e.asHom ≫ η F := by
  simp [mapEndTensorUnit, mapEnd]

/-- The identity functor induces the identity of the endomorphisms of the unit. -/
@[simp]
theorem mapEndTensorUnit_id : (𝟭 C).mapEndTensorUnit = MonoidHom.id (End (𝟙_ C)) := by
  refine MonoidHom.ext fun e ↦ End.ext ?_
  simp

/-- A composite of monoidal functors induces the composite homomorphism. -/
theorem mapEndTensorUnit_comp {E : Type*} [Category* E] [MonoidalCategory E]
    (G : D ⥤ E) [G.Monoidal] :
    (F ⋙ G).mapEndTensorUnit = G.mapEndTensorUnit.comp F.mapEndTensorUnit := by
  refine MonoidHom.ext fun e ↦ End.ext ?_
  simp

end Monoidal

end CategoryTheory.Functor

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If every scalar is a multiple of the identity, that is if the structure map
`R → End (𝟙_ C)` of an `R`-linear monoidal category is surjective, a scalar acts on every object
in the same way from the left and from the right. -/
theorem leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom_of_surjective {R : Type w}
    [CommSemiring R] [Preadditive C] [MonoidalPreadditive C] [Linear R C] [MonoidalLinear R C]
    (h : Function.Surjective (algebraMap R (End (𝟙_ C)))) (a : 𝟙_ C ⟶ 𝟙_ C) (Y : C) :
    (λ_ Y).inv ≫ a ▷ Y ≫ (λ_ Y).hom = (ρ_ Y).inv ≫ Y ◁ a ≫ (ρ_ Y).hom := by
  obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective h a
  simp

/-! ### Centrality at an object -/

/-- A scalar `d` acts in the same way on the right and on the left of `X`. For the value of a
closed circle, this is the condition allowing that circle to be moved past `X`. It is a condition
at `X` alone, not at all objects of the category. -/
def CirclesCommuteAt (d : 𝟙_ C ⟶ 𝟙_ C) (X : C) : Prop :=
  (ρ_ X).inv ≫ X ◁ d ≫ (ρ_ X).hom = (λ_ X).inv ≫ d ▷ X ≫ (λ_ X).hom

/-- The two scalar actions whose agreement defines `CirclesCommuteAt`. -/
theorem circlesCommuteAt_iff (d : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    CirclesCommuteAt d X ↔
      (ρ_ X).inv ≫ X ◁ d ≫ (ρ_ X).hom = (λ_ X).inv ≫ d ▷ X ≫ (λ_ X).hom := Iff.rfl

/-- A scalar central at `X` acting from the left on `Y`, tensored on the left with `X`, is its left
action on `X ⊗ Y`. -/
theorem CirclesCommuteAt.whiskerLeft_leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom
    {d : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : CirclesCommuteAt d X) (Y : C) :
    X ◁ ((λ_ Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom) =
      (λ_ (X ⊗ Y)).inv ≫ d ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by
  rw [circlesCommuteAt_iff] at h
  -- Move the scalar across the middle unit, then through `X`.
  calc
    _ = ((ρ_ X).inv ≫ X ◁ d ≫ (ρ_ X).hom) ▷ Y := by monoidal
    _ = ((λ_ X).inv ≫ d ▷ X ≫ (λ_ X).hom) ▷ Y := congrArg (· ▷ Y) h
    _ = _ := by monoidal

/-- The objects at which a fixed scalar is central form a monoidal full subcategory. In
particular, centrality holds at the unit and propagates from generators to their tensor words
by `CategoryTheory.ObjectProperty.prop_projectObj`. -/
instance circlesCommuteAt_isMonoidal (d : 𝟙_ C ⟶ 𝟙_ C) :
    ObjectProperty.IsMonoidal (CirclesCommuteAt d) where
  prop_unit := by simp [circlesCommuteAt_iff, ← unitors_equal, ← unitors_inv_equal]
  prop_tensor X Y hX hY := by
    rw [circlesCommuteAt_iff] at hY ⊢
    -- Move the scalar from the far right through `Y`, then through `X`.
    calc
      (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ d ≫ (ρ_ (X ⊗ Y)).hom =
          X ◁ ((ρ_ Y).inv ≫ Y ◁ d ≫ (ρ_ Y).hom) := by monoidal
      _ = X ◁ ((λ_ Y).inv ≫ d ▷ Y ≫ (λ_ Y).hom) := congrArg (X ◁ ·) hY
      _ = (λ_ (X ⊗ Y)).inv ≫ d ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom :=
        hX.whiskerLeft_leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom Y

/-- Centrality of a scalar at an object is invariant under isomorphism. The full monoidal
subcategory of central objects is therefore replete. -/
instance circlesCommuteAt_isClosedUnderIsomorphisms (d : 𝟙_ C ⟶ 𝟙_ C) :
    ObjectProperty.IsClosedUnderIsomorphisms (CirclesCommuteAt d) where
  of_iso e h := by
    rw [circlesCommuteAt_iff] at h ⊢
    rw [← cancel_epi e.hom]
    calc
      e.hom ≫ (ρ_ _).inv ≫ _ ◁ d ≫ (ρ_ _).hom =
          ((ρ_ _).inv ≫ _ ◁ d ≫ (ρ_ _).hom) ≫ e.hom := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          rightUnitor_naturality]
        simp
      _ = ((λ_ _).inv ≫ d ▷ _ ≫ (λ_ _).hom) ≫ e.hom := congrArg (· ≫ e.hom) h
      _ = e.hom ≫ (λ_ _).inv ≫ d ▷ _ ≫ (λ_ _).hom := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
        simp

/-- The identity scalar is central at every object. -/
@[simp]
theorem circlesCommuteAt_id (X : C) : CirclesCommuteAt (𝟙 (𝟙_ C)) X := by
  simp [circlesCommuteAt_iff]

/-- Two scalars central at `X` have composite central at `X`. This allows repeated circles to
be moved past the same object. -/
theorem CirclesCommuteAt.comp {d e : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (hd : CirclesCommuteAt d X) (he : CirclesCommuteAt e X) :
    CirclesCommuteAt (d ≫ e) X := by
  rw [circlesCommuteAt_iff] at hd he ⊢
  calc
    (ρ_ X).inv ≫ X ◁ (d ≫ e) ≫ (ρ_ X).hom =
        ((ρ_ X).inv ≫ X ◁ d ≫ (ρ_ X).hom) ≫
          ((ρ_ X).inv ≫ X ◁ e ≫ (ρ_ X).hom) := by simp
    _ = ((λ_ X).inv ≫ d ▷ X ≫ (λ_ X).hom) ≫
          ((λ_ X).inv ≫ e ▷ X ≫ (λ_ X).hom) := by rw [hd, he]
    _ = (λ_ X).inv ≫ (d ≫ e) ▷ X ≫ (λ_ X).hom := by simp

/-- Under a strong monoidal functor, centrality at `F.obj X` of the image of `d`, viewed as a
scalar of the target through the unit comparisons, is equality of the images of the two scalar
actions of `d` on `X`. -/
theorem circlesCommuteAt_map_iff {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] (d : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    CirclesCommuteAt (Functor.LaxMonoidal.ε F ≫ F.map d ≫ Functor.OplaxMonoidal.η F)
        (F.obj X) ↔
      F.map ((ρ_ X).inv ≫ X ◁ d ≫ (ρ_ X).hom) = F.map ((λ_ X).inv ≫ d ▷ X ≫ (λ_ X).hom) := by
  simp only [circlesCommuteAt_iff, Functor.map_comp, Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_leftUnitor, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc]

/-- A strong monoidal functor carries a scalar central at `X` to a scalar central at the image
of `X`: the image of `d`, viewed as a scalar of the target through the unit comparisons. -/
theorem CirclesCommuteAt.map {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] {d : 𝟙_ C ⟶ 𝟙_ C} {X : C} (h : CirclesCommuteAt d X) :
    CirclesCommuteAt (Functor.LaxMonoidal.ε F ≫ F.map d ≫ Functor.OplaxMonoidal.η F)
      (F.obj X) :=
  (circlesCommuteAt_map_iff F d X).2 (congrArg F.map h)

/-- A scalar multiple of the identity of the unit is central at every object of a monoidal
linear category. Thus prescribing a loop value `δ • 𝟙` needs no separate centrality assumption. -/
@[simp]
theorem circlesCommuteAt_smul_id {R : Type*} [Semiring R] [Preadditive C] [Linear R C]
    [MonoidalPreadditive C] [MonoidalLinear R C] (r : R) (X : C) :
    CirclesCommuteAt (r • 𝟙 (𝟙_ C)) X := by
  simp [circlesCommuteAt_iff]

/-- In a braided target, the existing scalar-action identity supplies local centrality. -/
example [BraidedCategory C] (d : 𝟙_ C ⟶ 𝟙_ C) (X : C) : CirclesCommuteAt d X :=
  (leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom d X).symm

end TauCeti
