/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.LocallyInduced.FromFunctor
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor

/-!
# Locally full semistrict monoidal restrictions

Select objects and 1-morphisms in a Gray monoid, closed under identities,
composition, the tensor unit, object tensor and both partial tensors. The locally
induced bicategory retains every ambient 2-morphism between selected 1-morphisms.
In particular, the tensorator and its inverse require no additional selection.

The underlying bicategory and its strict, locally fully faithful inclusion use
`CategoryTheory.Functor.toBicategoryInductionData`. Object and arrow predicates
may both be proper; no braiding or condition on 2-morphisms is imposed.

## References

* J. Baez, M. Neuchl, Higher-Dimensional Algebra I, §2.1, Lemmas 3–4.
* E. Riehl, Category Theory in Context, Definition 1.5.7 and Remark 1.5.8.
-/

public section

universe w v u

namespace TauCeti.SemistrictMonoidal.LocallyFull

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B]

/-- Object and arrow predicates closed under the operations of a Gray monoid.
There is deliberately no predicate on 2-morphisms. -/
structure Selection (B : Type u) [Bicategory.{w, v} B] [SemistrictMonoidal B] where
  /-- The selected ambient objects. -/
  object : B → Prop
  /-- The selected ambient arrows at any endpoints. -/
  arrow : ∀ {a b : B}, (a ⟶ b) → Prop
  /-- Selected objects have selected identity arrows. -/
  identity : ∀ {a}, object a → arrow (𝟙 a)
  /-- Selected arrows are closed under composition. -/
  composition : ∀ {a b c : B} {f : a ⟶ b} {g : b ⟶ c},
    arrow f → arrow g → arrow (f ≫ g)
  /-- The tensor unit is selected. -/
  unit : object tensorUnit
  /-- Selected objects are closed under tensor. -/
  tensor : ∀ {a b : B}, object a → object b → object (a ⊠ b)
  /-- Left tensoring preserves selected arrows. -/
  left : ∀ {a b c : B} {g : b ⟶ c}, object a → arrow g → arrow (tensorLeftMap a g)
  /-- Right tensoring preserves selected arrows. -/
  right : ∀ {a b c : B} {f : a ⟶ b}, arrow f → object c → arrow (tensorRightMap f c)

/-- Selected objects for the ordinary category of selected arrows. -/
@[ext]
structure SelectedObject (S : Selection B) where
  /-- The ambient object. -/
  value : B
  /-- Its membership in the selection. -/
  member : S.object value

variable (S : Selection B)

instance : Category.{v} (SelectedObject S) where
  Hom a b := {f : a.value ⟶ b.value // S.arrow f}
  id a := ⟨𝟙 a.value, S.identity a.member⟩
  comp f g := ⟨f.val ≫ g.val, S.composition f.property g.property⟩
  id_comp f := Subtype.ext (Strict.id_comp f.val)
  comp_id f := Subtype.ext (Strict.comp_id f.val)
  assoc f g h := Subtype.ext (Strict.assoc f.val g.val h.val)

/-- The ordinary inclusion of selected objects and arrows. -/
@[expose]
def inclusion : SelectedObject S ⥤ B where
  obj a := a.value
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The locally induced bicategory, with all ambient parallel 2-morphisms. -/
abbrev Obj := (inclusion S).toBicategoryInductionData.Obj

/-- The underlying strict, locally fully faithful inclusion. -/
abbrev strictInclusion := (inclusion S).inducedBicategoryStrictPseudofunctor

/-- Tensor of selected objects. -/
@[expose]
def restrictedTensor (a b : Obj S) : Obj S :=
  ⟨a.obj.value ⊠ b.obj.value, S.tensor a.obj.member b.obj.member⟩

/-- The selected tensor unit. -/
@[expose]
def restrictedUnit : Obj S := ⟨tensorUnit, S.unit⟩

/-- Left tensoring of a selected arrow. -/
@[expose]
def restrictLeft (a : Obj S) {b c : Obj S} (g : b ⟶ c) :
    restrictedTensor S a b ⟶ restrictedTensor S a c :=
  ⟨tensorLeftMap a.obj.value g.val, S.left a.obj.member g.property⟩

/-- Right tensoring of a selected arrow. -/
@[expose]
def restrictRight {a b : Obj S} (f : a ⟶ b) (c : Obj S) :
    restrictedTensor S a c ⟶ restrictedTensor S b c :=
  ⟨tensorRightMap f.val c.obj.value, S.right f.property c.obj.member⟩

/-- Left tensoring of any ambient 2-morphism at selected endpoints. -/
@[expose]
def restrictLeft₂ (a : Obj S) {b c : Obj S} {g h : b ⟶ c} (η : g ⟶ h) :
    restrictLeft S a g ⟶ restrictLeft S a h :=
  InducedCategory.homMk (tensorLeftMap₂ a.obj.value η.hom)

/-- Right tensoring of any ambient 2-morphism at selected endpoints. -/
@[expose]
def restrictRight₂ {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) (c : Obj S) :
    restrictRight S f c ⟶ restrictRight S g c :=
  InducedCategory.homMk (tensorRightMap₂ η.hom c.obj.value)

/-- The ambient exchange, including its inverse, at selected endpoints. -/
@[expose]
def restrictedTensorator {a b c d : Obj S} (f : a ⟶ b) (g : c ⟶ d) :
    restrictLeft S a g ≫ restrictRight S f d ≅ restrictRight S f c ≫ restrictLeft S b g :=
  InducedCategory.isoMk (tensorator f.val g.val)

private theorem cell_whiskerLeft {a b c : Obj S} (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) : (f ◁ η).hom = f.val ◁ η.hom := by
  rw [BicategoryInductionData.whiskerLeft_hom]
  change 𝟙 _ ≫ f.val ◁ η.hom ≫ 𝟙 _ = f.val ◁ η.hom
  simp only [Category.id_comp, Category.comp_id]

private theorem cell_whiskerRight {a b c : Obj S} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) : (η ▷ h).hom = η.hom ▷ h.val := by
  rw [BicategoryInductionData.whiskerRight_hom]
  change 𝟙 _ ≫ η.hom ▷ h.val ≫ 𝟙 _ = η.hom ▷ h.val
  simp only [Category.id_comp, Category.comp_id]

private theorem reflectArrowHEq {a b c d : Obj S} (ea : a = c) (eb : b = d)
    (f : a ⟶ b) (g : c ⟶ d) (hf : f.val ≍ g.val) : f ≍ g := by
  cases ea
  cases eb
  exact heq_of_eq (Subtype.ext (eq_of_heq hf))

private theorem reflectCellHEq {a b c d : Obj S} (ea : a = c) (eb : b = d)
    {f g : a ⟶ b} {h i : c ⟶ d} (hf : f ≍ h) (hg : g ≍ i)
    (α : f ⟶ g) (β : h ⟶ i) (hh : α.hom ≍ β.hom) : α ≍ β := by
  cases ea
  cases eb
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact heq_of_eq (InducedCategory.hom_ext (eq_of_heq hh))

private theorem restrictedTensor_assoc (a b c : Obj S) :
    restrictedTensor S (restrictedTensor S a b) c =
      restrictedTensor S a (restrictedTensor S b c) := by
  apply BicategoryInductionData.Obj.ext
  exact SelectedObject.ext (tensorObj_assoc a.obj.value b.obj.value c.obj.value)

private theorem restrictedUnit_left (a : Obj S) :
    restrictedTensor S (restrictedUnit S) a = a := by
  apply BicategoryInductionData.Obj.ext
  exact SelectedObject.ext (tensorUnit_tensorObj a.obj.value)

private theorem restrictedUnit_right (a : Obj S) :
    restrictedTensor S a (restrictedUnit S) = a := by
  apply BicategoryInductionData.Obj.ext
  exact SelectedObject.ext (tensorObj_tensorUnit a.obj.value)

private theorem restrictLeft_id (a b : Obj S) :
    restrictLeft S a (𝟙 b) = 𝟙 (restrictedTensor S a b) :=
  Subtype.ext (tensorLeftMap_id a.obj.value b.obj.value)

private theorem restrictLeft_comp (a : Obj S) {b c d : Obj S}
    (f : b ⟶ c) (g : c ⟶ d) :
    restrictLeft S a (f ≫ g) = restrictLeft S a f ≫ restrictLeft S a g :=
  Subtype.ext (tensorLeftMap_comp a.obj.value f.val g.val)

private theorem restrictRight_id (a b : Obj S) :
    restrictRight S (𝟙 a) b = 𝟙 (restrictedTensor S a b) :=
  Subtype.ext (tensorRightMap_id a.obj.value b.obj.value)

private theorem restrictRight_comp {a b c : Obj S} (f : a ⟶ b) (g : b ⟶ c)
    (d : Obj S) : restrictRight S (f ≫ g) d = restrictRight S f d ≫ restrictRight S g d :=
  Subtype.ext (tensorRightMap_comp f.val g.val d.obj.value)

private theorem restrictLeft_unit {a b : Obj S} (f : a ⟶ b) :
    restrictLeft S (restrictedUnit S) f ≍ f :=
  reflectArrowHEq S (restrictedUnit_left S a) (restrictedUnit_left S b) _ _
    (tensorLeftMap_tensorUnit f.val)

private theorem restrictRight_unit {a b : Obj S} (f : a ⟶ b) :
    restrictRight S f (restrictedUnit S) ≍ f :=
  reflectArrowHEq S (restrictedUnit_right S a) (restrictedUnit_right S b) _ _
    (tensorRightMap_tensorUnit f.val)

private theorem restrictLeft₂_unit {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) :
    restrictLeft₂ S (restrictedUnit S) η ≍ η :=
  reflectCellHEq S (restrictedUnit_left S a) (restrictedUnit_left S b)
    (restrictLeft_unit S f) (restrictLeft_unit S g) _ _
    (tensorLeftMap₂_tensorUnit η.hom)

private theorem restrictRight₂_unit {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) :
    restrictRight₂ S η (restrictedUnit S) ≍ η :=
  reflectCellHEq S (restrictedUnit_right S a) (restrictedUnit_right S b)
    (restrictRight_unit S f) (restrictRight_unit S g) _ _
    (tensorRightMap₂_tensorUnit η.hom)

private theorem restrictLeft_tensor (a b : Obj S) {c d : Obj S} (f : c ⟶ d) :
    restrictLeft S (restrictedTensor S a b) f ≍ restrictLeft S a (restrictLeft S b f) :=
  reflectArrowHEq S (restrictedTensor_assoc S a b c) (restrictedTensor_assoc S a b d) _ _
    (tensorLeftMap_tensorObj a.obj.value b.obj.value f.val)

private theorem restrictRight_tensor {a b : Obj S} (f : a ⟶ b) (c d : Obj S) :
    restrictRight S f (restrictedTensor S c d) ≍ restrictRight S (restrictRight S f c) d :=
  reflectArrowHEq S (restrictedTensor_assoc S a c d).symm
    (restrictedTensor_assoc S b c d).symm _ _
    (tensorRightMap_tensorObj f.val c.obj.value d.obj.value)

private theorem restrictLeft_right (a : Obj S) {b c : Obj S} (f : b ⟶ c) (d : Obj S) :
    restrictLeft S a (restrictRight S f d) ≍ restrictRight S (restrictLeft S a f) d :=
  reflectArrowHEq S (restrictedTensor_assoc S a b d).symm
    (restrictedTensor_assoc S a c d).symm _ _
    (tensorLeftMap_tensorRightMap a.obj.value f.val d.obj.value)

private theorem restrictLeft₂_tensor (a b : Obj S) {c d : Obj S} {f g : c ⟶ d}
    (η : f ⟶ g) :
    restrictLeft₂ S (restrictedTensor S a b) η ≍ restrictLeft₂ S a (restrictLeft₂ S b η) :=
  reflectCellHEq S (restrictedTensor_assoc S a b c) (restrictedTensor_assoc S a b d)
    (restrictLeft_tensor S a b f) (restrictLeft_tensor S a b g) _ _
    (tensorLeftMap₂_tensorObj a.obj.value b.obj.value η.hom)

private theorem restrictRight₂_tensor {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g)
    (c d : Obj S) :
    restrictRight₂ S η (restrictedTensor S c d) ≍ restrictRight₂ S (restrictRight₂ S η c) d :=
  reflectCellHEq S (restrictedTensor_assoc S a c d).symm
    (restrictedTensor_assoc S b c d).symm (restrictRight_tensor S f c d)
    (restrictRight_tensor S g c d) _ _
    (tensorRightMap₂_tensorObj η.hom c.obj.value d.obj.value)

private theorem restrictLeft₂_right₂ (a : Obj S) {b c : Obj S} {f g : b ⟶ c}
    (η : f ⟶ g) (d : Obj S) :
    restrictLeft₂ S a (restrictRight₂ S η d) ≍ restrictRight₂ S (restrictLeft₂ S a η) d :=
  reflectCellHEq S (restrictedTensor_assoc S a b d).symm
    (restrictedTensor_assoc S a c d).symm (restrictLeft_right S a f d)
    (restrictLeft_right S a g d) _ _
    (tensorLeftMap₂_tensorRightMap₂ a.obj.value η.hom d.obj.value)

private theorem restrictLeft₂_id (a : Obj S) {b c : Obj S} (f : b ⟶ c) :
    restrictLeft₂ S a (𝟙 f) = 𝟙 _ := by
  apply InducedCategory.hom_ext
  exact tensorLeftMap₂_id a.obj.value f.val

private theorem restrictLeft₂_comp (a : Obj S) {b c : Obj S} {f g h : b ⟶ c}
    (η : f ⟶ g) (θ : g ⟶ h) :
    restrictLeft₂ S a (η ≫ θ) = restrictLeft₂ S a η ≫ restrictLeft₂ S a θ := by
  apply InducedCategory.hom_ext
  exact tensorLeftMap₂_comp a.obj.value η.hom θ.hom

private theorem restrictRight₂_id {a b : Obj S} (f : a ⟶ b) (c : Obj S) :
    restrictRight₂ S (𝟙 f) c = 𝟙 _ := by
  apply InducedCategory.hom_ext
  exact tensorRightMap₂_id f.val c.obj.value

private theorem restrictRight₂_comp {a b : Obj S} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (c : Obj S) :
    restrictRight₂ S (η ≫ θ) c = restrictRight₂ S η c ≫ restrictRight₂ S θ c := by
  apply InducedCategory.hom_ext
  exact tensorRightMap₂_comp η.hom θ.hom c.obj.value

private theorem restrictLeft₂_whiskerLeft (a : Obj S) {b c d : Obj S}
    (f : b ⟶ c) {g h : c ⟶ d} (η : g ⟶ h) :
    restrictLeft₂ S a (f ◁ η) = eqToHom (restrictLeft_comp S a f g) ≫
      restrictLeft S a f ◁ restrictLeft₂ S a η ≫ eqToHom (restrictLeft_comp S a f h).symm := by
  apply InducedCategory.hom_ext
  change tensorLeftMap₂ a.obj.value (f ◁ η).hom =
    (eqToHom (restrictLeft_comp S a f g)).hom ≫
      (restrictLeft S a f ◁ restrictLeft₂ S a η).hom ≫
        (eqToHom (restrictLeft_comp S a f h).symm).hom
  rw [cell_whiskerLeft S f η,
    cell_whiskerLeft S (restrictLeft S a f) (restrictLeft₂ S a η),
    InducedCategory.eqToHom_hom, InducedCategory.eqToHom_hom]
  exact tensorLeftMap₂_whiskerLeft a.obj.value f.val η.hom

private theorem restrictLeft₂_whiskerRight (a : Obj S) {b c d : Obj S}
    {f g : b ⟶ c} (η : f ⟶ g) (h : c ⟶ d) :
    restrictLeft₂ S a (η ▷ h) = eqToHom (restrictLeft_comp S a f h) ≫
      restrictLeft₂ S a η ▷ restrictLeft S a h ≫ eqToHom (restrictLeft_comp S a g h).symm := by
  apply InducedCategory.hom_ext
  change tensorLeftMap₂ a.obj.value (η ▷ h).hom =
    (eqToHom (restrictLeft_comp S a f h)).hom ≫
      (restrictLeft₂ S a η ▷ restrictLeft S a h).hom ≫
        (eqToHom (restrictLeft_comp S a g h).symm).hom
  rw [cell_whiskerRight S η h,
    cell_whiskerRight S (restrictLeft₂ S a η) (restrictLeft S a h),
    InducedCategory.eqToHom_hom, InducedCategory.eqToHom_hom]
  exact tensorLeftMap₂_whiskerRight a.obj.value η.hom h.val

private theorem restrictRight₂_whiskerLeft {a b c : Obj S}
    (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) (d : Obj S) :
    restrictRight₂ S (f ◁ η) d = eqToHom (restrictRight_comp S f g d) ≫
      restrictRight S f d ◁ restrictRight₂ S η d ≫ eqToHom (restrictRight_comp S f h d).symm := by
  apply InducedCategory.hom_ext
  change tensorRightMap₂ (f ◁ η).hom d.obj.value =
    (eqToHom (restrictRight_comp S f g d)).hom ≫
      (restrictRight S f d ◁ restrictRight₂ S η d).hom ≫
        (eqToHom (restrictRight_comp S f h d).symm).hom
  rw [cell_whiskerLeft S f η,
    cell_whiskerLeft S (restrictRight S f d) (restrictRight₂ S η d),
    InducedCategory.eqToHom_hom, InducedCategory.eqToHom_hom]
  exact tensorRightMap₂_whiskerLeft f.val η.hom d.obj.value

private theorem restrictRight₂_whiskerRight {a b c : Obj S}
    {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (d : Obj S) :
    restrictRight₂ S (η ▷ h) d = eqToHom (restrictRight_comp S f h d) ≫
      restrictRight₂ S η d ▷ restrictRight S h d ≫ eqToHom (restrictRight_comp S g h d).symm := by
  apply InducedCategory.hom_ext
  change tensorRightMap₂ (η ▷ h).hom d.obj.value =
    (eqToHom (restrictRight_comp S f h d)).hom ≫
      (restrictRight₂ S η d ▷ restrictRight S h d).hom ≫
        (eqToHom (restrictRight_comp S g h d).symm).hom
  rw [cell_whiskerRight S η h,
    cell_whiskerRight S (restrictRight₂ S η d) (restrictRight S h d),
    InducedCategory.eqToHom_hom, InducedCategory.eqToHom_hom]
  exact tensorRightMap₂_whiskerRight η.hom h.val d.obj.value

private theorem restrictedTensorator_naturality_left {a b c d : Obj S}
    {f f' : a ⟶ b} (η : f ⟶ f') (g : c ⟶ d) :
    restrictLeft S a g ◁ restrictRight₂ S η d ≫ (restrictedTensorator S f' g).hom =
      (restrictedTensorator S f g).hom ≫ restrictRight₂ S η c ▷ restrictLeft S b g := by
  apply InducedCategory.hom_ext
  change (restrictLeft S a g ◁ restrictRight₂ S η d).hom ≫
    (restrictedTensorator S f' g).hom.hom =
      (restrictedTensorator S f g).hom.hom ≫
        (restrictRight₂ S η c ▷ restrictLeft S b g).hom
  rw [cell_whiskerLeft S, cell_whiskerRight S]
  exact tensorator_hom_naturality_left η.hom g.val

private theorem restrictedTensorator_naturality_right {a b c d : Obj S}
    (f : a ⟶ b) {g g' : c ⟶ d} (η : g ⟶ g') :
    restrictLeft₂ S a η ▷ restrictRight S f d ≫ (restrictedTensorator S f g').hom =
      (restrictedTensorator S f g).hom ≫ restrictRight S f c ◁ restrictLeft₂ S b η := by
  apply InducedCategory.hom_ext
  change (restrictLeft₂ S a η ▷ restrictRight S f d).hom ≫
    (restrictedTensorator S f g').hom.hom =
      (restrictedTensorator S f g).hom.hom ≫
        (restrictRight S f c ◁ restrictLeft₂ S b η).hom
  rw [cell_whiskerRight S, cell_whiskerLeft S]
  exact tensorator_hom_naturality_right f.val η.hom

private theorem cell_associator_hom {a b c d : Obj S}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom.hom = (α_ f.val g.val h.val).hom := by
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso]
  exact InducedCategory.eqToHom_hom (Strict.assoc f g h)

private theorem cell_associator_inv {a b c d : Obj S}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv.hom = (α_ f.val g.val h.val).inv := by
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso]
  exact InducedCategory.eqToHom_hom (Strict.assoc f g h).symm

private theorem restrictedTensorator_comp_left {a b c a' b' : Obj S}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g : a' ⟶ b') :
    (restrictedTensorator S (f₁ ≫ f₂) g).hom =
      restrictLeft S a g ◁ eqToHom (restrictRight_comp S f₁ f₂ b') ≫
        (α_ _ _ _).inv ≫ (restrictedTensorator S f₁ g).hom ▷ restrictRight S f₂ b' ≫
          (α_ _ _ _).hom ≫ restrictRight S f₁ a' ◁ (restrictedTensorator S f₂ g).hom ≫
            (α_ _ _ _).inv ≫ eqToHom (restrictRight_comp S f₁ f₂ a').symm ▷
              restrictLeft S c g := by
  apply InducedCategory.hom_ext
  change (restrictedTensorator S (f₁ ≫ f₂) g).hom.hom =
    (restrictLeft S a g ◁ eqToHom (restrictRight_comp S f₁ f₂ b')).hom ≫
      (α_ (restrictLeft S a g) (restrictRight S f₁ b')
        (restrictRight S f₂ b')).inv.hom ≫
      ((restrictedTensorator S f₁ g).hom ▷ restrictRight S f₂ b').hom ≫
      (α_ (restrictRight S f₁ a') (restrictLeft S b g)
        (restrictRight S f₂ b')).hom.hom ≫
      (restrictRight S f₁ a' ◁ (restrictedTensorator S f₂ g).hom).hom ≫
      (α_ (restrictRight S f₁ a') (restrictRight S f₂ a')
        (restrictLeft S c g)).inv.hom ≫
      (eqToHom (restrictRight_comp S f₁ f₂ a').symm ▷ restrictLeft S c g).hom
  simp only [cell_whiskerLeft S, cell_whiskerRight S,
    cell_associator_hom S, cell_associator_inv S]
  rw [InducedCategory.eqToHom_hom (restrictRight_comp S f₁ f₂ b'),
    InducedCategory.eqToHom_hom (restrictRight_comp S f₁ f₂ a').symm]
  exact tensorator_hom_comp_left f₁.val f₂.val g.val

private theorem restrictedTensorator_comp_right {a b a' b' c' : Obj S}
    (f : a ⟶ b) (g₁ : a' ⟶ b') (g₂ : b' ⟶ c') :
    (restrictedTensorator S f (g₁ ≫ g₂)).hom =
      eqToHom (restrictLeft_comp S a g₁ g₂) ▷ restrictRight S f c' ≫
        (α_ _ _ _).hom ≫ restrictLeft S a g₁ ◁ (restrictedTensorator S f g₂).hom ≫
          (α_ _ _ _).inv ≫ (restrictedTensorator S f g₁).hom ▷ restrictLeft S b g₂ ≫
            (α_ _ _ _).hom ≫ restrictRight S f a' ◁
              eqToHom (restrictLeft_comp S b g₁ g₂).symm := by
  apply InducedCategory.hom_ext
  change (restrictedTensorator S f (g₁ ≫ g₂)).hom.hom =
    (eqToHom (restrictLeft_comp S a g₁ g₂) ▷ restrictRight S f c').hom ≫
      (α_ (restrictLeft S a g₁) (restrictLeft S a g₂)
        (restrictRight S f c')).hom.hom ≫
      (restrictLeft S a g₁ ◁ (restrictedTensorator S f g₂).hom).hom ≫
      (α_ (restrictLeft S a g₁) (restrictRight S f b')
        (restrictLeft S b g₂)).inv.hom ≫
      ((restrictedTensorator S f g₁).hom ▷ restrictLeft S b g₂).hom ≫
      (α_ (restrictRight S f a') (restrictLeft S b g₁)
        (restrictLeft S b g₂)).hom.hom ≫
      (restrictRight S f a' ◁ eqToHom (restrictLeft_comp S b g₁ g₂).symm).hom
  simp only [cell_whiskerLeft S, cell_whiskerRight S,
    cell_associator_hom S, cell_associator_inv S]
  rw [InducedCategory.eqToHom_hom (restrictLeft_comp S a g₁ g₂),
    InducedCategory.eqToHom_hom (restrictLeft_comp S b g₁ g₂).symm]
  exact tensorator_hom_comp_right f.val g₁.val g₂.val

private theorem restrictedTensorator_left (a : Obj S) {s t s' t' : Obj S}
    (f : s ⟶ t) (g : s' ⟶ t') :
    (restrictedTensorator S (restrictLeft S a f) g).hom ≍
      restrictLeft₂ S a (restrictedTensorator S f g).hom := by
  apply reflectCellHEq S (restrictedTensor_assoc S a s s') (restrictedTensor_assoc S a t t')
  · exact (heq_comp (restrictedTensor_assoc S a s s')
      (restrictedTensor_assoc S a s t') (restrictedTensor_assoc S a t t')
      (restrictLeft_tensor S a s g) (restrictLeft_right S a f t').symm).trans
        (heq_of_eq (restrictLeft_comp S a (restrictLeft S s g) (restrictRight S f t')).symm)
  · exact (heq_comp (restrictedTensor_assoc S a s s')
      (restrictedTensor_assoc S a t s') (restrictedTensor_assoc S a t t')
      (restrictLeft_right S a f s').symm (restrictLeft_tensor S a t g)).trans
        (heq_of_eq (restrictLeft_comp S a (restrictRight S f s') (restrictLeft S t g)).symm)
  · exact tensorator_hom_tensorLeftMap a.obj.value f.val g.val

private theorem restrictedTensorator_middle {s t : Obj S} (f : s ⟶ t) (b : Obj S)
    {s' t' : Obj S} (g : s' ⟶ t') :
    (restrictedTensorator S (restrictRight S f b) g).hom ≍
      (restrictedTensorator S f (restrictLeft S b g)).hom := by
  apply reflectCellHEq S (restrictedTensor_assoc S s b s') (restrictedTensor_assoc S t b t')
  · exact heq_comp (restrictedTensor_assoc S s b s')
      (restrictedTensor_assoc S s b t') (restrictedTensor_assoc S t b t')
      (restrictLeft_tensor S s b g) (restrictRight_tensor S f b t').symm
  · exact heq_comp (restrictedTensor_assoc S s b s')
      (restrictedTensor_assoc S t b s') (restrictedTensor_assoc S t b t')
      (restrictRight_tensor S f b s').symm (restrictLeft_tensor S t b g)
  · exact tensorator_hom_tensorRightMap_left f.val b.obj.value g.val

private theorem restrictedTensorator_right {s t s' t' : Obj S}
    (f : s ⟶ t) (g : s' ⟶ t') (b : Obj S) :
    (restrictedTensorator S f (restrictRight S g b)).hom ≍
      restrictRight₂ S (restrictedTensorator S f g).hom b := by
  apply reflectCellHEq S (restrictedTensor_assoc S s s' b).symm
    (restrictedTensor_assoc S t t' b).symm
  · exact (heq_comp (restrictedTensor_assoc S s s' b).symm
      (restrictedTensor_assoc S s t' b).symm (restrictedTensor_assoc S t t' b).symm
      (restrictLeft_right S s g b) (restrictRight_tensor S f t' b)).trans
        (heq_of_eq (restrictRight_comp S (restrictLeft S s g) (restrictRight S f t') b).symm)
  · exact (heq_comp (restrictedTensor_assoc S s s' b).symm
      (restrictedTensor_assoc S t s' b).symm (restrictedTensor_assoc S t t' b).symm
      (restrictRight_tensor S f s' b) (restrictLeft_right S t g b)).trans
        (heq_of_eq (restrictRight_comp S (restrictRight S f s') (restrictLeft S t g) b).symm)
  · exact tensorator_hom_tensorRightMap_right f.val g.val b.obj.value

/-- The selected objects and arrows inherit all semistrict monoidal coherence.
Every parallel ambient 2-morphism, including both exchange components, is retained. -/
instance : SemistrictMonoidal (Obj S) where
  toStrict := inferInstance
  tensorObj := restrictedTensor S
  tensorUnit := restrictedUnit S
  tensorLeftMap := restrictLeft S
  tensorRightMap := restrictRight S
  tensorLeftMap₂ := restrictLeft₂ S
  tensorRightMap₂ := restrictRight₂ S
  tensorator := restrictedTensorator S
  tensorLeftMap₂_id := by exact restrictLeft₂_id S
  tensorLeftMap₂_comp := by exact restrictLeft₂_comp S
  tensorLeftMap_id := by exact restrictLeft_id S
  tensorLeftMap_comp := by exact restrictLeft_comp S
  tensorLeftMap₂_whiskerLeft := by exact restrictLeft₂_whiskerLeft S
  tensorLeftMap₂_whiskerRight := by exact restrictLeft₂_whiskerRight S
  tensorRightMap₂_id := by exact restrictRight₂_id S
  tensorRightMap₂_comp := by exact restrictRight₂_comp S
  tensorRightMap_id := by exact restrictRight_id S
  tensorRightMap_comp := by exact restrictRight_comp S
  tensorRightMap₂_whiskerLeft := by exact restrictRight₂_whiskerLeft S
  tensorRightMap₂_whiskerRight := by exact restrictRight₂_whiskerRight S
  tensorObj_assoc := by exact restrictedTensor_assoc S
  tensorUnit_tensorObj := by exact restrictedUnit_left S
  tensorObj_tensorUnit := by exact restrictedUnit_right S
  tensorLeftMap_tensorUnit := by exact restrictLeft_unit S
  tensorLeftMap₂_tensorUnit := by exact restrictLeft₂_unit S
  tensorRightMap_tensorUnit := by exact restrictRight_unit S
  tensorRightMap₂_tensorUnit := by exact restrictRight₂_unit S
  tensorLeftMap_tensorObj := by exact restrictLeft_tensor S
  tensorLeftMap₂_tensorObj := by exact restrictLeft₂_tensor S
  tensorLeftMap_tensorRightMap := by exact restrictLeft_right S
  tensorLeftMap₂_tensorRightMap₂ := by exact restrictLeft₂_right₂ S
  tensorRightMap_tensorObj := by exact restrictRight_tensor S
  tensorRightMap₂_tensorObj := by exact restrictRight₂_tensor S
  tensorator_hom_naturality_left := by exact restrictedTensorator_naturality_left S
  tensorator_hom_naturality_right := by exact restrictedTensorator_naturality_right S
  tensorator_hom_comp_left := by exact restrictedTensorator_comp_left S
  tensorator_hom_comp_right := by exact restrictedTensorator_comp_right S
  tensorator_hom_tensorLeftMap := by exact restrictedTensorator_left S
  tensorator_hom_tensorRightMap_left := by exact restrictedTensorator_middle S
  tensorator_hom_tensorRightMap_right := by exact restrictedTensorator_right S

/-- The strict inclusion forgets object membership. -/
theorem strictInclusion_obj (a : Obj S) : (strictInclusion S).obj a = a.obj.value := by
  change (inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.obj a = _
  rw [Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor]
  rfl

/-- The strict inclusion forgets arrow membership, up to the equality of endpoints. -/
theorem strictInclusion_map {a b : Obj S} (f : a ⟶ b) :
    (strictInclusion S).map f ≍ f.val := by
  change (inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map f ≍ f.val
  rw [Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor]
  rfl

/-- The strict inclusion retains every ambient 2-morphism. -/
theorem strictInclusion_map₂ {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) :
    (strictInclusion S).map₂ η ≍ η.hom := by
  change (inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map₂ η ≍ η.hom
  rw [Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor]
  rfl

/-- The strict inclusion is injective on 1-morphisms at each pair of endpoints. -/
theorem strictInclusion_map_injective (a b : Obj S) :
    Function.Injective ((strictInclusion S).map : (a ⟶ b) → _) := by
  intro f g h
  apply Subtype.ext
  exact eq_of_heq ((strictInclusion_map S f).symm.trans
    ((heq_of_eq h).trans (strictInclusion_map S g)))

/-- The strict semistrict monoidal inclusion of the locally full restriction. -/
@[expose]
def monoidalInclusion : SemistrictMonoidalFunctor (Obj S) B where
  toStrictPseudofunctor := strictInclusion S
  obj_tensorObj a b := by
    simp only [strictInclusion_obj]
    rfl
  obj_tensorUnit := by
    simp only [strictInclusion_obj]
    rfl
  map_tensorLeftMap a _ _ g := by
    change (inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map
      (restrictLeft S a g) ≍ tensorLeftMap
        ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.obj a)
        ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map g)
    rw [Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor]
    rfl
  map_tensorRightMap f b := by
    change (inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map
      (restrictRight S f b) ≍ tensorRightMap
        ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map f)
        ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.obj b)
    rw [Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor]
    rfl
  map₂_tensorLeftMap₂ a _ _ _ _ η := by
    change (inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map₂
      (restrictLeft₂ S a η) ≍ tensorLeftMap₂
        ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.obj a)
        ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map₂ η)
    rw [Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor]
    rfl
  map₂_tensorRightMap₂ η b := by
    change (inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map₂
      (restrictRight₂ S η b) ≍ tensorRightMap₂
        ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map₂ η)
        ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.obj b)
    rw [Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor]
    rfl
  map₂_tensorator_hom f g := by
    change (inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map₂
      (restrictedTensorator S f g).hom ≍
        (tensorator ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map f)
          ((inclusion S).inducedBicategoryStrictPseudofunctor.toPseudofunctor.map g)).hom
    rw [Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor]
    rfl

/-- The monoidal inclusion retains the existing strict inclusion. -/
@[simp]
theorem monoidalInclusion_toStrictPseudofunctor :
    (monoidalInclusion S).toStrictPseudofunctor = strictInclusion S := rfl

/-- The monoidal inclusion is full on each hom-category. -/
instance (a b : Obj S) : ((monoidalInclusion S).mapFunctor a b).Full := by
  change ((strictInclusion S).mapFunctor a b).Full
  infer_instance

/-- The monoidal inclusion is faithful on each hom-category. -/
instance (a b : Obj S) : ((monoidalInclusion S).mapFunctor a b).Faithful := by
  change ((strictInclusion S).mapFunctor a b).Faithful
  infer_instance

/-- The tensorator's forward component is the original ambient component. -/
@[simp]
theorem tensorator_hom_hom {a b c d : Obj S} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).hom.hom = (tensorator f.val g.val).hom := rfl

/-- The tensorator's inverse component is the original ambient inverse. -/
@[simp]
theorem tensorator_inv_hom {a b c d : Obj S} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).inv.hom = (tensorator f.val g.val).inv := rfl

/-- The object tensor is the ambient tensor. -/
@[simp]
theorem tensorObj_value (a b : Obj S) : (tensorObj a b).obj.value = a.obj.value ⊠ b.obj.value :=
  rfl

/-- The tensor unit is the ambient unit. -/
@[simp]
theorem tensorUnit_value : (tensorUnit : Obj S).obj.value = (tensorUnit : B) := rfl

/-- Left tensoring of a selected 1-morphism is the ambient left tensor. -/
@[simp]
theorem tensorLeftMap_val (a : Obj S) {b c : Obj S} (f : b ⟶ c) :
    (tensorLeftMap a f).val = tensorLeftMap a.obj.value f.val := rfl

/-- Right tensoring of a selected 1-morphism is the ambient right tensor. -/
@[simp]
theorem tensorRightMap_val {a b : Obj S} (f : a ⟶ b) (c : Obj S) :
    (tensorRightMap f c).val = tensorRightMap f.val c.obj.value := rfl

/-- Left tensoring of any 2-morphism is the ambient left tensor. -/
@[simp]
theorem tensorLeftMap₂_hom (a : Obj S) {b c : Obj S} {f g : b ⟶ c} (η : f ⟶ g) :
    (tensorLeftMap₂ a η).hom = tensorLeftMap₂ a.obj.value η.hom := rfl

/-- Right tensoring of any 2-morphism is the ambient right tensor. -/
@[simp]
theorem tensorRightMap₂_hom {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) (c : Obj S) :
    (tensorRightMap₂ η c).hom = tensorRightMap₂ η.hom c.obj.value := rfl

end TauCeti.SemistrictMonoidal.LocallyFull
