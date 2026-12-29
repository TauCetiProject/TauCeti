/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Opposite
public import TauCeti.CategoryTheory.Bicategory.Co
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor.Basic
public import TauCeti.Basic.Opposite

/-!
# Simultaneous reversal of a Gray monoid

The object tensor keeps its order, and the underlying bicategory reverses both dimensions of
morphisms. In the native right-then-left convention the new separated words unwrap in the
opposite order, so the forward crossing unwraps to the original forward crossing.

## References

* Barrett, Meusburger, and Schaumann, *Gray categories with duals and their diagrams*,
  [arXiv:1211.0529v5](https://arxiv.org/abs/1211.0529v5), Definition 4.1(1) and Lemma 4.2.
* Schommer-Pries, *The Classification of Two-Dimensional Extended Topological Field Theories*,
  [arXiv:1112.1000v2](https://arxiv.org/abs/1112.1000v2), Definition 2.26.
* Goertz, Marino, and Wedrich, *Monoidal 2-categories from foam evaluation*,
  [arXiv:2602.11120v1](https://arxiv.org/abs/2602.11120v1), Construction 4.28 and Theorem 4.29.
-/

@[expose] public section

universe w v u

namespace TauCeti.SemistrictMonoidal.Bidual

open CategoryTheory CategoryTheory.Bicategory Opposite TauCeti.Bicategory
open _root_.Bicategory.Opposite (op2)

variable {B : Type u} [Bicategory.{w, v} B]

/-- Wrap an object for the bicategory with both dimensions of morphisms reversed. -/
abbrev wrap (a : B) : Co Bᵒᵖ := Co.co (op a)

/-- Return to the original object. -/
abbrev unwrap (a : Co Bᵒᵖ) : B := unop a.unco

/-- Wrap a 1-morphism, reversing its endpoints. -/
abbrev wrap₁ {a b : B} (f : a ⟶ b) : wrap b ⟶ wrap a := op f.op

/-- Return to the original 1-morphism, reversing its endpoints. -/
abbrev unwrap₁ {a b : Co Bᵒᵖ} (f : a ⟶ b) : unwrap b ⟶ unwrap a := (unop f).unop

/-- Wrap a 2-morphism, reversing its direction. -/
abbrev wrap₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : wrap₁ g ⟶ wrap₁ f := (op2 η).op

/-- Return to the original 2-morphism, reversing its direction. -/
abbrev unwrap₂ {a b : Co Bᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g) : unwrap₁ g ⟶ unwrap₁ f :=
  _root_.Bicategory.Opposite.Hom2.unop2 η.unop

/-- Wrapping and unwrapping a 1-morphism recovers the original morphism. -/
theorem unwrap₁_wrap₁ {a b : B} (f : a ⟶ b) : unwrap₁ (wrap₁ f) = f := (rfl)

/-- Wrapping and unwrapping a 2-morphism recovers the original morphism. -/
theorem unwrap₂_wrap₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    unwrap₂ (wrap₂ η) = η := (rfl)

private theorem unwrap₂_op2_op_hom {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    unwrap₂ e.op2.op.hom = e.hom := (rfl)

private theorem unwrap₂_injective {a b : Co Bᵒᵖ} {f g : a ⟶ b} :
    Function.Injective (unwrap₂ (f := f) (g := g)) :=
  fun _ _ h => Quiver.Hom.unop_inj (Bicategory.Opposite.hom2_ext h)

private theorem wrap₂_heq {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {η : f ⟶ g} {η' : f' ⟶ g'} (ha : a = a') (hb : b = b')
    (hf : f ≍ f') (hg : g ≍ g') (h : η ≍ η') : wrap₂ η ≍ wrap₂ η' := by
  cases ha
  cases hb
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq h
  rfl

private theorem unwrap₁_comp {a b c : Co Bᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    unwrap₁ (f ≫ g) = unwrap₁ g ≫ unwrap₁ f := (rfl)

/-- Opposite vertical composition unwraps in reverse order. -/
theorem unwrap₂_comp {a b : Co Bᵒᵖ} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) : unwrap₂ (η ≫ θ) = unwrap₂ θ ≫ unwrap₂ η := (rfl)

private theorem unwrap₂_whiskerLeft {a b c : Co Bᵒᵖ} (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) :
    unwrap₂ (f ◁ η) = unwrap₂ η ▷ unwrap₁ f := (rfl)

private theorem unwrap₂_whiskerRight {a b c : Co Bᵒᵖ} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) :
    unwrap₂ (η ▷ h) = unwrap₁ h ◁ unwrap₂ η := (rfl)

private theorem unwrap₂_eqToHom {a b : Co Bᵒᵖ} {f g : a ⟶ b} (h : f = g) :
    unwrap₂ (eqToHom h) = eqToHom (congrArg unwrap₁ h).symm := by
  cases h
  simp only [eqToHom_refl]
  rfl

private theorem unwrap₂_associator_hom {a b c d : Co Bᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    unwrap₂ (α_ f g h).hom = (α_ (unwrap₁ h) (unwrap₁ g) (unwrap₁ f)).hom := (rfl)

private theorem unwrap₂_associator_inv {a b c d : Co Bᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    unwrap₂ (α_ f g h).inv = (α_ (unwrap₁ h) (unwrap₁ g) (unwrap₁ f)).inv := (rfl)

private theorem strict [Bicategory.Strict B] : Bicategory.Strict (Co Bᵒᵖ) where
  id_comp f := congrArg wrap₁ (Strict.comp_id (unwrap₁ f))
  comp_id f := congrArg wrap₁ (Strict.id_comp (unwrap₁ f))
  assoc f g h := congrArg wrap₁ (Strict.assoc (unwrap₁ h) (unwrap₁ g) (unwrap₁ f)).symm
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply unwrap₂_injective
    simp only [eqToIso.hom, unwrap₂_eqToHom]
    exact congrArg Iso.inv (Strict.rightUnitor_eqToIso (unwrap₁ f))
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply unwrap₂_injective
    simp only [eqToIso.hom, unwrap₂_eqToHom]
    exact congrArg Iso.inv (Strict.leftUnitor_eqToIso (unwrap₁ f))
  associator_eqToIso f g h := by
    apply Iso.ext
    apply unwrap₂_injective
    simp only [eqToIso.hom, unwrap₂_eqToHom, unwrap₂_associator_hom]
    exact congrArg Iso.hom (Strict.associator_eqToIso (unwrap₁ h) (unwrap₁ g) (unwrap₁ f))

variable [SemistrictMonoidal B]

private theorem wrap₂_tensorator_tensorLeftMap (a : B) {s t s' t' : B}
    (f : s ⟶ t) (g : s' ⟶ t') :
    wrap₂ (tensorator (tensorLeftMap a f) g).hom ≍ wrap₂ (tensorLeftMap₂ a (tensorator f g).hom) := by
  apply wrap₂_heq (tensorObj_assoc a s s') (tensorObj_assoc a t t')
  · rw [tensorLeftMap_comp]
    exact heq_comp (tensorObj_assoc a s s') (tensorObj_assoc a s t') (tensorObj_assoc a t t')
      (tensorLeftMap_tensorObj a s g) (tensorLeftMap_tensorRightMap a f t').symm
  · rw [tensorLeftMap_comp]
    exact heq_comp (tensorObj_assoc a s s') (tensorObj_assoc a t s') (tensorObj_assoc a t t')
      (tensorLeftMap_tensorRightMap a f s').symm (tensorLeftMap_tensorObj a t g)
  · exact tensorator_hom_tensorLeftMap a f g

private theorem wrap₂_tensorator_tensorRightMap_left {s t s' t' : B}
    (f : s ⟶ t) (a : B) (g : s' ⟶ t') :
    wrap₂ (tensorator (tensorRightMap f a) g).hom ≍
      wrap₂ (tensorator f (tensorLeftMap a g)).hom :=
  wrap₂_heq (tensorObj_assoc s a s') (tensorObj_assoc t a t')
    (heq_comp (tensorObj_assoc s a s') (tensorObj_assoc s a t') (tensorObj_assoc t a t')
      (tensorLeftMap_tensorObj s a g) (tensorRightMap_tensorObj f a t').symm)
    (heq_comp (tensorObj_assoc s a s') (tensorObj_assoc t a s') (tensorObj_assoc t a t')
      (tensorRightMap_tensorObj f a s').symm (tensorLeftMap_tensorObj t a g))
    (tensorator_hom_tensorRightMap_left f a g)

private theorem wrap₂_tensorator_tensorRightMap_right {s t s' t' : B}
    (f : s ⟶ t) (g : s' ⟶ t') (a : B) :
    wrap₂ (tensorator f (tensorRightMap g a)).hom ≍ wrap₂ (tensorRightMap₂ (tensorator f g).hom a) := by
  apply wrap₂_heq (tensorObj_assoc s s' a).symm (tensorObj_assoc t t' a).symm
  · rw [tensorRightMap_comp]
    exact heq_comp (tensorObj_assoc s s' a).symm (tensorObj_assoc s t' a).symm
      (tensorObj_assoc t t' a).symm (tensorLeftMap_tensorRightMap s g a) (tensorRightMap_tensorObj f t' a)
  · rw [tensorRightMap_comp]
    exact heq_comp (tensorObj_assoc s s' a).symm (tensorObj_assoc t s' a).symm
      (tensorObj_assoc t t' a).symm (tensorRightMap_tensorObj f s' a) (tensorLeftMap_tensorRightMap t g a)
  · exact tensorator_hom_tensorRightMap_right f g a

/-- The simultaneous opposite with the original object tensor order. Install this named
structure locally when choosing this variance on `Co Bᵒᵖ`. -/
@[instance_reducible]
def monoidal : SemistrictMonoidal (Co Bᵒᵖ) where
  toStrict := by exact strict
  tensorObj a b := wrap (unwrap a ⊠ unwrap b)
  tensorUnit := wrap tensorUnit
  tensorLeftMap a _ _ g := wrap₁ (tensorLeftMap (unwrap a) (unwrap₁ g))
  tensorRightMap f b := wrap₁ (tensorRightMap (unwrap₁ f) (unwrap b))
  tensorLeftMap₂ a _ _ _ _ η := wrap₂ (tensorLeftMap₂ (unwrap a) (unwrap₂ η))
  tensorRightMap₂ η b := wrap₂ (tensorRightMap₂ (unwrap₂ η) (unwrap b))
  tensorator f g := (tensorator (unwrap₁ f) (unwrap₁ g)).op2.op
  tensorLeftMap₂_id a _ _ g := congrArg wrap₂ (tensorLeftMap₂_id (unwrap a) (unwrap₁ g))
  tensorLeftMap₂_comp a _ _ _ _ _ η θ :=
    congrArg wrap₂ (tensorLeftMap₂_comp (unwrap a) (unwrap₂ θ) (unwrap₂ η))
  tensorLeftMap_id a b := congrArg wrap₁ (tensorLeftMap_id (unwrap a) (unwrap b))
  tensorLeftMap_comp a _ _ _ g h :=
    congrArg wrap₁ (tensorLeftMap_comp (unwrap a) (unwrap₁ h) (unwrap₁ g))
  tensorLeftMap₂_whiskerLeft a _ _ _ g _ _ η := by
    apply unwrap₂_injective
    simpa only [unwrap₁_comp, unwrap₁_wrap₁, unwrap₂_wrap₂, unwrap₂_comp, unwrap₂_whiskerLeft, unwrap₂_eqToHom, Category.assoc] using!
      tensorLeftMap₂_whiskerRight (unwrap a) (unwrap₂ η) (unwrap₁ g)
  tensorLeftMap₂_whiskerRight a _ _ _ _ _ η h := by
    apply unwrap₂_injective
    simpa only [unwrap₁_comp, unwrap₁_wrap₁, unwrap₂_wrap₂, unwrap₂_comp, unwrap₂_whiskerRight, unwrap₂_eqToHom, Category.assoc] using!
      tensorLeftMap₂_whiskerLeft (unwrap a) (unwrap₁ h) (unwrap₂ η)
  tensorRightMap₂_id f b := congrArg wrap₂ (tensorRightMap₂_id (unwrap₁ f) (unwrap b))
  tensorRightMap₂_comp η θ b :=
    congrArg wrap₂ (tensorRightMap₂_comp (unwrap₂ θ) (unwrap₂ η) (unwrap b))
  tensorRightMap_id a b := congrArg wrap₁ (tensorRightMap_id (unwrap a) (unwrap b))
  tensorRightMap_comp f g b :=
    congrArg wrap₁ (tensorRightMap_comp (unwrap₁ g) (unwrap₁ f) (unwrap b))
  tensorRightMap₂_whiskerLeft f _ _ η b := by
    apply unwrap₂_injective
    simpa only [unwrap₁_comp, unwrap₁_wrap₁, unwrap₂_wrap₂, unwrap₂_comp, unwrap₂_whiskerLeft, unwrap₂_eqToHom, Category.assoc] using!
      tensorRightMap₂_whiskerRight (unwrap₂ η) (unwrap₁ f) (unwrap b)
  tensorRightMap₂_whiskerRight η h b := by
    apply unwrap₂_injective
    simpa only [unwrap₁_comp, unwrap₁_wrap₁, unwrap₂_wrap₂, unwrap₂_comp, unwrap₂_whiskerRight, unwrap₂_eqToHom, Category.assoc] using!
      tensorRightMap₂_whiskerLeft (unwrap₁ h) (unwrap₂ η) (unwrap b)
  tensorObj_assoc a b c := congrArg wrap (tensorObj_assoc (unwrap a) (unwrap b) (unwrap c))
  tensorUnit_tensorObj a := congrArg wrap (tensorUnit_tensorObj (unwrap a))
  tensorObj_tensorUnit a := congrArg wrap (tensorObj_tensorUnit (unwrap a))
  tensorLeftMap_tensorUnit g :=
    Opposite.op_heq (Opposite.op_heq (tensorLeftMap_tensorUnit (unwrap₁ g)))
  tensorLeftMap₂_tensorUnit {t t' g g'} η := by
    exact wrap₂_heq (tensorUnit_tensorObj (unwrap t')) (tensorUnit_tensorObj (unwrap t))
      (tensorLeftMap_tensorUnit (unwrap₁ g')) (tensorLeftMap_tensorUnit (unwrap₁ g))
      (tensorLeftMap₂_tensorUnit (unwrap₂ η))
  tensorRightMap_tensorUnit f :=
    Opposite.op_heq (Opposite.op_heq (tensorRightMap_tensorUnit (unwrap₁ f)))
  tensorRightMap₂_tensorUnit {s s' f f'} η := by
    exact wrap₂_heq (tensorObj_tensorUnit (unwrap s')) (tensorObj_tensorUnit (unwrap s))
      (tensorRightMap_tensorUnit (unwrap₁ f')) (tensorRightMap_tensorUnit (unwrap₁ f))
      (tensorRightMap₂_tensorUnit (unwrap₂ η))
  tensorLeftMap_tensorObj a b _ _ g :=
    Opposite.op_heq (Opposite.op_heq (tensorLeftMap_tensorObj (unwrap a) (unwrap b) (unwrap₁ g)))
  tensorLeftMap₂_tensorObj a b c d g g' η := by
    exact wrap₂_heq (tensorObj_assoc (unwrap a) (unwrap b) (unwrap d))
      (tensorObj_assoc (unwrap a) (unwrap b) (unwrap c))
      (tensorLeftMap_tensorObj (unwrap a) (unwrap b) (unwrap₁ g'))
      (tensorLeftMap_tensorObj (unwrap a) (unwrap b) (unwrap₁ g))
      (tensorLeftMap₂_tensorObj (unwrap a) (unwrap b) (unwrap₂ η))
  tensorLeftMap_tensorRightMap a _ _ g b :=
    Opposite.op_heq (Opposite.op_heq
      (tensorLeftMap_tensorRightMap (unwrap a) (unwrap₁ g) (unwrap b)))
  tensorLeftMap₂_tensorRightMap₂ a c d g g' η b := by
    exact wrap₂_heq (tensorObj_assoc (unwrap a) (unwrap d) (unwrap b)).symm
      (tensorObj_assoc (unwrap a) (unwrap c) (unwrap b)).symm
      (tensorLeftMap_tensorRightMap (unwrap a) (unwrap₁ g') (unwrap b))
      (tensorLeftMap_tensorRightMap (unwrap a) (unwrap₁ g) (unwrap b))
      (tensorLeftMap₂_tensorRightMap₂ (unwrap a) (unwrap₂ η) (unwrap b))
  tensorRightMap_tensorObj f a b :=
    Opposite.op_heq (Opposite.op_heq (tensorRightMap_tensorObj (unwrap₁ f) (unwrap a) (unwrap b)))
  tensorRightMap₂_tensorObj {s s' f f'} η a b := by
    exact wrap₂_heq (tensorObj_assoc (unwrap s') (unwrap a) (unwrap b)).symm
      (tensorObj_assoc (unwrap s) (unwrap a) (unwrap b)).symm
      (tensorRightMap_tensorObj (unwrap₁ f') (unwrap a) (unwrap b))
      (tensorRightMap_tensorObj (unwrap₁ f) (unwrap a) (unwrap b))
      (tensorRightMap₂_tensorObj (unwrap₂ η) (unwrap a) (unwrap b))
  tensorator_hom_naturality_left η g := by
    apply unwrap₂_injective
    simpa only [unwrap₁_comp, unwrap₁_wrap₁, unwrap₂_wrap₂, unwrap₂_comp, unwrap₂_whiskerLeft, unwrap₂_whiskerRight,
      unwrap₂_op2_op_hom] using!
      (tensorator_hom_naturality_left (unwrap₂ η) (unwrap₁ g)).symm
  tensorator_hom_naturality_right f _ _ θ := by
    apply unwrap₂_injective
    simpa only [unwrap₁_comp, unwrap₁_wrap₁, unwrap₂_wrap₂, unwrap₂_comp, unwrap₂_whiskerLeft, unwrap₂_whiskerRight,
      unwrap₂_op2_op_hom] using!
      (tensorator_hom_naturality_right (unwrap₁ f) (unwrap₂ θ)).symm
  tensorator_hom_comp_left f g h := by
    apply unwrap₂_injective
    simpa only [unwrap₁_comp, unwrap₁_wrap₁, unwrap₂_wrap₂, unwrap₂_comp, unwrap₂_whiskerLeft, unwrap₂_whiskerRight, unwrap₂_eqToHom,
      unwrap₂_associator_hom, unwrap₂_associator_inv, unwrap₂_op2_op_hom, Category.assoc] using!
      tensorator_hom_comp_left (unwrap₁ g) (unwrap₁ f) (unwrap₁ h)
  tensorator_hom_comp_right f g h := by
    apply unwrap₂_injective
    simpa only [unwrap₁_comp, unwrap₁_wrap₁, unwrap₂_wrap₂, unwrap₂_comp, unwrap₂_whiskerLeft, unwrap₂_whiskerRight, unwrap₂_eqToHom,
      unwrap₂_associator_hom, unwrap₂_associator_inv, unwrap₂_op2_op_hom, Category.assoc] using!
      tensorator_hom_comp_right (unwrap₁ f) (unwrap₁ h) (unwrap₁ g)
  tensorator_hom_tensorLeftMap a _ _ _ _ f g := by
    exact wrap₂_tensorator_tensorLeftMap (unwrap a) (unwrap₁ f) (unwrap₁ g)
  tensorator_hom_tensorRightMap_left f b _ _ g := by
    exact wrap₂_tensorator_tensorRightMap_left (unwrap₁ f) (unwrap b) (unwrap₁ g)
  tensorator_hom_tensorRightMap_right f g b := by
    exact wrap₂_tensorator_tensorRightMap_right (unwrap₁ f) (unwrap₁ g) (unwrap b)


/-- Select the fixed-order structure for the single-reversal comparisons. -/
local instance : SemistrictMonoidal (Co Bᵒᵖ) := monoidal

/-- The product of arbitrary objects unwraps in the original order. -/
theorem unwrap_tensorObj (a b : Co Bᵒᵖ) : unwrap (a ⊠ b) = unwrap a ⊠ unwrap b := (rfl)

/-- The tensor unit unwraps to the original tensor unit. -/
theorem unwrap_tensorUnit : unwrap (tensorUnit (B := Co Bᵒᵖ)) = tensorUnit := (rfl)

/-- Left tensoring of 1-morphisms commutes with unwrapping. -/
theorem unwrap₁_tensorLeftMap (a : Co Bᵒᵖ) {c d : Co Bᵒᵖ} (g : c ⟶ d) :
    unwrap₁ (tensorLeftMap a g) = tensorLeftMap (unwrap a) (unwrap₁ g) := (rfl)

/-- Right tensoring of 1-morphisms commutes with unwrapping. -/
theorem unwrap₁_tensorRightMap {a b : Co Bᵒᵖ} (f : a ⟶ b) (d : Co Bᵒᵖ) :
    unwrap₁ (tensorRightMap f d) = tensorRightMap (unwrap₁ f) (unwrap d) := (rfl)

/-- Left tensoring of 2-morphisms commutes with unwrapping. -/
theorem unwrap₂_tensorLeftMap₂ (a : Co Bᵒᵖ) {c d : Co Bᵒᵖ}
    {g g' : c ⟶ d} (η : g ⟶ g') :
    unwrap₂ (tensorLeftMap₂ a η) = tensorLeftMap₂ (unwrap a) (unwrap₂ η) := (rfl)

/-- Right tensoring of 2-morphisms commutes with unwrapping. -/
theorem unwrap₂_tensorRightMap₂ {a b : Co Bᵒᵖ} {f f' : a ⟶ b}
    (η : f ⟶ f') (d : Co Bᵒᵖ) :
    unwrap₂ (tensorRightMap₂ η d) = tensorRightMap₂ (unwrap₂ η) (unwrap d) := (rfl)

/-- The native first word unwraps to the other order of the two ambient factors. -/
theorem unwrap₁_leftThenRight {a b c d : Co Bᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    unwrap₁ (tensorLeftMap a g ≫ tensorRightMap f d) =
      tensorRightMap (unwrap₁ f) (unwrap d) ≫ tensorLeftMap (unwrap a) (unwrap₁ g) := (rfl)

/-- The native second word unwraps to the ambient native word. -/
theorem unwrap₁_rightThenLeft {a b c d : Co Bᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    unwrap₁ (tensorRightMap f c ≫ tensorLeftMap b g) =
      tensorLeftMap (unwrap b) (unwrap₁ g) ≫ tensorRightMap (unwrap₁ f) (unwrap c) := (rfl)

/-- The normalized forward interchanger unwraps to the ambient forward interchanger. -/
theorem unwrap₂_tensorator_hom {a b c d : Co Bᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    unwrap₂ (tensorator f g).hom = (tensorator (unwrap₁ f) (unwrap₁ g)).hom := (rfl)

/-- The normalized inverse interchanger unwraps to the ambient inverse interchanger. -/
theorem unwrap₂_tensorator_inv {a b c d : Co Bᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    unwrap₂ (tensorator f g).inv = (tensorator (unwrap₁ f) (unwrap₁ g)).inv := (rfl)

/-- The direct opposite of the ambient cubical tensor's separated word.
Its local hom-functor is `tensorHomFunctorReverse`. The landed `tensoratorNatIso`
identifies it with the native `tensorHomFunctor` in both directions. -/
abbrev rawWord {a b c d : Co Bᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    a ⊠ c ⟶ b ⊠ d :=
  tensorRightMap f c ≫ tensorLeftMap b g

/-- Unwrapping the raw 2-morphism word gives the ambient cubical tensor's word. -/
theorem unwrap₂_rawMap₂ {a b c d : Co Bᵒᵖ}
    {f f' : a ⟶ b} {g g' : c ⟶ d} (η : f ⟶ f') (θ : g ⟶ g') :
    unwrap₂ (tensorRightMap₂ η c ▷ tensorLeftMap b g ≫
        tensorRightMap f' c ◁ tensorLeftMap₂ b θ) =
      tensorLeftMap₂ (unwrap b) (unwrap₂ θ) ▷ tensorRightMap (unwrap₁ f') (unwrap c) ≫
        tensorLeftMap (unwrap b) (unwrap₁ g) ◁ tensorRightMap₂ (unwrap₂ η) (unwrap c) := (rfl)

/-- The opposite identity comparison in the direction from the tensor word to the identity.
With the lax direction of BMS §4.1 this is its inverse. -/
def rawMapId (a b : Co Bᵒᵖ) : rawWord (𝟙 a) (𝟙 b) ≅ 𝟙 (a ⊠ b) :=
  (tensorMapId (unwrap a) (unwrap b)).op2.op.symm

/-- The direct opposite compositor. In BMS §4.1 the input pair is reversed, and the
ambient compositor is inverted before reversing the 2-morphisms. The same rule
applies in the oplax direction used here, since taking inverses exchanges the two conventions. -/
def rawMapComp {a b c d e h : Co Bᵒᵖ} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    rawWord (f₁ ≫ f₂) (g₁ ≫ g₂) ≅ rawWord f₁ g₁ ≫ rawWord f₂ g₂ :=
  (tensorMapComp (unwrap₁ f₂) (unwrap₁ f₁) (unwrap₁ g₂) (unwrap₁ g₁)).op2.op.symm

/-- The raw forward comparison unwraps to the inverse ambient comparison on reversed inputs. -/
theorem unwrap₂_rawMapComp_hom {a b c d e h : Co Bᵒᵖ}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    unwrap₂ (rawMapComp f₁ f₂ g₁ g₂).hom =
      (tensorMapComp (unwrap₁ f₂) (unwrap₁ f₁) (unwrap₁ g₂) (unwrap₁ g₁)).inv := (rfl)

/-- The raw inverse comparison unwraps to the forward ambient comparison on reversed inputs. -/
theorem unwrap₂_rawMapComp_inv {a b c d e h : Co Bᵒᵖ}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    unwrap₂ (rawMapComp f₁ f₂ g₁ g₂).inv =
      (tensorMapComp (unwrap₁ f₂) (unwrap₁ f₁) (unwrap₁ g₂) (unwrap₁ g₁)).hom := (rfl)

/-- The direct opposite compositor is an equality transport when the second left input
is an identity. This is the first opcubical comparison. -/
theorem rawMapComp_id_snd_left {a b d e h : Co Bᵒᵖ} (f : a ⟶ b)
    (g₁ : d ⟶ e) (g₂ : e ⟶ h) :
    rawMapComp f (𝟙 b) g₁ g₂ = eqToIso (by
      simp only [rawWord, tensorLeftMap_comp, tensorRightMap_id,
        Strict.id_comp, Strict.comp_id, Strict.assoc]) := by
  apply Iso.ext
  apply unwrap₂_injective
  simp only [unwrap₂_rawMapComp_hom, eqToIso.hom, unwrap₂_eqToHom]
  change (tensorMapComp (𝟙 _) (unwrap₁ f) (unwrap₁ g₂) (unwrap₁ g₁)).inv = _
  rw [tensorMapComp_id_fst_left]
  rfl

/-- The direct opposite compositor is an equality transport when the first right input
is an identity. This is the second opcubical comparison. -/
theorem rawMapComp_id_fst_right {a b c d h : Co Bᵒᵖ} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
    (g : d ⟶ h) :
    rawMapComp f₁ f₂ (𝟙 d) g = eqToIso (by
      simp only [rawWord, tensorRightMap_comp, tensorLeftMap_id,
        Strict.id_comp, Strict.comp_id, Strict.assoc]) := by
  apply Iso.ext
  apply unwrap₂_injective
  simp only [unwrap₂_rawMapComp_hom, eqToIso.hom, unwrap₂_eqToHom]
  change (tensorMapComp (unwrap₁ f₂) (unwrap₁ f₁) (unwrap₁ g) (𝟙 _)).inv = _
  rw [tensorMapComp_id_snd_right]
  rfl

/-- The unit comparison is compatible with normalization, with its exact unit boundary. -/
theorem normalizedToRaw_mapId (a b : Co Bᵒᵖ) :
    tensorator (𝟙 a) (𝟙 b) ≪≫ rawMapId a b = tensorMapId a b := by
  apply Iso.ext
  dsimp only [Iso.trans]
  rw [tensorator_hom_id_left]
  have h : rawMapId a b = eqToIso (by
      simp only [rawWord, tensorLeftMap_id, tensorRightMap_id, Strict.id_comp]) := by
    apply Iso.ext
    apply unwrap₂_injective
    simp only [eqToIso.hom, unwrap₂_eqToHom]
    change (tensorMapId (unwrap a) (unwrap b)).inv = _
    rw [tensorMapId_inv]
  rw [h]
  simp only [eqToIso.hom, eqToHom_trans, tensorMapId_hom]


/-- For a right input followed by a left input, the raw comparison is the inverse
interchanger with the exact identity boundary transports. The native comparison for
these inputs is `tensorMapComp_id_fst_left` or `tensorMapComp_id_snd_right`. -/
theorem rawMapComp_separated_inv {a b c d : Co Bᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    rawMapComp (𝟙 a) f g (𝟙 d) =
      eqToIso (by rw [Strict.comp_id, Strict.id_comp]) ≪≫ (tensorator f g).symm ≪≫
        eqToIso (by
          simp only [rawWord, tensorLeftMap_id, tensorRightMap_id, Strict.id_comp, Strict.comp_id]) := by
  apply Iso.ext
  apply unwrap₂_injective
  simp only [unwrap₂_rawMapComp_hom, Iso.trans_hom, Iso.symm_hom, unwrap₂_comp,
    eqToIso.hom, unwrap₂_eqToHom, unwrap₂_tensorator_inv]
  change (tensorMapComp (unwrap₁ f) (𝟙 _) (𝟙 _) (unwrap₁ g)).inv = _
  rw [tensorMapComp_separated (unwrap₁ f) (unwrap₁ g)]
  simp only [Iso.trans_inv, eqToIso.inv, Category.assoc]

section Double

/-- Select the fixed-order structure again for the double reversal. -/
local instance : SemistrictMonoidal (Co (Co Bᵒᵖ)ᵒᵖ) := monoidal

/-- The double opposite restores the ordered object tensor. -/
theorem double_tensorObj (a b : Co (Co Bᵒᵖ)ᵒᵖ) :
    unwrap (unwrap (a ⊠ b)) = unwrap (unwrap a) ⊠ unwrap (unwrap b) := (rfl)

/-- The double opposite restores the tensor unit. -/
theorem double_tensorUnit :
    unwrap (unwrap (tensorUnit (B := Co (Co Bᵒᵖ)ᵒᵖ))) = tensorUnit := (rfl)

/-- The double opposite restores left tensoring of 1-morphisms. -/
theorem double_tensorLeftMap (a : Co (Co Bᵒᵖ)ᵒᵖ) {c d : Co (Co Bᵒᵖ)ᵒᵖ} (g : c ⟶ d) :
    unwrap₁ (unwrap₁ (tensorLeftMap a g)) =
      tensorLeftMap (unwrap (unwrap a)) (unwrap₁ (unwrap₁ g)) := (rfl)

/-- The double opposite restores right tensoring of 1-morphisms. -/
theorem double_tensorRightMap {a b : Co (Co Bᵒᵖ)ᵒᵖ} (f : a ⟶ b) (d : Co (Co Bᵒᵖ)ᵒᵖ) :
    unwrap₁ (unwrap₁ (tensorRightMap f d)) =
      tensorRightMap (unwrap₁ (unwrap₁ f)) (unwrap (unwrap d)) := (rfl)

/-- The double opposite restores left tensoring of 2-morphisms. -/
theorem double_tensorLeftMap₂ (a : Co (Co Bᵒᵖ)ᵒᵖ) {c d : Co (Co Bᵒᵖ)ᵒᵖ}
    {g g' : c ⟶ d} (η : g ⟶ g') :
    unwrap₂ (unwrap₂ (tensorLeftMap₂ a η)) =
      tensorLeftMap₂ (unwrap (unwrap a)) (unwrap₂ (unwrap₂ η)) := (rfl)

/-- The double opposite restores right tensoring of 2-morphisms. -/
theorem double_tensorRightMap₂ {a b : Co (Co Bᵒᵖ)ᵒᵖ} {f f' : a ⟶ b}
    (η : f ⟶ f') (d : Co (Co Bᵒᵖ)ᵒᵖ) :
    unwrap₂ (unwrap₂ (tensorRightMap₂ η d)) =
      tensorRightMap₂ (unwrap₂ (unwrap₂ η)) (unwrap (unwrap d)) := (rfl)

/-- The double opposite restores the first ordered tensor word. -/
theorem double_leftThenRight {a b c d : Co (Co Bᵒᵖ)ᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    unwrap₁ (unwrap₁ (tensorLeftMap a g ≫ tensorRightMap f d)) =
      tensorLeftMap (unwrap (unwrap a)) (unwrap₁ (unwrap₁ g)) ≫
        tensorRightMap (unwrap₁ (unwrap₁ f)) (unwrap (unwrap d)) := (rfl)

/-- The double opposite restores the second ordered tensor word. -/
theorem double_rightThenLeft {a b c d : Co (Co Bᵒᵖ)ᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    unwrap₁ (unwrap₁ (tensorRightMap f c ≫ tensorLeftMap b g)) =
      tensorRightMap (unwrap₁ (unwrap₁ f)) (unwrap (unwrap c)) ≫
        tensorLeftMap (unwrap (unwrap b)) (unwrap₁ (unwrap₁ g)) := (rfl)

/-- The double opposite restores the ambient forward tensorator. -/
theorem double_tensorator_hom {a b c d : Co (Co Bᵒᵖ)ᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    unwrap₂ (unwrap₂ (tensorator f g).hom) =
      (tensorator (unwrap₁ (unwrap₁ f)) (unwrap₁ (unwrap₁ g))).hom := (rfl)

/-- The double opposite restores the ambient inverse tensorator. -/
theorem double_tensorator_inv {a b c d : Co (Co Bᵒᵖ)ᵒᵖ} (f : a ⟶ b) (g : c ⟶ d) :
    unwrap₂ (unwrap₂ (tensorator f g).inv) =
      (tensorator (unwrap₁ (unwrap₁ f)) (unwrap₁ (unwrap₁ g))).inv := (rfl)

end Double

end TauCeti.SemistrictMonoidal.Bidual
