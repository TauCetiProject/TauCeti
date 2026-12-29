/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly

/-!
# Products of functors

For families of functors `G i : A i ⥤ B i`, the product functor `Functor.pi G` is fully faithful
when every `G i` is (`CategoryTheory.Functor.FullyFaithful.pi`), and essentially surjective when
every `G i` is (`CategoryTheory.Functor.essSurj_pi`). A functor to a product category given by
its components is faithful if and only if the components are jointly faithful
(`CategoryTheory.Functor.faithful_pi'_iff`). The automorphism group of an object of a
product category is the product of the automorphism groups of its components
(`CategoryTheory.Pi.autMulEquiv`). Any functor out of a product category sends a tuple of
identities to the identity (`CategoryTheory.Functor.map_pi_id`) and a tuple of composites to the
composite of the images (`CategoryTheory.Functor.map_pi_comp`).
-/

@[expose] public section

namespace CategoryTheory

variable {I : Type*} {A B : I → Type*} [∀ i, Category (A i)] [∀ i, Category (B i)]

/-- The product of fully faithful functors is fully faithful. -/
def Functor.FullyFaithful.pi {G : ∀ i, A i ⥤ B i} (hG : ∀ i, (G i).FullyFaithful) :
    (Functor.pi G).FullyFaithful where
  preimage φ i := (hG i).preimage (φ i)
  map_preimage φ := funext fun i ↦ (hG i).map_preimage (φ i)
  preimage_map φ := funext fun i ↦ (hG i).preimage_map (φ i)

/-- The product of essentially surjective functors is essentially surjective. -/
instance Functor.essSurj_pi (G : ∀ i, A i ⥤ B i) [∀ i, (G i).EssSurj] :
    (Functor.pi G).EssSurj where
  mem_essImage Y :=
    ⟨fun i ↦ (G i).objPreimage (Y i), ⟨Pi.isoMk fun i ↦ (G i).objObjPreimageIso (Y i)⟩⟩

/-- A functor to an indexed product of categories, given by its components, is faithful if and only
if the components are jointly faithful. -/
theorem Functor.faithful_pi'_iff {C : Type*} [Category* C] (F : ∀ i, C ⥤ A i) :
    (Functor.pi' F).Faithful ↔ JointlyFaithful F where
  mp _ := ⟨fun h ↦ (Functor.pi' F).map_injective (by ext i; simpa using h i)⟩
  mpr hF := ⟨fun h ↦ hF.map_injective fun i ↦ by simpa using congrFun h i⟩

variable {D : Type*} [Category* D] (Φ : (∀ i, A i) ⥤ D)

/-- A functor out of a product category sends the tuple of identities, which is the identity of
the tuple, to the identity. -/
@[simp]
theorem Functor.map_pi_id (X : ∀ i, A i) : Φ.map (fun i ↦ 𝟙 (X i)) = 𝟙 (Φ.obj X) :=
  Φ.map_id X

/-- A functor out of a product category sends the tuple of composites, which is the composite of
the tuples, to the composite of the images. -/
@[simp, reassoc]
theorem Functor.map_pi_comp {X Y Z : ∀ i, A i} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    Φ.map (fun i ↦ f i ≫ g i) = Φ.map f ≫ Φ.map g :=
  Φ.map_comp f g

end CategoryTheory

end

/-! ### Automorphisms in a product category

`Pi.autMulEquiv` is not exposed: it is computed by `Pi.autMulEquiv_apply_asIso` and
`Pi.autMulEquiv_symm_apply_asIso`. -/

public section

namespace CategoryTheory

variable {I : Type*} {A : I → Type*} [∀ i, Category (A i)]

/-- The automorphisms of an object `X` of a product category are the families of automorphisms of
its components `X i`. -/
def Pi.autMulEquiv (X : ∀ i, A i) : Aut X ≃* ∀ i, Aut (X i) where
  toFun e i := .of (Pi.isoApp e.asIso i)
  invFun e := .of (Pi.isoMk fun i ↦ (e i).asIso)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The components of the family of automorphisms of an automorphism `e` are its components. -/
@[simp]
lemma Pi.autMulEquiv_apply_asIso (X : ∀ i, A i) (e : Aut X) (i : I) :
    (Pi.autMulEquiv X e i).asIso = Pi.isoApp e.asIso i :=
  (rfl)

/-- The automorphism with a given family of automorphisms as components. -/
@[simp]
lemma Pi.autMulEquiv_symm_apply_asIso (X : ∀ i, A i) (e : ∀ i, Aut (X i)) :
    ((Pi.autMulEquiv X).symm e).asIso = Pi.isoMk fun i ↦ (e i).asIso :=
  (rfl)

end CategoryTheory
