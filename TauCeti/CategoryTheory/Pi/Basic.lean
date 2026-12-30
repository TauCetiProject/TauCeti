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
public import Mathlib.Logic.Equiv.Option

/-!
# Products of functors

The equivalence `Pi.boolEquivalence` splits a product indexed by `Bool` into its
`false` and `true` factors, in that order.

For families of functors `G i : A i ⥤ B i`, the product functor `Functor.pi G` is fully faithful
when every `G i` is (`CategoryTheory.Functor.FullyFaithful.pi`), and essentially surjective when
every `G i` is (`CategoryTheory.Functor.essSurj_pi`). A functor to a product category given by
its components is faithful if and only if the components are jointly faithful
(`CategoryTheory.Functor.faithful_pi'_iff`). The automorphism group of an object of a
product category is the product of the automorphism groups of its components
(`CategoryTheory.Pi.autMulEquiv`). Any functor out of a product category sends a tuple of identities
to the identity (`CategoryTheory.Functor.map_pi_id`) and a tuple of composites to the composite of
the images (`CategoryTheory.Functor.map_pi_comp`). Splitting off a coordinate `i : I` via
`Equiv.optionSubtypeNe` and `CategoryTheory.Pi.optionEquivalence` identifies the evaluation functor
`Pi.eval C i` with a composite of equivalences and `Prod.fst` (`CategoryTheory.Pi.evalIso`).
-/

@[expose] public section

namespace CategoryTheory

section

universe v u

variable (C : Bool → Type u) [∀ i, Category.{v} (C i)]

/-- A product of categories indexed by `Bool` is equivalent to the binary product
of the categories at `false` and `true`, in that order.
The construction follows Mathlib's `CategoryTheory.Pi.optionEquivalence`,
with `Bool` in place of `Option J`. -/
@[simps! functor_obj_fst functor_obj_snd functor_map_fst functor_map_snd]
def Pi.boolEquivalence : (∀ i, C i) ≌ C false × C true where
  functor := Functor.prod' (Pi.eval C false) (Pi.eval C true)
  inverse := Functor.pi' (fun i => match i with
    | false => Prod.fst _ _
    | true => Prod.snd _ _)
  unitIso := NatIso.pi' (fun i => match i with
    | false => Iso.refl _
    | true => Iso.refl _)
  counitIso := Iso.refl _

/-- The inverse sends the false component to the false entry of the object tuple. -/
@[simp]
lemma Pi.boolEquivalence_inverse_obj_false (X : C false × C true) :
    (Pi.boolEquivalence C).inverse.obj X false = X.1 := (rfl)

/-- The inverse sends the false component to the false entry of the morphism tuple. -/
@[simp]
lemma Pi.boolEquivalence_inverse_map_false {X Y : C false × C true} (f : X ⟶ Y) :
    (Pi.boolEquivalence C).inverse.map f false = f.1 := (rfl)

/-- The inverse sends the true component to the true entry of the object tuple. -/
@[simp]
lemma Pi.boolEquivalence_inverse_obj_true (X : C false × C true) :
    (Pi.boolEquivalence C).inverse.obj X true = X.2 := (rfl)

/-- The inverse sends the true component to the true entry of the morphism tuple. -/
@[simp]
lemma Pi.boolEquivalence_inverse_map_true {X Y : C false × C true} (f : X ⟶ Y) :
    (Pi.boolEquivalence C).inverse.map f true = f.2 := (rfl)

/-- The forward unit map is the identity at false. -/
@[simp]
lemma Pi.boolEquivalence_unitIso_hom_app_false (X : ∀ i, C i) :
    (Pi.boolEquivalence C).unitIso.hom.app X false = 𝟙 (X false) := (rfl)

/-- The inverse unit map is the identity at false. -/
@[simp]
lemma Pi.boolEquivalence_unitIso_inv_app_false (X : ∀ i, C i) :
    (Pi.boolEquivalence C).unitIso.inv.app X false = 𝟙 (X false) := (rfl)

/-- The forward unit map is the identity at true. -/
@[simp]
lemma Pi.boolEquivalence_unitIso_hom_app_true (X : ∀ i, C i) :
    (Pi.boolEquivalence C).unitIso.hom.app X true = 𝟙 (X true) := (rfl)

/-- The inverse unit map is the identity at true. -/
@[simp]
lemma Pi.boolEquivalence_unitIso_inv_app_true (X : ∀ i, C i) :
    (Pi.boolEquivalence C).unitIso.inv.app X true = 𝟙 (X true) := (rfl)

/-- The forward counit map is the identity on the pair. -/
@[simp]
lemma Pi.boolEquivalence_counitIso_hom_app (X : C false × C true) :
    (Pi.boolEquivalence C).counitIso.hom.app X = 𝟙 X := (rfl)

/-- The inverse counit map is the identity on the pair. -/
@[simp]
lemma Pi.boolEquivalence_counitIso_inv_app (X : C false × C true) :
    (Pi.boolEquivalence C).counitIso.inv.app X = 𝟙 X := (rfl)

end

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

/-! ### Splitting off a coordinate -/

namespace CategoryTheory.Pi

universe w v u

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- Splitting off coordinate `i` writes `Pi.eval C i` as a composite of equivalences and
`Prod.fst`. The natural isomorphism is `CategoryTheory.Pi.evalIso`. -/
theorem optionSubtypeNe_comp_fst_eq_eval (i : I) :
    letI := Classical.decEq I
    ((Pi.equivalenceOfEquiv C (Equiv.optionSubtypeNe i)).inverse ⋙
        (Pi.optionEquivalence _).functor ⋙ Prod.fst _ _) ⋙
      (Pi.eqToEquivalence C (Equiv.optionSubtypeNe_none i)).functor = Pi.eval C i := by
  have h {j k : I} (h : j = k) :
      Pi.eval C j ⋙ (Pi.eqToEquivalence C h).functor = Pi.eval C k := by
    subst h
    rfl
  rw [Pi.optionEquivalence_functor, Pi.equivalenceOfEquiv_inverse]
  -- What stands before the last functor is now `Pi.eval C (Equiv.optionSubtypeNe i none)` by
  -- definition of `Functor.pi'` and `Functor.prod'`. The unfolding is needed because Mathlib states
  -- this only up to isomorphism (`Functor.pi'CompEval`, `Functor.prod'CompFst`), while an equality
  -- describes the components of `evalIso` below.
  exact h _

/-- Splitting off coordinate `i` identifies `Pi.eval C i` with a composite of equivalences and
`Prod.fst`. -/
noncomputable def evalIso (i : I) :
    letI := Classical.decEq I
    ((Pi.equivalenceOfEquiv C (Equiv.optionSubtypeNe i)).inverse ⋙
        (Pi.optionEquivalence _).functor ⋙ Prod.fst _ _) ⋙
      (Pi.eqToEquivalence C (Equiv.optionSubtypeNe_none i)).functor ≅ Pi.eval C i :=
  eqToIso (optionSubtypeNe_comp_fst_eq_eval i)

@[simp]
lemma evalIso_hom_app (i : I) (X : ∀ i, C i) :
    (evalIso i).hom.app X =
      eqToHom (Functor.congr_obj (optionSubtypeNe_comp_fst_eq_eval i) X) := by
  rw [evalIso, eqToIso.hom, eqToHom_app]

@[simp]
lemma evalIso_inv_app (i : I) (X : ∀ i, C i) :
    (evalIso i).inv.app X =
      eqToHom (Functor.congr_obj (optionSubtypeNe_comp_fst_eq_eval i) X).symm := by
  rw [evalIso, eqToIso.inv, eqToHom_app]

end CategoryTheory.Pi
