/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Monoidal.Grp.OfMap

/-!
# Monoid objects

This file provides general-purpose facts about monoid objects, their monomorphisms, and their
commutativity.

## Main declarations

* `CategoryTheory.Mon.mono_of_mono_hom`: monicity of an underlying morphism implies monicity of
  the morphism of monoid objects.
* `CategoryTheory.Mon.mono_of_mono_left`: the corresponding reflection for monoid objects in a
  slice category.
* `CategoryTheory.Mon.eqToHom_hom`: the underlying morphism of an `eqToHom` between monoid objects
  is an `eqToHom`; `TauCeti.commMon_eqToHom_hom_hom` is the version for commutative monoid objects.
* `TauCeti.isCommMonObj_of_grp_iso`: commutativity of a group object is preserved by isomorphism.
* `TauCeti.isCommMonObj_of_mono`: a monoid subobject of a commutative monoid object is commutative.
* `CategoryTheory.Functor.isCommMonObj_obj_iff_map_braiding_comp_mul_eq`: along a braided monoidal
  functor `F`, the monoid object `F.obj M` is commutative exactly when `F` identifies the
  multiplication of `M` with its composite with the braiding.
* `TauCeti.monObj_eq_of_mono`: a monomorphism admits at most one compatible monoid structure.
* `TauCeti.isMonHom_of_comp_mono`: a morphism whose composite with a monomorphic homomorphism is a
  homomorphism is itself a homomorphism.
* `CategoryTheory.MonObj.isMonHom_one`: the unit of a monoid object is a monoid homomorphism
  from the trivial monoid on the tensor unit.
* `CategoryTheory.MonObj.isMonHom_mul`: the multiplication of a commutative monoid object is a
  monoid homomorphism.
* `CategoryTheory.MonObj.tensorHom_whisker_one_comp_mul`: a monoid homomorphism out of `M ⊗ N`
  is the product of its restrictions along `m ↦ m ⊗ 1` and `n ↦ 1 ⊗ n`.
* `CategoryTheory.MonObj.braiding_inv_whiskerRight_mul`: in a commutative monoid object, a
  scalar `f a` may multiply on either side.
* `CategoryTheory.MonObj.mul_assoc_of_tensorHom_comp_eq`: a multiplication descended from a
  monoid object along a morphism with epimorphic tensor cube is associative.
* `CategoryTheory.MonObj.eq_whiskerRight_comp_mul_of_whiskerRight_comp_mul`,
  `CategoryTheory.MonObj.eq_whiskerLeft_comp_mul_of_whiskerLeft_comp_mul`: an endomorphism commuting
  with right, or left, multiplication is determined by its composite with the unit.
* `CategoryTheory.MonObj.one_eq_zero_iff`, `CategoryTheory.MonObj.mul_eq_zero_iff`: the unit, or the
  multiplication, of a monoid object is zero exactly when the object is.
* `CategoryTheory.NatTrans.isMonHom_app_obj`, `isMonHom_app_id` and `isMonHom_app_comp`:
  components of monoidal transformations preserve the transported monoid structures, including
  the cases of the identity and a composite.
* `CategoryTheory.Adjunction.isMonHom_unit_app`: the unit of a monoidal adjunction with strong
  monoidal left adjoint is a homomorphism at each monoid object.
* `CategoryTheory.Adjunction.isMonHom_homEquiv_iff`: along a monoidal adjunction `F ⊣ G`, the
  transpose `M ⟶ G N` of a morphism `F M ⟶ N` is a monoid homomorphism exactly when the
  morphism is compatible with the unit and multiplication of `M` transported by the oplax
  structure of `F`. This holds without the oplax structure of `F` being invertible.
-/

public section

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mon

universe u v

/-- A morphism of monoid objects is monic if its underlying morphism is monic. -/
instance (priority := 900) mono_of_mono_hom {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {M N : Mon C} (f : M ⟶ N) [hf : Mono f.hom] : Mono f :=
  -- The forgetful functor maps `f` to `f.hom` by definition.
  (Mon.forget C).mono_of_mono_map hf

/-- A morphism of monoid objects over a base is monic if its underlying morphism is monic. -/
instance (priority := 900) mono_of_mono_left {C : Type u} [Category.{v} C] {X : C}
    [MonoidalCategory (Over X)] {M N : Mon (Over X)} (f : M ⟶ N)
    [Mono f.hom.left] : Mono f := by
  have := Over.mono_of_mono_left f.hom
  exact mono_of_mono_hom f

/-- The underlying morphism of a transport along an equality of monoid objects is the transport
along the induced equality of underlying objects. -/
@[simp]
theorem eqToHom_hom {C : Type u} [Category.{v} C] [MonoidalCategory C] {M N : Mon C} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg Mon.X h) := by
  subst h
  rfl

end CategoryTheory.Mon

namespace TauCeti

universe u v

/-- A monomorphism into a monoid object admits at most one compatible monoid structure. -/
theorem monObj_eq_of_mono
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {H G : C} [MonObj G] (i : H ⟶ G) [Mono i] (a b : MonObj H)
    (ha : @IsMonHom _ _ _ H G a inferInstance i)
    (hb : @IsMonHom _ _ _ H G b inferInstance i) : a = b := by
  apply MonObj.ext
  apply (cancel_mono i).1
  exact ha.mul_hom.trans hb.mul_hom.symm

/-- A morphism of monoid objects whose composite with a monomorphic homomorphism is a homomorphism
is itself a homomorphism. -/
theorem isMonHom_of_comp_mono {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {M N P : C} [MonObj M] [MonObj N] [MonObj P] (f : M ⟶ N) (g : N ⟶ P) [Mono g] [IsMonHom g]
    [IsMonHom (f ≫ g)] : IsMonHom f where
  one_hom := (cancel_mono g).1 (by rw [Category.assoc, IsMonHom.one_hom, IsMonHom.one_hom])
  mul_hom := (cancel_mono g).1 (by
    rw [Category.assoc, IsMonHom.mul_hom (f ≫ g), Category.assoc, IsMonHom.mul_hom,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom])

/-- Commutativity of a group object is preserved under isomorphism. -/
theorem isCommMonObj_of_grp_iso
    {C : Type u} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {G H : Grp C} (e : G ≅ H) (hG : IsCommMonObj G.X) : IsCommMonObj H.X := by
  let _ := hG
  constructor
  apply (cancel_mono e.inv.hom.hom).1
  simp only [Category.assoc, IsMonHom.mul_hom]
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality]
  simp only [Category.assoc, IsCommMonObj.mul_comm]

/-- A subobject of a commutative monoid object is commutative whenever its inclusion is a
homomorphism. -/
theorem isCommMonObj_of_mono
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B] [IsCommMonObj B]
    (i : A ⟶ B) [Mono i] [IsMonHom i] : IsCommMonObj A where
  mul_comm := by
    apply (cancel_mono i).1
    simp [IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc]

/-- The morphism of underlying objects of an `eqToHom` between commutative monoid objects is an
`eqToHom`. -/
theorem commMon_eqToHom_hom_hom
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A B : CommMon C} (h : A = B) (h' : A.X = B.X) :
    (eqToHom h).hom.hom = eqToHom h' := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, CommMon.id_hom]

end TauCeti

namespace CategoryTheory.Functor

open MonoidalCategory
open scoped Obj

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- Along a braided monoidal functor `F`, the image `F.obj M` of a monoid object is commutative
exactly when `F` does not distinguish the multiplication of `M` from its composite with the
braiding. So a family of braided monoidal functors which is jointly faithful detects
commutativity. -/
theorem isCommMonObj_obj_iff_map_braiding_comp_mul_eq (F : C ⥤ D) [F.Braided] (M : C)
    [MonObj M] :
    IsCommMonObj (F.obj M) ↔ F.map ((β_ M M).hom ≫ μ[M]) = F.map μ[M] := by
  -- The multiplication of `F.obj M` is `μ_F ≫ F.map μ[M]`, and `F` carries the braiding of `M`
  -- to that of `F.obj M` through the comparison `μ_F`, which is invertible.
  rw [← cancel_epi (LaxMonoidal.μ F M M), F.map_comp, LaxBraided.braided_assoc,
    ← Functor.obj.μ_def]
  exact ⟨fun h ↦ h.mul_comm, fun h ↦ ⟨h⟩⟩

end CategoryTheory.Functor

namespace CategoryTheory.MonObj

open MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (M : C) [MonObj M]

/-- The unit `𝟙_ C ⟶ M` of a monoid object is a monoid homomorphism, for the trivial monoid
structure on the tensor unit. -/
instance isMonHom_one : IsMonHom η[M] where
  mul_hom := by
    rw [MonObj.mul_def, tensorHom_def', Category.assoc, one_mul, leftUnitor_naturality]

/-- The multiplication `M ⊗ M ⟶ M` of a commutative monoid object is a monoid homomorphism. -/
instance isMonHom_mul [BraidedCategory C] [IsCommMonObj M] : IsMonHom μ[M] where
  one_hom := by
    have h := IsMonHom.mul_hom η[M]
    simp only [MonObj.mul_def] at h
    rw [tensorObj.one_def, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  mul_hom := by
    rw [tensorObj.mul_def, Category.assoc, mul_mul_mul_comm]

section TensorHom

variable {M N T : C} [MonObj T]

/-- Multiplying `f m` by `g 1` gives `f m`, for a monoid homomorphism `g`. -/
@[reassoc]
theorem whiskerLeft_one_tensorHom_mul [MonObj N] (f : M ⟶ T) (g : N ⟶ T) [IsMonHom g] :
    M ◁ η[N] ≫ (f ⊗ₘ g) ≫ μ[T] = (ρ_ M).hom ≫ f := by
  simp only [tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc, IsMonHom.one_hom]
  rw [whisker_exchange_assoc]
  simp

/-- Multiplying `f 1` by `g n` gives `g n`, for a monoid homomorphism `f`. -/
@[reassoc]
theorem whiskerRight_one_tensorHom_mul [MonObj M] (f : M ⟶ T) (g : N ⟶ T) [IsMonHom f] :
    η[M] ▷ N ≫ (f ⊗ₘ g) ≫ μ[T] = (λ_ N).hom ≫ g := by
  simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, IsMonHom.one_hom]
  rw [← whisker_exchange_assoc]
  simp

/-- In `M ⊗ N`, the product of `m ⊗ 1` and `1 ⊗ n` is `m ⊗ n`. -/
@[reassoc]
theorem whiskerLeft_one_tensorHom_whiskerRight_one_mul [BraidedCategory C] [MonObj M]
    [MonObj N] : (M ◁ η[N] ⊗ₘ η[M] ▷ N) ≫ μ[M ⊗ N] = (ρ_ M).hom ⊗ₘ (λ_ N).hom := by
  rw [tensorObj.mul_def, ← id_tensorHom, ← tensorHom_id, tensorμ_natural_assoc]
  simp only [tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, mul_one, one_mul, tensorμ,
    braiding_tensorUnit_left]
  monoidal

/-- A monoid homomorphism `h` out of `M ⊗ N` is the product of `m ↦ h (m ⊗ 1)` and
`n ↦ h (1 ⊗ n)`. -/
theorem tensorHom_whisker_one_comp_mul [BraidedCategory C] [MonObj M] [MonObj N]
    (h : M ⊗ N ⟶ T) [IsMonHom h] :
    ((((ρ_ M).inv ≫ M ◁ η[N]) ≫ h) ⊗ₘ (((λ_ N).inv ≫ η[M] ▷ N) ≫ h)) ≫ μ[T] = h := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
    ← IsMonHom.mul_hom, whiskerLeft_one_tensorHom_whiskerRight_one_mul_assoc]
  simp

/-- Multiplying by `f a` on the left or on the right agrees in a commutative monoid object. -/
theorem braiding_inv_whiskerRight_mul [BraidedCategory C] {A B : C} [MonObj B] [IsCommMonObj B]
    (f : A ⟶ B) : (β_ A B).inv ≫ f ▷ B ≫ μ = B ◁ f ≫ μ := by
  rw [← BraidedCategory.braiding_inv_naturality_right_assoc, IsCommMonObj.mul_comm']

/-- A multiplication `m` on `Q` that is compatible with the multiplication of a monoid object `G`
along `p : G ⟶ Q`, in the sense that `(p ⊗ₘ p) ≫ m = μ ≫ p`, is associative when `(p ⊗ₘ p) ⊗ₘ p`
is an epimorphism. -/
theorem mul_assoc_of_tensorHom_comp_eq {G Q : C} [MonObj G] (p : G ⟶ Q) [Epi ((p ⊗ₘ p) ⊗ₘ p)]
    {m : Q ⊗ Q ⟶ Q} (hm : (p ⊗ₘ p) ≫ m = μ[G] ≫ p) :
    m ▷ Q ≫ m = (α_ Q Q Q).hom ≫ Q ◁ m ≫ m := by
  apply (cancel_epi ((p ⊗ₘ p) ⊗ₘ p)).mp
  -- both sides descend the corresponding side of the associativity law of `G`
  have hl : ((p ⊗ₘ p) ⊗ₘ p) ≫ m ▷ Q ≫ m = μ[G] ▷ G ≫ μ[G] ≫ p := by
    rw [tensorHom_comp_whiskerRight_assoc, hm, ← whiskerRight_comp_tensorHom_assoc, hm]
  have hr : ((p ⊗ₘ p) ⊗ₘ p) ≫ (α_ Q Q Q).hom ≫ Q ◁ m ≫ m =
      (α_ G G G).hom ≫ G ◁ μ[G] ≫ μ[G] ≫ p := by
    rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, hm,
      ← whiskerLeft_comp_tensorHom_assoc, hm]
  rw [hl, hr, MonObj.mul_assoc_assoc]

end TensorHom

section Endomorphism

variable {Q : C} [MonObj Q]

/-- An endomorphism of a monoid object commuting with right multiplication is left multiplication
by its composite with the unit. -/
theorem eq_whiskerRight_comp_mul_of_whiskerRight_comp_mul {g : Q ⟶ Q}
    (hg : g ▷ Q ≫ μ[Q] = μ[Q] ≫ g) : g = (λ_ Q).inv ≫ (η[Q] ≫ g) ▷ Q ≫ μ[Q] := by
  rw [comp_whiskerRight, Category.assoc, hg, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- An endomorphism of a monoid object commuting with left multiplication is right multiplication
by its composite with the unit. -/
theorem eq_whiskerLeft_comp_mul_of_whiskerLeft_comp_mul {g : Q ⟶ Q}
    (hg : Q ◁ g ≫ μ[Q] = μ[Q] ≫ g) : g = (ρ_ Q).inv ≫ Q ◁ (η[Q] ≫ g) ≫ μ[Q] := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, MonObj.mul_one_assoc,
    Iso.inv_hom_id_assoc]

end Endomorphism

section Zero

variable {Q : C} [MonObj Q] [Preadditive C] [MonoidalPreadditive C]

/-- The unit of a monoid object is zero exactly when the object is zero. -/
theorem one_eq_zero_iff : η[Q] = 0 ↔ Limits.IsZero Q := by
  refine ⟨fun h0 => (Limits.IsZero.iff_id_eq_zero Q).2 ?_, fun hQ => hQ.eq_of_tgt _ _⟩
  rw [← Iso.inv_hom_id (λ_ Q), ← MonObj.one_mul, h0]
  simp

omit [MonoidalPreadditive C] in
/-- The multiplication of a monoid object is zero exactly when the object is zero. -/
theorem mul_eq_zero_iff : μ[Q] = 0 ↔ Limits.IsZero Q := by
  refine ⟨fun h0 => (Limits.IsZero.iff_id_eq_zero Q).2 ?_, fun hQ => hQ.eq_of_tgt _ _⟩
  rw [← Iso.inv_hom_id (λ_ Q), ← MonObj.one_mul, h0]
  simp

end Zero

end CategoryTheory.MonObj

namespace CategoryTheory.NatTrans

open MonoidalCategory MonObj Functor.LaxMonoidal
open scoped Obj

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

/-- The component at a monoid object `A` of a monoidal transformation of lax monoidal functors is
a morphism of the transported monoid objects. -/
instance isMonHom_app_obj {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (e : F ⟶ G)
    [NatTrans.IsMonoidal e] (A : C) [MonObj A] : IsMonHom (e.app A) :=
  e.isMonHom_app (one := η[A]) (mul := μ[A]) (by rw [Functor.obj.η_def])
    (by rw [Functor.obj.μ_def]) (by rw [Functor.obj.η_def]) (by rw [Functor.obj.μ_def])

/-- The component at a monoid object of a monoidal transformation into the identity functor is a
morphism of monoid objects. The target carries its own monoid structure. -/
theorem isMonHom_app_id {H : C ⥤ C} [H.LaxMonoidal] (e : H ⟶ 𝟭 C) [NatTrans.IsMonoidal e]
    (A : C) [MonObj A] : IsMonHom (M := H.obj A) (N := A) (e.app A) := by
  exact e.isMonHom_app (one := η[A]) (mul := μ[A]) (hG := ‹MonObj A›)
    (by rw [Functor.obj.η_def]) (by rw [Functor.obj.μ_def])
    (by rw [id_ε, Functor.id_map, Category.id_comp])
    (by rw [id_μ, Functor.id_map, Category.id_comp])

/-- The component at a monoid object of a monoidal transformation into a composite `F ⋙ G` is a
morphism of monoid objects. The target carries the structure transported by `F`, then by `G`. -/
theorem isMonHom_app_comp {F : C ⥤ D} [F.LaxMonoidal] {G : D ⥤ E} [G.LaxMonoidal] {H : C ⥤ E}
    [H.LaxMonoidal] (e : H ⟶ F ⋙ G) [NatTrans.IsMonoidal e] (A : C) [MonObj A] :
    IsMonHom (M := H.obj A) (N := G.obj (F.obj A)) (e.app A) := by
  exact e.isMonHom_app (one := η[A]) (mul := μ[A])
    (hG := Functor.monObjObj (F := G) (F.obj A))
    (by rw [Functor.obj.η_def]) (by rw [Functor.obj.μ_def])
    (by
      rw [Functor.obj.η_def (F := G) (X := F.obj A),
        Functor.obj.η_def (F := F) (X := A), comp_ε, Functor.comp_map,
        Functor.map_comp, Category.assoc])
    (by
      rw [Functor.obj.μ_def (F := G) (X := F.obj A),
        Functor.obj.μ_def (F := F) (X := A), comp_μ, Functor.comp_map,
        Functor.map_comp, Category.assoc])

end CategoryTheory.NatTrans

namespace CategoryTheory.Adjunction

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Obj

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The unit of a monoidal adjunction with strong monoidal left adjoint is a homomorphism of monoid
objects at each monoid object. -/
instance isMonHom_unit_app {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Monoidal] [G.LaxMonoidal]
    [adj.IsMonoidal] (A : C) [MonObj A] :
    IsMonHom (M := A) (N := G.obj (F.obj A)) (adj.unit.app A) where
  one_hom := by
    rw [Functor.obj.η_def, Functor.obj.η_def, ← adj.unit_app_unit_comp_map_η, Category.assoc,
      ← G.map_comp, Functor.Monoidal.η_ε_assoc, adj.unit_naturality]
  mul_hom := by
    rw [Functor.obj.μ_def, Functor.obj.μ_def, ← adj.unit_app_tensor_comp_map_δ_assoc,
      ← G.map_comp, Functor.Monoidal.δ_μ_assoc, adj.unit_naturality]

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.OplaxMonoidal] [G.LaxMonoidal]
  [adj.IsMonoidal]

/-- Along a monoidal adjunction `F ⊣ G`, the transpose `M ⟶ G N` of a morphism `φ : F M ⟶ N`
is a monoid homomorphism, for the monoid structure on `G N` induced by the lax monoidal functor
`G`, exactly when `φ` carries the image under `F` of the unit and the multiplication of `M` to
the unit and the multiplication of `N`, through the oplax comparisons of `F`. -/
theorem isMonHom_homEquiv_iff {M : C} {N : D} [MonObj M] [MonObj N] (φ : F.obj M ⟶ N) :
    IsMonHom (adj.homEquiv _ _ φ) ↔
      F.map η[M] ≫ φ = Functor.OplaxMonoidal.η F ≫ η[N] ∧
        F.map μ[M] ≫ φ = δ F M M ≫ (φ ⊗ₘ φ) ≫ μ[N] := by
  rw [← (adj.homEquiv _ _).injective.eq_iff, ← (adj.homEquiv _ _).injective.eq_iff,
    homEquiv_η_comp, homEquiv_δ_comp_tensorHom_comp, homEquiv_naturality_left,
    homEquiv_naturality_left]
  exact ⟨fun h ↦ ⟨h.one_hom, h.mul_hom⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end CategoryTheory.Adjunction
