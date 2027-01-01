/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tensor ideals

A **tensor ideal** of a preadditive category `C` with a monoidal structure is a two-sided morphism
ideal (`TauCeti.MorphismIdeal`) that is in addition closed under whiskering by arbitrary objects
on either side, hence under tensoring with arbitrary morphisms. Tensor ideals are ordered by
inclusion, and the intersection of a set of tensor ideals is a tensor ideal, so they form a
complete lattice.

The kernel `F.kerIdeal` of an additive lax monoidal functor `F` with epimorphic tensorators, out
of a monoidal preadditive category, is a tensor ideal. Indeed, the tensorator `μ` of `F` is natural,
`(F.obj W ◁ F.map f) ≫ μ = μ ≫ F.map (W ◁ f)`, so `μ ≫ F.map (W ◁ f)` depends only on `F.map f`.
If `F.map f = 0`, it is equal to `μ ≫ F.map (W ◁ 0)`, which is zero because whiskering by `W` sends
zero to zero in the source; as `μ` is an epimorphism, `F.map (W ◁ f) = 0`. Whiskering on the right
is similar. A strong monoidal functor has invertible, hence epimorphic, tensorators.

## Main definitions

* `TauCeti.MonoidalIdeal C`: a tensor ideal of the preadditive monoidal category `C`.
* the instance `CompleteLattice (TauCeti.MonoidalIdeal C)`: tensor ideals ordered by inclusion,
  with intersections as infima.
* `CategoryTheory.Functor.kerMonoidalIdeal F`: the kernel of an additive lax monoidal functor `F`
  with epimorphic tensorators, out of a monoidal preadditive category, as a tensor ideal.

## Main results

* `TauCeti.MonoidalIdeal.eq_top_iff_id_tensorUnit_mem`: a tensor ideal is everything exactly when
  it contains the identity of the tensor unit.
* `TauCeti.MonoidalIdeal.eq_zero_of_mem_hom_unit`: if every nonzero endomorphism of the tensor unit
  is invertible, then a tensor ideal other than `⊤` contains none of them.
-/

public section

universe v u v' u'

namespace TauCeti

open CategoryTheory MonoidalCategory

/-- A **tensor ideal** of a monoidal preadditive category `C`: a two-sided morphism ideal which
is closed under whiskering by arbitrary objects on either side. -/
structure MonoidalIdeal (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    extends MorphismIdeal C where
  /-- Left whiskering a member of the ideal stays in the ideal. -/
  whiskerLeft_mem (W : C) {X Y : C} {f : X ⟶ Y} : f ∈ hom X Y → W ◁ f ∈ hom (W ⊗ X) (W ⊗ Y)
  /-- Right whiskering a member of the ideal stays in the ideal. -/
  whiskerRight_mem {X Y : C} {f : X ⟶ Y} (W : C) : f ∈ hom X Y → f ▷ W ∈ hom (X ⊗ W) (Y ⊗ W)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

namespace MonoidalIdeal

theorem toMorphismIdeal_injective :
    Function.Injective (toMorphismIdeal : MonoidalIdeal C → MorphismIdeal C)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Two tensor ideals with the same members are equal. -/
@[ext]
theorem ext {I J : MonoidalIdeal C}
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ I.hom X Y ↔ f ∈ J.hom X Y) : I = J :=
  toMorphismIdeal_injective (MorphismIdeal.ext h)

/-! ### The complete lattice of tensor ideals -/

/-- Tensor ideals are ordered by inclusion. -/
instance : PartialOrder (MonoidalIdeal C) :=
  PartialOrder.lift toMorphismIdeal toMorphismIdeal_injective

/-- The underlying morphism ideals are ordered as the tensor ideals are. -/
@[simp]
theorem toMorphismIdeal_le {I J : MonoidalIdeal C} :
    I.toMorphismIdeal ≤ J.toMorphismIdeal ↔ I ≤ J :=
  Iff.rfl

/-- A tensor ideal is below another exactly when each member of the first is a member of the
second. -/
theorem le_def {I J : MonoidalIdeal C} :
    I ≤ J ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ I.hom X Y → f ∈ J.hom X Y :=
  Iff.rfl

/-- The intersection of a set of tensor ideals is a tensor ideal. -/
instance : InfSet (MonoidalIdeal C) where
  sInf s :=
    { hom X Y := ⨅ I ∈ s, I.hom X Y
      comp_mem_left := by
        intro _ _ _ f _ hg
        simp only [AddSubgroup.mem_iInf] at hg ⊢
        exact fun I hI ↦ I.comp_mem_left f (hg I hI)
      comp_mem_right := by
        intro _ _ _ _ g hf
        simp only [AddSubgroup.mem_iInf] at hf ⊢
        exact fun I hI ↦ I.comp_mem_right g (hf I hI)
      whiskerLeft_mem := by
        intro W _ _ _ hf
        simp only [AddSubgroup.mem_iInf] at hf ⊢
        exact fun I hI ↦ I.whiskerLeft_mem W (hf I hI)
      whiskerRight_mem := by
        intro _ _ _ W hf
        simp only [AddSubgroup.mem_iInf] at hf ⊢
        exact fun I hI ↦ I.whiskerRight_mem W (hf I hI) }

@[simp]
theorem mem_sInf {s : Set (MonoidalIdeal C)} {X Y : C} {f : X ⟶ Y} :
    f ∈ (sInf s).hom X Y ↔ ∀ I ∈ s, f ∈ I.hom X Y :=
  AddSubgroup.mem_iInf.trans <| forall_congr' fun _ ↦ AddSubgroup.mem_iInf

theorem isGLB_sInf (s : Set (MonoidalIdeal C)) : IsGLB s (sInf s) :=
  ⟨fun I hI ↦ le_def.2 fun _ _ _ hf ↦ mem_sInf.1 hf I hI,
    fun _ hJ ↦ le_def.2 fun _ _ _ hf ↦ mem_sInf.2 fun _ hI ↦ le_def.1 (hJ hI) _ hf⟩

/-- Tensor ideals form a complete lattice, with intersections as infima. -/
instance : CompleteLattice (MonoidalIdeal C) :=
  completeLatticeOfInf (MonoidalIdeal C) isGLB_sInf

@[simp]
theorem mem_top {X Y : C} (f : X ⟶ Y) : f ∈ (⊤ : MonoidalIdeal C).hom X Y := by
  rw [← sInf_empty, mem_sInf]
  simp

@[simp]
theorem mem_inf {I J : MonoidalIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (I ⊓ J).hom X Y ↔ f ∈ I.hom X Y ∧ f ∈ J.hom X Y := by
  rw [← sInf_pair, mem_sInf]
  simp

@[simp]
theorem mem_iInf {ι : Sort*} {I : ι → MonoidalIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (⨅ i, I i).hom X Y ↔ ∀ i, f ∈ (I i).hom X Y := by
  rw [← sInf_range, mem_sInf, Set.forall_mem_range]

@[simp]
theorem mem_bot [MonoidalPreadditive C] {X Y : C} {f : X ⟶ Y} :
    f ∈ (⊥ : MonoidalIdeal C).hom X Y ↔ f = 0 := by
  let Z : MonoidalIdeal C :=
    { toMorphismIdeal := ⊥
      whiskerLeft_mem _ {_ _} {_} hf :=
        MorphismIdeal.mem_bot.2 (by simp [MorphismIdeal.mem_bot.1 hf])
      whiskerRight_mem {_ _} {_} _ hf :=
        MorphismIdeal.mem_bot.2 (by simp [MorphismIdeal.mem_bot.1 hf]) }
  refine ⟨fun hf ↦ MorphismIdeal.mem_bot.1 <| le_def.1 (bot_le (a := Z)) f hf,
    by rintro rfl; exact zero_mem _⟩

variable (I : MonoidalIdeal C)

/-- A tensor product of morphisms lies in a tensor ideal as soon as its second factor does. -/
theorem tensorHom_mem_left {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) {g : X₂ ⟶ Y₂}
    (hg : g ∈ I.hom X₂ Y₂) : f ⊗ₘ g ∈ I.hom (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) := by
  rw [tensorHom_def]
  exact I.comp_mem_left _ (I.whiskerLeft_mem Y₁ hg)

/-- A tensor product of morphisms lies in a tensor ideal as soon as its first factor does. -/
theorem tensorHom_mem_right {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} (g : X₂ ⟶ Y₂)
    (hf : f ∈ I.hom X₁ Y₁) : f ⊗ₘ g ∈ I.hom (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) := by
  rw [tensorHom_def]
  exact I.comp_mem_right _ (I.whiskerRight_mem X₂ hf)

variable {I} in
/-- A tensor ideal is everything exactly when it contains the identity of the tensor unit. -/
theorem eq_top_iff_id_tensorUnit_mem : I = ⊤ ↔ 𝟙 (𝟙_ C) ∈ I.hom (𝟙_ C) (𝟙_ C) := by
  refine ⟨fun h ↦ h ▸ mem_top _, fun h ↦ top_le_iff.1 <| le_def.2 fun X Y f _ ↦ ?_⟩
  have hf : f = (λ_ X).inv ≫ (𝟙 (𝟙_ C) ▷ X) ≫ (λ_ X).hom ≫ f := by simp
  rw [hf]
  exact I.comp_mem_left _ (I.comp_mem_right _ (I.whiskerRight_mem X h))

variable {I} in
/-- If every nonzero endomorphism of the tensor unit is invertible, then a tensor ideal other than
`⊤` contains no nonzero endomorphism of the tensor unit. -/
theorem eq_zero_of_mem_hom_unit (hC : ∀ a : 𝟙_ C ⟶ 𝟙_ C, a ≠ 0 → IsIso a) (hI : I ≠ ⊤)
    {a : 𝟙_ C ⟶ 𝟙_ C} (ha : a ∈ I.hom (𝟙_ C) (𝟙_ C)) : a = 0 := by
  by_contra h0
  have := hC a h0
  refine hI (eq_top_iff_id_tensorUnit_mem.2 ?_)
  rw [← IsIso.hom_inv_id a]
  exact I.comp_mem_right _ ha

end MonoidalIdeal

end TauCeti

namespace CategoryTheory.Functor

open MonoidalCategory TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]

/-- The **kernel** of an additive lax monoidal functor `F` with epimorphic tensorators, out of a
monoidal preadditive category, as a tensor ideal: the morphisms that `F` sends to zero. -/
def kerMonoidalIdeal (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]
    [∀ X Y : C, Epi (LaxMonoidal.μ F X Y)] : MonoidalIdeal C where
  toMorphismIdeal := F.kerIdeal
  whiskerLeft_mem W {_ _} {f} hf := by
    rw [mem_kerIdeal_hom] at hf ⊢
    calc F.map (W ◁ f) = F.map (W ◁ 0) := by
          rw [← cancel_epi (LaxMonoidal.μ F W _)]
          simp only [← LaxMonoidal.μ_natural_right, hf, F.map_zero]
      _ = 0 := by simp
  whiskerRight_mem {X Y} {f} W hf := by
    rw [mem_kerIdeal_hom] at hf ⊢
    calc F.map (f ▷ W) = F.map ((0 : X ⟶ Y) ▷ W) := by
          rw [← cancel_epi (LaxMonoidal.μ F _ W)]
          simp only [← LaxMonoidal.μ_natural_left, hf, F.map_zero]
      _ = 0 := by simp

/-- The underlying morphism ideal of `F.kerMonoidalIdeal` is `F.kerIdeal`. -/
@[simp]
theorem kerMonoidalIdeal_toMorphismIdeal (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]
    [∀ X Y : C, Epi (LaxMonoidal.μ F X Y)] :
    F.kerMonoidalIdeal.toMorphismIdeal = F.kerIdeal :=
  (rfl)

end CategoryTheory.Functor
