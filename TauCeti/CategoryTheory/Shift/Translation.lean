/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.Data.Finsupp.Order
import TauCeti.Data.Finsupp.Multiset

/-!
# Translation of functors on a preordered additive monoid

Let `Γ` be a preordered additive commutative monoid, regarded as a category through its order. A
functor `F : Γ ⥤ C` is a `Γ`-indexed filtered system in `C`, and it can be translated: `F⟦v⟧` is
the system `d ↦ F (d + v)`. The translations form an additive action of `Γ` on `Γ ⥤ C`, that is, a
shift in the sense of `CategoryTheory.HasShift`; for `Γ = ℤ` this is the reindexing of a
filtration. The shift is not a global instance, because functor categories may carry other shifts.

For `Γ = σ →₀ ℤ` every relation `a ≤ b` is a composite of unit steps `d ≤ d + single i 1`. Hence a
multiplicative property of morphisms which holds for the unit steps holds for every morphism.

## Main declarations

* `CategoryTheory.Functor.translation`: translation by `v`, as a functor `Γ ⥤ Γ`.
* `CategoryTheory.Functor.translationShift`: the shift of `Γ ⥤ C` by `Γ` given by translation.
* `CategoryTheory.MorphismProperty.of_forall_single`: a multiplicative property of morphisms of
  the poset `σ →₀ ℤ` holds everywhere if it holds for the unit steps.
-/

public section

namespace CategoryTheory

universe w v u

namespace Functor

section

variable {Γ : Type w} [AddCommMonoid Γ] [Preorder Γ] [AddRightMono Γ]

/-- Translation by `v` on a preordered additive commutative monoid, as a functor. -/
@[expose, simps! obj]
def translation (v : Γ) : Γ ⥤ Γ :=
  Monotone.functor (f := fun d ↦ d + v) fun _ _ h ↦ add_le_add_left h v

variable {C : Type u} [Category.{v} C]

omit [Preorder Γ] [AddRightMono Γ] in
private theorem add_add_eq (d v w : Γ) : d + (v + w) = d + w + v := by
  rw [add_comm v w, add_assoc]

omit [AddCommMonoid Γ] [AddRightMono Γ] in
/-- In a preorder any two parallel morphisms agree, so a functor out of it is natural with respect
to all equalities of objects. -/
private theorem map_comp_eqToHom (F : Γ ⥤ C) {a b a' b' : Γ} (f : a ⟶ b) (g : a' ⟶ b')
    (ha : a = a') (hb : b = b') :
    F.map f ≫ eqToHom (congrArg F.obj hb) = eqToHom (congrArg F.obj ha) ≫ F.map g := by
  subst ha hb
  simp [Subsingleton.elim f g]

variable (Γ C)

/-- The shift of the category of functors `Γ ⥤ C` by translation: `F⟦v⟧` is `d ↦ F (d + v)`. -/
@[expose, instance_reducible]
def translationShift : HasShift (Γ ⥤ C) Γ :=
  hasShiftMk _ _
    { F v := (whiskeringLeft Γ Γ C).obj (translation v)
      zero := NatIso.ofComponents
        (fun F ↦ NatIso.ofComponents (fun d ↦ eqToIso (congrArg F.obj (add_zero d)))
          fun f ↦ by exact map_comp_eqToHom F _ _ (add_zero _) (add_zero _))
        fun f ↦ by
          ext d
          exact eqToHom_naturality f.app (add_zero d)
      add v w := NatIso.ofComponents
        (fun F ↦ NatIso.ofComponents (fun d ↦ eqToIso (congrArg F.obj (by exact add_add_eq d v w)))
          fun f ↦ by
            exact map_comp_eqToHom F _ _ (add_add_eq _ v w) (add_add_eq _ v w))
        fun f ↦ by
          ext d
          exact eqToHom_naturality f.app (add_add_eq d v w)
      assoc_hom_app _ _ _ F := by
        ext d
        simp [eqToHom_app]
      zero_add_hom_app _ F := by
        ext d
        simp [eqToHom_app]
      add_zero_hom_app _ F := by
        ext d
        simp [eqToHom_app] }

variable {Γ C}

/-- For the translation shift, the comparison `F⟦0⟧ ≅ F` is given by the maps of `F`. -/
theorem translationShift_shiftFunctorZero_hom_app_app (F : Γ ⥤ C) {d : Γ} (f : d + 0 ⟶ d) :
    letI := translationShift Γ C
    ((shiftFunctorZero (Γ ⥤ C) Γ).hom.app F).app d = F.map f := by
  have h := map_comp_eqToHom F f (𝟙 d) (add_zero d) rfl
  rw [eqToHom_refl, Category.comp_id, F.map_id, Category.comp_id] at h
  exact h.symm

/-- For the translation shift, the comparison `F⟦v + w⟧ ≅ F⟦v⟧⟦w⟧` is given by the maps of `F`. -/
theorem translationShift_shiftFunctorAdd_hom_app_app (F : Γ ⥤ C) {v w d : Γ}
    (f : d + (v + w) ⟶ d + w + v) :
    letI := translationShift Γ C
    ((shiftFunctorAdd (Γ ⥤ C) v w).hom.app F).app d = F.map f := by
  have h := map_comp_eqToHom F f (𝟙 _) (add_add_eq d v w) rfl
  rw [eqToHom_refl, Category.comp_id, F.map_id, Category.comp_id] at h
  exact h.symm

end

end Functor

namespace MorphismProperty

/-- A multiplicative property of morphisms of the poset `σ →₀ ℤ` which holds for all unit steps
`d ⟶ d + single i 1` holds for every morphism. -/
theorem of_forall_single {σ : Type w} (W : MorphismProperty (σ →₀ ℤ)) [W.IsMultiplicative]
    (h : ∀ (i : σ) {d d' : σ →₀ ℤ} (f : d ⟶ d'), d' = d + Finsupp.single i 1 → W f)
    {a b : σ →₀ ℤ} (f : a ⟶ b) : W f := by
  obtain ⟨m, rfl⟩ : ∃ m : σ →₀ ℕ, b = a + m.mapRange Nat.cast Nat.cast_zero := by
    refine ⟨(b - a).mapRange Int.toNat Int.toNat_zero, ?_⟩
    ext i
    have : a i ≤ b i := leOfHom f i
    simp only [add_apply, Finsupp.mapRange_apply, sub_apply]
    lia
  induction m using Finsupp.induction_add_single_one with
  | zero => exact W.of_eq (W.id_mem a) rfl (by simp) (Subsingleton.elim _ _)
  | add_single_one i m ih =>
    have e : a + (m + Finsupp.single i 1).mapRange Nat.cast Nat.cast_zero =
        a + m.mapRange Nat.cast Nat.cast_zero + Finsupp.single i (1 : ℤ) := by
      rw [Finsupp.mapRange_add Nat.cast_add, Finsupp.mapRange_single, Nat.cast_one, add_assoc]
    have h₁ : a ≤ a + m.mapRange Nat.cast Nat.cast_zero :=
      le_add_of_nonneg_right fun i ↦ by simp
    have h₂ : a + m.mapRange Nat.cast Nat.cast_zero ≤
        a + (m + Finsupp.single i 1).mapRange Nat.cast Nat.cast_zero :=
      e ▸ le_add_of_nonneg_right (by simp)
    rw [Subsingleton.elim f (homOfLE h₁ ≫ homOfLE h₂)]
    exact W.comp_mem _ _ (ih _) (h i _ e)

end MorphismProperty

end CategoryTheory
