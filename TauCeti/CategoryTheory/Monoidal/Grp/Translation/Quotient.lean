/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.CategoryTheory.EffectiveEpi.CartesianMonoidal
import TauCeti.CategoryTheory.Monoidal.Grp.KernelPair
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Commutative group objects on translation quotients

Let `i : H ⟶ G` be a morphism into a commutative group object of a cartesian monoidal category, and
let `p : G ⟶ Q` be a morphism whose kernel pair is the first projection and right translation along
`i`, `(x, c) ↦ x · i c` (`TauCeti.rightTranslationAlong`). If the square of `p` is an effective
epimorphism and its cube an epimorphism, then the commutative group structure descends to `Q`
(`TauCeti.exists_commGrpObj_of_isKernelPair_rightTranslationAlong`); no group structure on `H` is
needed.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {H G Q : C}

section Operations

variable [BraidedCategory C] [GrpObj G] [IsCommMonObj G] (i : H ⟶ G) (p : G ⟶ Q)
  (h : IsKernelPair p (fst G H) (rightTranslationAlong i))

include h in
private theorem quotient_mul_respects {T : C} {a b x y : T ⟶ G}
    (e : a ≫ p = b ≫ p) (f : x ≫ p = y ≫ p) : (a * x) ≫ p = (b * y) ≫ p := by
  have hp := comp_eq_iff_exists_mul_comp_of_isKernelPair_rightTranslationAlong (T := T) i p h
  obtain ⟨r, rfl⟩ := (hp a b).1 e
  obtain ⟨s, rfl⟩ := (hp x y).1 f
  calc (a * x) ≫ p = (a * x * (r ≫ i)) ≫ p := (hp _ _).2 ⟨r, rfl⟩
    _ = (a * x * (r ≫ i) * (s ≫ i)) ≫ p := (hp _ _).2 ⟨s, rfl⟩
    _ = (a * (r ≫ i) * (x * (s ≫ i))) ≫ p := by ac_rfl

include h in
private theorem quotient_inv_respects {T : C} {a b : T ⟶ G}
    (e : a ≫ p = b ≫ p) : a⁻¹ ≫ p = b⁻¹ ≫ p := by
  have hp := comp_eq_iff_exists_mul_comp_of_isKernelPair_rightTranslationAlong (T := T) i p h
  obtain ⟨r, rfl⟩ := (hp a b).1 e
  refine ((hp _ _).2 ⟨r, ?_⟩).symm
  rw [mul_inv, inv_mul_cancel_right]

include h in
private theorem exists_quotient_mul [EffectiveEpi (p ⊗ₘ p)] :
    ∃ m : Q ⊗ Q ⟶ Q, (p ⊗ₘ p) ≫ m = μ[G] ≫ p := by
  have hd {T : C} (a b : T ⟶ G ⊗ G) (e : a ≫ (p ⊗ₘ p) = b ≫ (p ⊗ₘ p)) :
      a ≫ μ[G] ≫ p = b ≫ μ[G] ≫ p := by
    -- on points, `c ≫ μ` is the product of the two components of `c`
    have key (c : T ⟶ G ⊗ G) : c ≫ μ[G] = c ≫ fst G G * c ≫ snd G G := by
      rw [Hom.mul_def, lift_comp_fst_snd]
    have h₁ : (a ≫ fst G G) ≫ p = (b ≫ fst G G) ≫ p := by simpa using congr($e ≫ fst Q Q)
    have h₂ : (a ≫ snd G G) ≫ p = (b ≫ snd G G) ≫ p := by simpa using congr($e ≫ snd Q Q)
    simpa only [← Category.assoc, key] using quotient_mul_respects i p h h₁ h₂
  exact ⟨EffectiveEpi.desc _ _ hd, EffectiveEpi.fac _ _ hd⟩

include h in
private theorem exists_quotient_inv [EffectiveEpi p] :
    ∃ j : Q ⟶ Q, p ≫ j = ι[G] ≫ p := by
  have hd {T : C} (a b : T ⟶ G) (e : a ≫ p = b ≫ p) :
      a ≫ ι[G] ≫ p = b ≫ ι[G] ≫ p := by
    simpa only [Hom.inv_def, Category.assoc] using quotient_inv_respects i p h e
  exact ⟨EffectiveEpi.desc _ _ hd, EffectiveEpi.fac _ _ hd⟩

include h in
/-- Let `p : G ⟶ Q` be a morphism out of a commutative group object whose kernel pair is the
translation relation along a morphism `i : H ⟶ G`, the first projection and
`rightTranslationAlong i`. If its tensor square `p ⊗ₘ p` is an effective epimorphism and its tensor
cube `(p ⊗ₘ p) ⊗ₘ p` is an epimorphism, then `Q` inherits a commutative group structure making
`p` a homomorphism. -/
theorem exists_commGrpObj_of_isKernelPair_rightTranslationAlong [EffectiveEpi (p ⊗ₘ p)]
    [Epi ((p ⊗ₘ p) ⊗ₘ p)] :
    ∃ (_ : GrpObj Q), IsCommMonObj Q ∧ IsMonHom p := by
  have := effectiveEpi_of_effectiveEpi_tensorHom p
  obtain ⟨m, hm⟩ := exists_quotient_mul i p h
  obtain ⟨j, hj⟩ := exists_quotient_inv i p h
  have hmul {T : C} (a b : T ⟶ G) :
      lift (a ≫ p) (b ≫ p) ≫ m = (a * b) ≫ p := by
    rw [← lift_map_assoc, hm, Hom.mul_def, Category.assoc]
  -- `hmul` with one factor the identity of `G`, as the unit and inverse laws use it
  have hmul_left (a : G ⟶ G) : lift (a ≫ p) p ≫ m = (a * 𝟙 G) ≫ p := by
    simpa only [Category.id_comp] using hmul a (𝟙 G)
  have hmul_right (b : G ⟶ G) : lift p (b ≫ p) ≫ m = (𝟙 G * b) ≫ p := by
    simpa only [Category.id_comp] using hmul (𝟙 G) b
  have hleft : p ≫ (λ_ Q).inv = lift (toUnit G) p := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hright : p ≫ (ρ_ Q).inv = lift p (toUnit G) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hcomm : (β_ Q Q).hom ≫ m = m := by
    apply (cancel_epi (p ⊗ₘ p)).mp
    rw [← lift_fst_comp_snd_comp, lift_braiding_hom_assoc, hmul, hmul, mul_comm]
  let grp : GrpObj Q :=
    { one := η[G] ≫ p
      mul := m
      inv := j
      -- on points, the unit laws read `(1, x) ↦ x` and `(x, 1) ↦ x`
      one_mul := by
        have h1 := hmul_left 1
        rw [_root_.one_mul, Category.id_comp] at h1
        apply (cancel_epi (λ_ Q).inv).mp
        apply (cancel_epi p).mp
        simpa [reassoc_of% hleft, Hom.one_def] using h1
      mul_one := by
        have h1 := hmul_right 1
        rw [_root_.mul_one, Category.id_comp] at h1
        apply (cancel_epi (ρ_ Q).inv).mp
        apply (cancel_epi p).mp
        simpa [reassoc_of% hright, Hom.one_def] using h1
      mul_assoc := MonObj.mul_assoc_of_tensorHom_comp_eq p hm
      -- on points, the inverse laws read `(x⁻¹, x) ↦ 1` and `(x, x⁻¹) ↦ 1`
      left_inv := by
        apply (cancel_epi p).mp
        rw [comp_lift_assoc, Category.comp_id, hj, hmul_left]
        simp [GrpObj.inv_eq_inv, Hom.one_def]
      right_inv := by
        apply (cancel_epi p).mp
        rw [comp_lift_assoc, Category.comp_id, hj, hmul_right]
        simp [GrpObj.inv_eq_inv, Hom.one_def] }
  exact ⟨grp, ⟨hcomm⟩, ⟨rfl, hm.symm⟩⟩

end Operations

end TauCeti
