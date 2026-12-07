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

/-!
# Commutative group objects on translation quotients

Let `p : G ⟶ Q` have as kernel pair the translation relation `(x, c) ↦ (x, x · i c)` of a
morphism `i : H ⟶ G` into a monoid object. Then `i` is a monomorphism and the fibre of `p` over
the image of the unit. If `G` is a commutative group object, the square of `p` is an effective
epimorphism and its cube an epimorphism, then the commutative group structure descends to `Q`;
no group structure on `H` is needed, and `p` itself is then an effective epimorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace TauCeti

/-- A multiplication descended along a map with epimorphic tensor cube is associative. -/
private theorem mul_assoc_of_epi_tensor_cube {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {G Q : C} [MonObj G] (p : G ⟶ Q) [Epi ((p ⊗ₘ p) ⊗ₘ p)]
    {m : Q ⊗ Q ⟶ Q} (hm : (p ⊗ₘ p) ≫ m = μ[G] ≫ p) :
    m ▷ Q ≫ m = (α_ Q Q Q).hom ≫ Q ◁ m ≫ m := by
  apply (cancel_epi ((p ⊗ₘ p) ⊗ₘ p)).mp
  rw [tensorHom_comp_whiskerRight_assoc, hm, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc, hm, ← whiskerRight_comp_tensorHom_assoc,
    ← whiskerLeft_comp_tensorHom_assoc, hm, MonObj.mul_assoc_assoc]

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {H G Q : C}

section Translation

variable [MonObj G] (i : H ⟶ G) (p : G ⟶ Q)
  (h : IsKernelPair p (fst G H) (fst G H * (snd G H ≫ i)))

include h in
/-- Two generalized points of `G` have the same image precisely when one is a translate of the
other by a point of `H`. -/
theorem comp_eq_iff_exists_translation {T : C} (a b : T ⟶ G) :
    a ≫ p = b ≫ p ↔ ∃ c : T ⟶ H, a * (c ≫ i) = b := by
  constructor
  · intro e
    refine ⟨h.lift a b e ≫ snd G H, ?_⟩
    simpa only [MonObj.comp_mul, IsKernelPair.lift_fst, Category.assoc] using h.lift_snd a b e
  · rintro ⟨c, rfl⟩
    calc
      a ≫ p = (lift a c ≫ fst G H) ≫ p := by rw [lift_fst]
      _ = (lift a c ≫ (fst G H * (snd G H ≫ i))) ≫ p := by simp only [Category.assoc, h.w]
      _ = _ := by simp [MonObj.comp_mul]

include h in
/-- The map `i` is the fibre of `p` over the image of the unit, regardless of whether the target
has already been given a group law. -/
theorem isPullback_one_of_isKernelPair_translation :
    IsPullback i (toUnit H) p (η[G] ≫ p) := by
  -- `i` is a monomorphism: if `a ≫ i = b ≫ i`, then `(1, a)` and `(1, b)` agree on both legs
  have : Mono i := ⟨fun {T} a b hab ↦ by
    have he : lift (1 : T ⟶ G) a = lift (1 : T ⟶ G) b :=
      h.hom_ext (by simp) (by simpa [MonObj.comp_mul] using hab)
    simpa using congrArg (· ≫ snd G H) he⟩
  have hi : i ≫ p = toUnit H ≫ η[G] ≫ p := by
    rw [← Category.assoc, ← Hom.one_def]
    exact ((comp_eq_iff_exists_translation i p h 1 i).2 ⟨𝟙 H, by simp⟩).symm
  refine IsPullback.of_isLimit' ⟨hi⟩ ?_
  have hl (s : PullbackCone p (η[G] ≫ p)) : ∃ c : s.pt ⟶ H, c ≫ i = s.fst := by
    obtain ⟨c, hc⟩ := (comp_eq_iff_exists_translation i p h 1 s.fst).1
      (by simpa [Hom.one_def, Subsingleton.elim s.snd (toUnit s.pt)] using s.condition.symm)
    exact ⟨c, by simpa using hc⟩
  exact PullbackCone.IsLimit.mk _ (fun s ↦ (hl s).choose) (fun s ↦ (hl s).choose_spec)
    (fun s ↦ Subsingleton.elim _ _) fun s m hm _ ↦
      (cancel_mono i).mp (hm.trans (hl s).choose_spec.symm)

end Translation

/-- A morphism whose tensor square is an effective epimorphism is one: it is a retract of its
square through the diagonals. -/
private noncomputable def effectiveEpiStructOfTensorHom (p : G ⟶ Q) [EffectiveEpi (p ⊗ₘ p)] :
    EffectiveEpiStruct p := by
  have hd {W : C} (e : G ⟶ W)
      (w : ∀ {Z : C} (g₁ g₂ : Z ⟶ G), g₁ ≫ p = g₂ ≫ p → g₁ ≫ e = g₂ ≫ e)
      {Z : C} (a b : Z ⟶ G ⊗ G) (hab : a ≫ (p ⊗ₘ p) = b ≫ (p ⊗ₘ p)) :
      a ≫ fst G G ≫ e = b ≫ fst G G ≫ e := by
    simpa using w (a ≫ fst G G) (b ≫ fst G G) (by simpa using congr($hab ≫ fst Q Q))
  have hp : p ≫ lift (𝟙 Q) (𝟙 Q) = lift (𝟙 G) (𝟙 G) ≫ (p ⊗ₘ p) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  exact
    { desc e w := lift (𝟙 Q) (𝟙 Q) ≫ EffectiveEpi.desc (p ⊗ₘ p) (fst G G ≫ e) (hd e w)
      fac e w := by
        rw [← Category.assoc, hp, Category.assoc, EffectiveEpi.fac, lift_fst_assoc,
          Category.id_comp]
      uniq e w m hm := by
        rw [← EffectiveEpi.uniq (p ⊗ₘ p) (fst G G ≫ e) (hd e w) (fst Q Q ≫ m)
          (by rw [tensorHom_fst_assoc, hm]), lift_fst_assoc, Category.id_comp] }

section Operations

variable [BraidedCategory C] [GrpObj G] [IsCommMonObj G] (i : H ⟶ G) (p : G ⟶ Q)
  (h : IsKernelPair p (fst G H) (fst G H * (snd G H ≫ i)))

include h in
private theorem quotient_mul_respects {T : C} {a b x y : T ⟶ G}
    (e : a ≫ p = b ≫ p) (f : x ≫ p = y ≫ p) : (a * x) ≫ p = (b * y) ≫ p := by
  obtain ⟨r, rfl⟩ := (comp_eq_iff_exists_translation i p h a b).1 e
  obtain ⟨s, rfl⟩ := (comp_eq_iff_exists_translation i p h x y).1 f
  calc (a * x) ≫ p = (a * x * (r ≫ i)) ≫ p :=
        (comp_eq_iff_exists_translation i p h _ _).2 ⟨r, rfl⟩
    _ = (a * (r ≫ i) * (x * (s ≫ i))) ≫ p := by
        rw [show a * (r ≫ i) * (x * (s ≫ i)) = a * x * (r ≫ i) * (s ≫ i) by ac_rfl]
        exact (comp_eq_iff_exists_translation i p h _ _).2 ⟨s, rfl⟩

include h in
private theorem quotient_inv_respects {T : C} {a b : T ⟶ G}
    (e : a ≫ p = b ≫ p) : a⁻¹ ≫ p = b⁻¹ ≫ p := by
  obtain ⟨r, rfl⟩ := (comp_eq_iff_exists_translation i p h a b).1 e
  refine ((comp_eq_iff_exists_translation i p h _ _).2 ⟨r, ?_⟩).symm
  rw [mul_inv, inv_mul_cancel_right]

include h in
private theorem exists_quotient_mul [EffectiveEpi (p ⊗ₘ p)] :
    ∃ m : Q ⊗ Q ⟶ Q, (p ⊗ₘ p) ≫ m = μ[G] ≫ p := by
  have hd {T : C} (a b : T ⟶ G ⊗ G) (e : a ≫ (p ⊗ₘ p) = b ≫ (p ⊗ₘ p)) :
      a ≫ μ[G] ≫ p = b ≫ μ[G] ≫ p := by
    have h₁ := congrArg (· ≫ fst Q Q) e
    have h₂ := congrArg (· ≫ snd Q Q) e
    simp only [Category.assoc, tensorHom_fst, tensorHom_snd] at h₁ h₂
    rw [← Category.assoc, ← Category.assoc, MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.comp_mul]
    exact quotient_mul_respects i p h (by simpa using h₁) (by simpa using h₂)
  exact ⟨EffectiveEpi.desc _ _ hd, EffectiveEpi.fac _ _ hd⟩

include h in
private theorem exists_quotient_inv [EffectiveEpi p] :
    ∃ j : Q ⟶ Q, p ≫ j = ι[G] ≫ p := by
  have hd {T : C} (a b : T ⟶ G) (e : a ≫ p = b ≫ p) :
      a ≫ ι[G] ≫ p = b ≫ ι[G] ≫ p := by
    simpa only [Hom.inv_def, Category.assoc] using quotient_inv_respects i p h e
  exact ⟨EffectiveEpi.desc _ _ hd, EffectiveEpi.fac _ _ hd⟩

include h in
/-- The quotient of a commutative group object by translations along a morphism `i : H ⟶ G`
inherits a commutative group structure making the projection a homomorphism. -/
theorem exists_commGrpObj_of_isKernelPair_translation [EffectiveEpi (p ⊗ₘ p)]
    [Epi ((p ⊗ₘ p) ⊗ₘ p)] :
    ∃ (_ : GrpObj Q), IsCommMonObj Q ∧ IsMonHom p := by
  have : EffectiveEpi p := ⟨⟨effectiveEpiStructOfTensorHom p⟩⟩
  obtain ⟨m, hm⟩ := exists_quotient_mul i p h
  obtain ⟨j, hj⟩ := exists_quotient_inv i p h
  have hmul {T : C} (a b : T ⟶ G) :
      lift (a ≫ p) (b ≫ p) ≫ m = (a * b) ≫ p := by
    rw [← lift_map_assoc, hm, Hom.mul_def, Category.assoc]
  have hleft : p ≫ (λ_ Q).inv = lift (toUnit G) p := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hright : p ≫ (ρ_ Q).inv = lift p (toUnit G) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  let grp : GrpObj Q :=
    { one := η[G] ≫ p
      mul := m
      inv := j
      one_mul := by
        apply (cancel_epi (λ_ Q).inv).mp
        apply (cancel_epi p).mp
        rw [← Category.assoc p, ← Category.assoc p, hleft, lift_whiskerRight_assoc,
          lift_leftUnitor_hom]
        simpa only [Hom.one_def, Category.assoc, Category.id_comp, _root_.one_mul]
          using (hmul (1 : G ⟶ G) (𝟙 G)).trans (by simp)
      mul_one := by
        apply (cancel_epi (ρ_ Q).inv).mp
        apply (cancel_epi p).mp
        rw [← Category.assoc p, ← Category.assoc p, hright, lift_whiskerLeft_assoc,
          lift_rightUnitor_hom]
        simpa only [Hom.one_def, Category.assoc, Category.id_comp, _root_.mul_one]
          using (hmul (𝟙 G) (1 : G ⟶ G)).trans (by simp)
      mul_assoc := mul_assoc_of_epi_tensor_cube p hm
      left_inv := by
        apply (cancel_epi p).mp
        rw [comp_lift_assoc, Category.comp_id, hj]
        exact ((by simpa only [Category.id_comp] using hmul ι[G] (𝟙 G)) :
          lift (ι[G] ≫ p) p ≫ m = (ι[G] * 𝟙 G) ≫ p).trans
          (by simp [GrpObj.inv_eq_inv, Hom.one_def])
      right_inv := by
        apply (cancel_epi p).mp
        rw [comp_lift_assoc, Category.comp_id, hj]
        exact ((by simpa only [Category.id_comp] using hmul (𝟙 G) ι[G]) :
          lift p (ι[G] ≫ p) ≫ m = (𝟙 G * ι[G]) ≫ p).trans
          (by simp [GrpObj.inv_eq_inv, Hom.one_def]) }
  let := grp
  refine ⟨grp, ⟨?_⟩, ⟨rfl, hm.symm⟩⟩
  change (β_ Q Q).hom ≫ m = m
  apply (cancel_epi (p ⊗ₘ p)).mp
  rw [← lift_fst_comp_snd_comp, lift_braiding_hom_assoc, hmul, hmul, mul_comm]

end Operations

end TauCeti
