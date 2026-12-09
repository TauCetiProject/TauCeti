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
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.EffectiveEpi.CartesianMonoidal
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Commutative group objects on translation quotients

Let `i : H ⟶ G` be a morphism into a monoid object of a cartesian monoidal category. Translation
along `i` is the morphism `G ⊗ H ⟶ G`, `(x, c) ↦ x · i c` (`TauCeti.translationAlong`). Together
with the first projection it relates `a` to `b` when `b = a · i c` for some `c`. It is an internal
equivalence relation when `G` and `H` are group objects and `i` is a monomorphism and a
homomorphism.

Let `p : G ⟶ Q` have this translation relation as kernel pair. Then `i` is a monomorphism and the
fibre of `p` over the image of the unit. If `G` is a commutative group object, the square of `p` is
an effective epimorphism and its cube an epimorphism, then the commutative group structure descends
to `Q`; no group structure on `H` is needed.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {H G Q : C}

section Translation

variable [MonObj G] (i : H ⟶ G)

/-- **Translation along** a morphism `i : H ⟶ G` into a monoid object: the morphism `G ⊗ H ⟶ G`,
`(x, c) ↦ x * i c` (`TauCeti.lift_comp_translationAlong`). With the first projection it forms the
translation relation of `i`. -/
noncomputable def translationAlong : G ⊗ H ⟶ G :=
  fst G H * (snd G H ≫ i)

theorem translationAlong_def : translationAlong i = fst G H * (snd G H ≫ i) := (rfl)

/-- Translation along `i` sends a point `(x, c)` of `G ⊗ H` to `x * i c`. -/
@[reassoc (attr := simp)]
theorem lift_comp_translationAlong {T : C} (x : T ⟶ G) (c : T ⟶ H) :
    lift x c ≫ translationAlong i = x * (c ≫ i) := by
  simp [translationAlong_def, MonObj.comp_mul]

variable {i} in
/-- The translation relation of `i` relates `a` to `b` exactly when `b = a * i c` for a point `c`
of `H`. -/
theorem ofPairHom_translationAlong_iff {T : C} {a b : T ⟶ G} :
    CategoryTheory.Rel.ofPairHom (fst G H) (translationAlong i) T a b ↔
      ∃ c : T ⟶ H, a * (c ≫ i) = b := by
  rw [CategoryTheory.Rel.ofPairHom_iff]
  constructor
  · rintro ⟨r, rfl, rfl⟩
    exact ⟨r ≫ snd G H, by simp [translationAlong_def, MonObj.comp_mul]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨lift a c, lift_fst _ _, lift_comp_translationAlong i a c⟩

variable (p : G ⟶ Q) (h : IsKernelPair p (fst G H) (translationAlong i))

include h in
/-- Two generalized points of `G` have the same image precisely when one is a translate of the
other by a point of `H`. -/
theorem comp_eq_iff_exists_translation {T : C} (a b : T ⟶ G) :
    a ≫ p = b ≫ p ↔ ∃ c : T ⟶ H, a * (c ≫ i) = b := by
  refine ⟨fun e ↦ ofPairHom_translationAlong_iff.1 (CategoryTheory.Rel.ofPairHom_iff.2
    ⟨h.lift a b e, h.lift_fst _ _ _, h.lift_snd _ _ _⟩), ?_⟩
  rintro ⟨c, rfl⟩
  rw [← lift_comp_translationAlong, Category.assoc, ← h.w, lift_fst_assoc]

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

section EquivalenceRelation

variable [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i] [Mono i]

/-- Translation along a monomorphism of group objects `i : H ⟶ G` and the first projection form
an internal equivalence relation on `G`. -/
theorem isEquivalenceRelation_translationAlong [HasPullback (translationAlong i) (fst G H)] :
    IsEquivalenceRelation (fst G H) (translationAlong i) := by
  refine CategoryTheory.isEquivalenceRelation_iff.mpr ⟨⟨fun _ f g h₁ h₂ ↦ ?_⟩, fun T ↦ ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ h₁ ?_
    simpa only [translationAlong_def, MonObj.comp_mul, h₁, mul_right_inj, ← Category.assoc,
      cancel_mono] using h₂
  · refine ⟨fun a ↦ ofPairHom_translationAlong_iff.2 ⟨1, by simp⟩, fun hab ↦ ?_,
      fun hab hbd ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := ofPairHom_translationAlong_iff.1 hab
      exact ofPairHom_translationAlong_iff.2 ⟨c⁻¹, by simp [GrpObj.inv_comp]⟩
    · obtain ⟨c, rfl⟩ := ofPairHom_translationAlong_iff.1 hab
      obtain ⟨c', rfl⟩ := ofPairHom_translationAlong_iff.1 hbd
      exact ofPairHom_translationAlong_iff.2 ⟨c * c', by simp [MonObj.mul_comp, _root_.mul_assoc]⟩

end EquivalenceRelation

section Operations

variable [BraidedCategory C] [GrpObj G] [IsCommMonObj G] (i : H ⟶ G) (p : G ⟶ Q)
  (h : IsKernelPair p (fst G H) (translationAlong i))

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
  have := effectiveEpi_of_effectiveEpi_tensorHom p
  obtain ⟨m, hm⟩ := exists_quotient_mul i p h
  obtain ⟨j, hj⟩ := exists_quotient_inv i p h
  have hmul {T : C} (a b : T ⟶ G) :
      lift (a ≫ p) (b ≫ p) ≫ m = (a * b) ≫ p := by
    rw [← lift_map_assoc, hm, Hom.mul_def, Category.assoc]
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
      mul_assoc := MonObj.mul_assoc_of_tensorHom_comp_eq p hm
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
  exact ⟨grp, ⟨hcomm⟩, ⟨rfl, hm.symm⟩⟩

end Operations

end TauCeti
