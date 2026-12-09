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
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import TauCeti.CategoryTheory.EffectiveEpi.CartesianMonoidal
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback
import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Commutative group objects on translation quotients

Let `i : H ⟶ G` be a morphism into a monoid object of a cartesian monoidal category. Translation
along `i` is the morphism `G ⊗ H ⟶ G`, `(x, c) ↦ x · i c` (`TauCeti.translationAlong`). Together
with the first projection it relates `a` to `b` when `b = a · i c` for some `c`. It is an internal
equivalence relation when `G` and `H` are group objects and `i` is a monomorphism and a
homomorphism; the fibre product it needs is `(G ⊗ H) ⊗ H`, the pullback of the first projection
`G ⊗ H ⟶ G` along translation.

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
theorem isEquivalenceRelation_translationAlong :
    IsEquivalenceRelation (fst G H) (translationAlong i) := by
  have : HasPullback (translationAlong i) (fst G H) :=
    (isPullback_fst_whiskerRight (translationAlong i) H).hasPullback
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
    _ = (a * x * (r ≫ i) * (s ≫ i)) ≫ p :=
        (comp_eq_iff_exists_translation i p h _ _).2 ⟨s, rfl⟩
    _ = (a * (r ≫ i) * (x * (s ≫ i))) ≫ p := by ac_rfl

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
`translationAlong i`. If its tensor square `p ⊗ₘ p` is an effective epimorphism and its tensor
cube `(p ⊗ₘ p) ⊗ₘ p` is an epimorphism, then `Q` inherits a commutative group structure making
`p` a homomorphism. -/
theorem exists_commGrpObj_of_isKernelPair_translation [EffectiveEpi (p ⊗ₘ p)]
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
