/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import TauCeti.CategoryTheory.Abelian.CommSq.Basic

/-!
# Short exact sequences of bicartesian squares

The short complex of a bicartesian square in an abelian category is short exact. Its first map
is the difference of the two maps out of the initial corner and its second map is the sum of
the two maps into the final corner. The same holds for a pushout square whose top map is a
monomorphism. Conversely, a commutative square whose short complex is short exact is bicartesian.

A square of quotients `P`, `B`, `T`, `Z` of one object `O` has a short exact short complex as soon
as the kernel of `O ⟶ P` is the intersection of those of `O ⟶ B` and `O ⟶ T`, and the kernel of
`O ⟶ Z` is their sum (`CategoryTheory.CommSq.shortExact_shortComplex_of_quotients`). This is the
shape of the Mayer–Vietoris sequence `0 ⟶ O ⧸ (I ⊓ J) ⟶ O ⧸ I ⊞ O ⧸ J ⟶ O ⧸ (I ⊔ J) ⟶ 0` of two
subobjects `I` and `J` of `O`, as for the structure sheaves of two closed subschemes.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Abelian C] {P B T Z : C} {a : P ⟶ B} {b : P ⟶ T} {c : B ⟶ Z}
  {d : T ⟶ Z}

/-- The short complex of a bicartesian square in an abelian category is short exact. -/
theorem BicartesianSq.shortExact_shortComplex (sq : BicartesianSq a b c d) :
    sq.toIsPushout.shortComplex.ShortExact where
  exact := sq.toIsPushout.exact_shortComplex
  mono_f :=
    ((ShortComplex.exact_and_mono_f_iff_of_iso
      sq.toIsPushout.toCommSq.shortComplexIsoShortComplex').2
      ⟨sq.toIsPullback.exact_shortComplex', sq.toIsPullback.mono_shortComplex'_f⟩).2
  epi_g := sq.toIsPushout.epi_shortComplex_g

/-- The short complex of a pushout square in an abelian category is short exact if the top map of
the square is a monomorphism. -/
theorem IsPushout.shortExact_shortComplex (sq : IsPushout a b c d) [Mono a] :
    sq.shortComplex.ShortExact where
  exact := sq.exact_shortComplex
  mono_f := mono_of_mono_fac (biprod.lift_fst a (-b))
  epi_g := sq.epi_shortComplex_g

/-- A commutative square in an abelian category is bicartesian if its short complex is short
exact. -/
theorem BicartesianSq.of_shortExact_shortComplex (sq : CommSq a b c d)
    (h : sq.shortComplex.ShortExact) : BicartesianSq a b c d :=
  have := h.epi_g
  .of_isPullback_isPushout (.of_exact_shortComplex sq h.exact h.mono_f)
    (.of_exact_shortComplex sq h.exact)

/-- **Mayer–Vietoris sequences of quotients.** Let `rP : O ⟶ P`, `rB : O ⟶ B`, `rT : O ⟶ T` and
`rZ : O ⟶ Z` be epimorphisms compatible with a commutative square, so that the square consists of
quotients of `O`. Suppose that a morphism into `O` killed by `rB` and by `rT` is killed by `rP`,
and that a morphism into `O` killed by `rZ` is, after refining its source, the sum of one killed by
`rB` and one killed by `rT`: the kernel of `rP` is the intersection, and the kernel of `rZ` the sum,
of the kernels of `rB` and `rT`. Then the short complex `P ⟶ B ⊞ T ⟶ Z` of the square is short
exact. -/
theorem CommSq.shortExact_shortComplex_of_quotients (sq : CommSq a b c d) {O : C} (rP : O ⟶ P)
    (rB : O ⟶ B) (rT : O ⟶ T) (rZ : O ⟶ Z) [Epi rP] [Epi rB] [Epi rT] [Epi rZ]
    (ha : rP ≫ a = rB) (hb : rP ≫ b = rT) (hc : rB ≫ c = rZ)
    (hinf : ∀ ⦃A : C⦄ (x : A ⟶ O), x ≫ rB = 0 → x ≫ rT = 0 → x ≫ rP = 0)
    (hsup : ∀ ⦃A : C⦄ (x : A ⟶ O), x ≫ rZ = 0 → ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π)
      (y z : A' ⟶ O), y ≫ rB = 0 ∧ z ≫ rT = 0 ∧ π ≫ x = y + z) :
    sq.shortComplex.ShortExact := by
  have hd : rT ≫ d = rZ := by
    rw [← hb, Category.assoc, ← sq.w, ← Category.assoc, ha, hc]
  have : Epi c := epi_of_epi_fac hc
  refine { mono_f := ?_, epi_g := epi_of_epi_fac (biprod.inl_desc c d), exact := ?_ }
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    -- Lift both components of `x` to `O` after refining `A`.
    obtain ⟨A₁, π₁, _, u, hu⟩ := surjective_up_to_refinements_of_epi rB (x ≫ biprod.fst)
    obtain ⟨A₂, π₂, _, v, hv⟩ := surjective_up_to_refinements_of_epi rT (π₁ ≫ x ≫ biprod.snd)
    -- The sum of the lifts is killed by `rZ` ...
    have hx' : x ≫ biprod.fst ≫ c + x ≫ biprod.snd ≫ d = 0 := by
      rw [← Preadditive.comp_add, ← biprod.desc_eq]
      exact hx
    have e₁ : u ≫ rZ = π₁ ≫ x ≫ biprod.fst ≫ c := by
      rw [← hc, ← reassoc_of% hu]
    have e₂ : v ≫ rZ = π₂ ≫ π₁ ≫ x ≫ biprod.snd ≫ d := by
      rw [← hd, ← reassoc_of% hv]
    have huv : (π₂ ≫ u + v) ≫ rZ = 0 := by
      rw [Preadditive.add_comp, Category.assoc, e₁, e₂]
      simpa only [Category.assoc, Preadditive.comp_add, comp_zero] using π₂ ≫= π₁ ≫= hx'
    -- ... so after a further refinement it is a sum of morphisms killed by `rB` and by `rT`.
    obtain ⟨A₃, π₃, _, y, z, hy, hz, hyz⟩ := hsup _ huv
    rw [Preadditive.comp_add] at hyz
    refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, (π₃ ≫ π₂ ≫ u - y) ≫ rP, ?_⟩
    have hw : π₃ ≫ π₂ ≫ u - y = z - π₃ ≫ v := by
      rw [sub_eq_sub_iff_add_eq_add, hyz, add_comm]
    apply biprod.hom_ext
    · simp only [CommSq.shortComplex_f, Category.assoc, biprod.lift_fst, Preadditive.sub_comp]
      rw [hu, ha, hy, sub_zero]
    · rw [hw]
      simp only [CommSq.shortComplex_f, Category.assoc, biprod.lift_snd, Preadditive.comp_neg,
        Preadditive.sub_comp]
      rw [hv, hb, hz, neg_zero, zero_sub, neg_neg]
  · refine Preadditive.mono_of_cancel_zero _ fun {A} x hx ↦ ?_
    -- Lift `x` to `O` after a refinement of its source.
    obtain ⟨A', π, _, y, hy⟩ := surjective_up_to_refinements_of_epi rP x
    have h₁ := π ≫= hx =≫ biprod.fst
    have h₂ := π ≫= hx =≫ biprod.snd
    simp only [CommSq.shortComplex_f, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      Preadditive.comp_neg, zero_comp, comp_zero, neg_eq_zero] at h₁ h₂
    rw [← cancel_epi π, comp_zero, hy]
    refine hinf y ?_ ?_
    · rw [← ha, ← Category.assoc, ← hy, Category.assoc, h₁]
    · rw [← hb, ← Category.assoc, ← hy, Category.assoc, h₂]

end CategoryTheory
