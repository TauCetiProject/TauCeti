/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift

/-!
# Inverse lifts of sections

A lift `Φ` of an isomorphism `f` to sections has a lift of the inverse of `f` that is a two-sided
inverse of `Φ`. For a family of automorphisms `g a` with `g 0 = 𝟙` and `g a ≫ g (-a) = 𝟙`, this
gives lifts `Λ a` with `Λ a (Λ (-a) t) = t`, the hypothesis on lifts of translations of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_iSup_nonvanishingLocus_le`
with the scalar `1`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_leftInverse_rightInverse`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_forall_isSectionLift_apply_neg`.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom.IsSectionLift

variable {X X' : Scheme.{u}} {M : X.Modules} {M' : X'.Modules}

/-- **Inverse lifts.** Let `f : X' ⟶ X` and `f' : X ⟶ X'` be inverse isomorphisms and `Φ` a lift
of `f` from `M` to `M'`. Then some lift `Ψ` of `f'` from `M'` to `M` is a two-sided inverse of
`Φ`. -/
theorem exists_isSectionLift_leftInverse_rightInverse {f : X' ⟶ X} {f' : X ⟶ X'}
    (h₁ : f' ≫ f = 𝟙 X) (h₂ : f ≫ f' = 𝟙 X') {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    (hΦ : f.IsSectionLift M M' Φ) :
    ∃ Ψ : Γ(M', ⊤) → Γ(M, ⊤), f'.IsSectionLift M' M Ψ ∧ Function.LeftInverse Ψ Φ ∧
      Function.RightInverse Ψ Φ := by
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hΦ.exists_isSectionLift_comp_eq (g := f') (Θ := id)
    (by rw [h₁]; exact isSectionLift_id M)
  obtain ⟨Ψ', -, hΨ'Ψ⟩ := hΨ.exists_isSectionLift_comp_eq (g := f) (Θ := id)
    (by rw [h₂]; exact isSectionLift_id M')
  have hΦΨ' (s : Γ(M, ⊤)) : Ψ' s = Φ s := by
    have h := hΨ'Ψ (Φ s)
    rw [hΨΦ s] at h
    exact h
  exact ⟨Ψ, hΨ, hΨΦ, fun t ↦ by rw [← hΦΨ']; exact hΨ'Ψ t⟩

/-- **Lifts of a family of automorphisms with inverse pairs.** Let `g a`, for `a` in a set `S`
closed under negation in a group without `2`-torsion, be automorphisms of `X` with `g 0 = 𝟙` and
`g a ≫ g (-a) = 𝟙`, each with a lift to the sections of `M`. Then there are lifts `Λ a` of the
`g a` with `Λ a (Λ (-a) t) = t` for every section `t`. -/
theorem exists_forall_isSectionLift_apply_neg {V : Type*} [AddCommGroup V]
    [NoZeroSMulDivisors ℕ V] {S : Set V} (hS : ∀ a ∈ S, -a ∈ S) {g : V → (X ⟶ X)}
    (hg0 : g 0 = 𝟙 X) (hgg : ∀ a ∈ S, g a ≫ g (-a) = 𝟙 X)
    (hΛ : ∀ a ∈ S, ∃ Φ : Γ(M, ⊤) → Γ(M, ⊤), (g a).IsSectionLift M M Φ) :
    ∃ Λ : V → Γ(M, ⊤) → Γ(M, ⊤),
      ∀ a ∈ S, (g a).IsSectionLift M M (Λ a) ∧ ∀ t, Λ a (Λ (-a) t) = t := by
  classical
  choose! Φ hΦ using hΛ
  choose! Ψ hΨ using fun a (ha : a ∈ S) ↦ (hΦ a ha).exists_isSectionLift_leftInverse_rightInverse
    (by simpa using hgg (-a) (hS a ha)) (hgg a ha)
  -- a choice of sign: `a` is positive when `a ≤ -a` for a linear order on `V`
  let : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  have hne (a : V) (ha : a ≠ 0) : a ≠ -a := fun h ↦ ha <| by
    have h2 : (2 : ℕ) • a = 0 := by rw [two_nsmul]; nth_rw 2 [h]; exact add_neg_cancel a
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine ⟨fun a ↦ if a = 0 then id else if a ≤ -a then Φ a else Ψ (-a), fun a ha ↦ ?_⟩
  by_cases h0 : a = 0
  · subst h0
    simp only [neg_zero, ↓reduceIte]
    exact ⟨hg0 ▸ isSectionLift_id M, fun _ ↦ rfl⟩
  have h0' : -a ≠ 0 := neg_ne_zero.2 h0
  rcases (hne a h0).lt_or_gt with hlt | hlt
  · simp only [h0, h0', ↓reduceIte, hlt.le, neg_neg, not_le.2 hlt]
    exact ⟨hΦ a ha, (hΨ a ha).2.2⟩
  · simp only [h0, h0', ↓reduceIte, not_le.2 hlt, neg_neg, hlt.le]
    exact ⟨by simpa using (hΨ (-a) (hS a ha)).1, (hΨ (-a) (hS a ha)).2.1⟩

end AlgebraicGeometry.Scheme.Hom.IsSectionLift
