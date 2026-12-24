/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

/-!
# Kernel pairs and diagonals under base change

Let `f : Y ⟶ X` and `g : Z ⟶ X`. If the base change `pullback.snd f g : Y ×_X Z ⟶ Z` of `f`
along `g` is a monomorphism (for instance an isomorphism), then the part of `Y ×_X Y` over `Z`
lies in the diagonal of `f`: the base change of `Y ×_X Y ⟶ X` along `g` factors through
`pullback.diagonal f` (`CategoryTheory.Limits.pullback.fst_eq_comp_diagonal_of_mono_snd`).

`CategoryTheory.Limits.isPullback_diagonal_baseChange` identifies the base change of a diagonal.
It yields `Scheme.Pullback.mem_range_diagonal_baseChange_iff` for distinct fibre powers.

`CategoryTheory.Limits.isPullback_lift_diagonal_of_hasPullback` shows that the graph of `g` over
`f` is a base change of the diagonal of `f`.

A fibre product `X₁ ×_Y X₂` of `f : X₁ ⟶ Y` and `g : X₂ ⟶ Y` is the base change of the absolute
diagonal `Y ⟶ Y × Y` along `f × g : X₁ × X₂ ⟶ Y × Y` (`CategoryTheory.IsPullback.isPullback_diag`).
In particular this holds for kernel pairs. The product `X₁ × X₂` is any product cone, so that the
statement applies to the image of a product under a functor preserving it.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] {X Y Z : C}

/-- If the base change of `f` along `g` is a monomorphism, then the base change of
`Y ×_X Y ⟶ X` along `g` factors through the diagonal of `f`. -/
theorem pullback.fst_eq_comp_diagonal_of_mono_snd (f : Y ⟶ X) (g : Z ⟶ X) [HasPullback f f]
    [HasPullback (pullback.fst f f ≫ f) g] [HasPullback f g] [Mono (pullback.snd f g)] :
    pullback.fst (pullback.fst f f ≫ f) g =
      (pullback.fst (pullback.fst f f ≫ f) g ≫ pullback.fst f f) ≫ pullback.diagonal f := by
  set k := pullback.fst (pullback.fst f f ≫ f) g
  set h := pullback.snd (pullback.fst f f ≫ f) g
  -- The two projections of `k` to `Y` agree: together with `h` they lift to `Y ×_X Z`, and
  -- the two lifts agree after the monomorphism `Y ×_X Z ⟶ Z`.
  have hl : pullback.lift (k ≫ pullback.fst f f) h
        (by rw [Category.assoc]; exact pullback.condition) =
      pullback.lift (k ≫ pullback.snd f f) h
        (by rw [Category.assoc, ← pullback.condition]; exact pullback.condition) := by
    rw [← cancel_mono (pullback.snd f g)]
    simp
  have key : k ≫ pullback.fst f f = k ≫ pullback.snd f f := by
    simpa using congrArg (· ≫ pullback.fst f g) hl
  apply pullback.hom_ext <;> simp [key]

/-- The diagonal of a pullback is the pullback of the diagonal. -/
theorem isPullback_diagonal_baseChange {C : Type*} [Category* C]
    [HasPullbacks C] {Y X X' : C} (f : Y ⟶ X) (g : X' ⟶ X) :
    IsPullback (pullback.diagonal (pullback.snd f g)) (pullback.fst f g)
      (pullback.map (pullback.snd f g) (pullback.snd f g) f f (pullback.fst f g) (pullback.fst f g)
        g pullback.condition.symm pullback.condition.symm) (pullback.diagonal f) := by
  refine IsPullback.of_isLimit' ⟨by apply pullback.hom_ext <;> simp⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ pullback.fst _ _) ?_ ?_ ?_
  · intro s; apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      apply pullback.hom_ext
      · have h1 := congrArg (· ≫ pullback.fst f f) s.condition
        have h2 := congrArg (· ≫ pullback.snd f f) s.condition
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h1 h2
        simpa only [Category.assoc] using h1.trans h2.symm
      · simpa only [Category.assoc] using congrArg (s.fst ≫ ·)
          (pullback.condition (f := pullback.snd f g) (g := pullback.snd f g))
  · intro s; simpa only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
      using congrArg (· ≫ pullback.fst f f) s.condition
  · intro s m hm _; simpa only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      using congrArg (· ≫ pullback.fst _ _) hm

/-- The graph of `g : Z ⟶ Y` over `f : Y ⟶ X` is a base change of the diagonal of `f`. Mathlib's
`CategoryTheory.Limits.pullback_lift_diagonal_isPullback` assumes that `C` has all pullbacks. -/
theorem isPullback_lift_diagonal_of_hasPullback (g : Z ⟶ Y) (f : Y ⟶ X) [HasPullback f f]
    [HasPullback (g ≫ f) f] :
    IsPullback g (pullback.lift (𝟙 Z) g (by simp)) (pullback.diagonal f)
      (pullback.lift (pullback.fst (g ≫ f) f ≫ g) (pullback.snd (g ≫ f) f)
        (by simp [pullback.condition])) := by
  refine ⟨⟨by ext <;> simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ s.snd ≫ pullback.fst (g ≫ f) f) (fun s ↦ ?_) (fun s ↦ ?_) fun s m _ hm ↦ ?_⟩⟩
  · simpa using (s.condition =≫ pullback.fst f f).symm
  · have h₁ : s.fst = s.snd ≫ pullback.fst (g ≫ f) f ≫ g := by
      simpa using s.condition =≫ pullback.fst f f
    have h₂ : s.fst = s.snd ≫ pullback.snd (g ≫ f) f := by
      simpa using s.condition =≫ pullback.snd f f
    ext <;> simp [← h₁, h₂]
  · simp [← hm]

end CategoryTheory.Limits

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C]

/-- **A fibre product is a base change of the diagonal.** Let `R` be a fibre product of
`f : X₁ ⟶ Y` and `g : X₂ ⟶ Y` with projections `p₁` and `p₂`, and let `P` be a product `X₁ × X₂`
with projections `q₁` and `q₂`. Then `(p₁, p₂) : R ⟶ P` is the base change of the diagonal of `Y`
along `f × g : P ⟶ Y × Y`. -/
theorem IsPullback.isPullback_diag {R X₁ X₂ Y P : C} [HasBinaryProduct Y Y] {f : X₁ ⟶ Y}
    {g : X₂ ⟶ Y} {p₁ : R ⟶ X₁} {p₂ : R ⟶ X₂} (hR : IsPullback p₁ p₂ f g) {q₁ : P ⟶ X₁}
    {q₂ : P ⟶ X₂} (hP : IsLimit (BinaryFan.mk q₁ q₂)) {j : R ⟶ P}
    (h₁ : j ≫ q₁ = p₁) (h₂ : j ≫ q₂ = p₂) :
    IsPullback (p₁ ≫ f) j (diag Y) (prod.lift (q₁ ≫ f) (q₂ ≫ g)) := by
  refine .of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun c ↦ hR.lift (c.snd ≫ q₁) (c.snd ≫ q₂) ?_) (fun c ↦ ?_) (fun c ↦ ?_) fun c m _ hm ↦ ?_)
  · ext
    · simp [reassoc_of% h₁]
    · simp [reassoc_of% h₂, hR.w]
  · have h := c.condition
    exact ((by simpa using (congrArg (· ≫ prod.fst) h).symm : (c.snd ≫ q₁) ≫ f = c.fst)).trans
      (by simpa using congrArg (· ≫ prod.snd) h)
  · simpa using (congrArg (· ≫ prod.fst) c.condition).symm
  · refine BinaryFan.IsLimit.hom_ext hP ?_ ?_
    · simp [h₁]
    · simp [h₂]
  · refine hR.hom_ext ?_ ?_
    · simp [← hm, h₁]
    · simp [← hm, h₂]

end CategoryTheory
