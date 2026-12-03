/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
import TauCeti.CategoryTheory.Comma.Over.LiftingProperty
import TauCeti.CategoryTheory.Comma.Presheaf.Pullback

/-!
# Base change of right anodyne maps along left fibrations

The pullback of a right anodyne map along a left fibration is right anodyne
(`SSet.rightAnodyneExtensions.of_isPullback`), and dually the pullback of a left anodyne map along
a right fibration is left anodyne (`SSet.leftAnodyneExtensions.of_isPullback`). In the terminology
of Joyal and Lurie, left fibrations are smooth and right fibrations are proper.

A monomorphism `i : A ⟶ B` is right anodyne as soon as there is a homotopy from the identity of
`B` to a map into `A` which preserves `A` throughout
(`SSet.rightAnodyneExtensions.of_homotopy`). For `0 < i`, the map `Δ[n] ⊗ Δ[1] ⟶ Δ[n]`
sending `(x, 0)` to `x` and `(x, 1)` to `max x i` is such a homotopy for the horn `Λ[n, i]`. Such
homotopies lift along left fibrations, which proves the claim for horn inclusions. The general case
follows since base change of simplicial sets is a left adjoint
(`CategoryTheory.Over.isLeftAdjoint_pullback_comp_forget`).

## References

* J. Lurie, *Higher Topos Theory*, Definition 4.1.2.9 and Proposition 4.1.2.15.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 4.4.11.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {A B X Y : SSet.{u}}

/-- A monomorphism `i : A ⟶ B` is right anodyne if there is a homotopy `H` from the identity of `B`
to a map `i ∘ r` with values in `A`, whose restriction to `A` takes values in `A`. -/
lemma rightAnodyneExtensions.of_homotopy {i : A ⟶ B} [Mono i] (H : B ⊗ Δ[1] ⟶ B)
    (h₀ : ι₀ ≫ H = 𝟙 B) (r : B ⟶ A) (hr : ι₁ ≫ H = r ≫ i) (k : A ⊗ Δ[1] ⟶ A)
    (hk : i ▷ Δ[1] ≫ H = k ≫ i) : rightAnodyneExtensions i := by
  rw [rightAnodyneExtensions_eq_llp]
  intro E S p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hrk : i ≫ r = ι₁ ≫ k := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, ← hr, ← hk, ι₁_comp_assoc]
  have hk₀ : ι₀ ≫ k = 𝟙 A := by
    rw [← cancel_mono i, Category.assoc, ← hk, ι₀_comp_assoc, h₀, Category.comp_id,
      Category.id_comp]
  -- Lift the homotopy `H ≫ b` backwards from `r ≫ a`, extending `k ≫ a`, and restrict to its start.
  obtain ⟨L, -, hL, hLp⟩ := exists_lift_cylinder_ι₁_of_mono i p (H ≫ b) (r ≫ a) (k ≫ a)
    (by simp [sq.w, reassoc_of% hr]) (by simp [sq.w, reassoc_of% hk]) (by rw [reassoc_of% hrk])
  refine ⟨⟨ι₀ ≫ L, ?_, ?_⟩⟩
  · rw [← ι₀_comp_assoc, hL, reassoc_of% hk₀]
  · rw [Category.assoc, hLp, reassoc_of% h₀]

/-- The pullback along a left fibration of a monomorphism which admits a homotopy as in
`SSet.rightAnodyneExtensions.of_homotopy` is right anodyne. -/
private lemma rightAnodyneExtensions_of_isPullback_of_homotopy {i : A ⟶ B} [Mono i]
    {i' : X ⟶ Y} {t : X ⟶ A} {y : Y ⟶ B} [LeftFibration y] (sq : IsPullback t i' i y)
    (H : B ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = 𝟙 B) (r : B ⟶ A) (hr : ι₁ ≫ H = r ≫ i)
    (k : A ⊗ Δ[1] ⟶ A) (hk : i ▷ Δ[1] ≫ H = k ≫ i) : rightAnodyneExtensions i' := by
  have : Mono i' := (monomorphisms SSet.{u}).of_isPullback sq ‹Mono i›
  have := (leftAnodyneExtensions_ι₀ Y).hasLiftingProperty y
  -- Lift the homotopy on `B` to one on `Y` starting at the identity.
  have hc : CommSq (𝟙 Y) ι₀ y (y ▷ Δ[1] ≫ H) := ⟨by rw [ι₀_comp_assoc, h₀]; simp⟩
  refine .of_homotopy hc.lift hc.fac_left
    (sq.lift (y ≫ r) (ι₁ ≫ hc.lift) ?_) (sq.lift_snd _ _ _).symm
    (sq.lift (t ▷ Δ[1] ≫ k) (i' ▷ Δ[1] ≫ hc.lift) ?_) (sq.lift_snd _ _ _).symm
  · rw [Category.assoc, Category.assoc, hc.fac_right, ι₁_comp_assoc, hr]
  · rw [Category.assoc, Category.assoc, hc.fac_right, ← hk, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, sq.w]

/-- The map `Δ[n] ⊗ Δ[1] ⟶ Δ[n]` sending `(x, 0)` to `x` and `(x, 1)` to `max x i`. -/
private noncomputable def maxHomotopy (n : ℕ) (i : Fin (n + 1)) :
    (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app m := ↾fun p ↦ stdSimplex.objMk
    ⟨fun k ↦ if stdSimplex.asOrderHom p.2 k = 0 then stdSimplex.asOrderHom p.1 k
      else max (stdSimplex.asOrderHom p.1 k) i,
      fun k l hkl ↦ by
        have h₁ := (stdSimplex.asOrderHom p.1).monotone hkl
        have h₂ := (stdSimplex.asOrderHom p.2).monotone hkl
        dsimp only
        split_ifs with hk hl hl
        · exact h₁
        · exact h₁.trans (le_max_left _ _)
        · exact absurd (Fin.le_zero_iff.1 (hl ▸ h₂)) hk
        · exact max_le_max_right _ h₁⟩
  naturality m m' φ := by
    ext p
    rfl

/-- The pullback of the horn inclusion `Λ[n, i] ⟶ Δ[n]` with `0 < i` along a left fibration is
right anodyne. -/
private lemma rightAnodyneExtensions_of_isPullback_horn {n : ℕ} {i : Fin (n + 1)} (hi : 0 < i)
    {i' : X ⟶ Y} {t : X ⟶ Λ[n, i]} {y : Y ⟶ Δ[n]} [LeftFibration y]
    (sq : IsPullback t i' Λ[n, i].ι y) : rightAnodyneExtensions i' := by
  refine rightAnodyneExtensions_of_isPullback_of_homotopy sq (maxHomotopy n i) ?_
    (Subcomplex.lift (ι₁ ≫ maxHomotopy n i) ?_) (Subcomplex.lift_ι _ _).symm
    (Subcomplex.lift (Λ[n, i].ι ▷ Δ[1] ≫ maxHomotopy n i) ?_) (Subcomplex.lift_ι _ _).symm
  · ext ⟨⟨m⟩⟩ p
    rfl
  · rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
    refine (mem_horn_iff_notMem_range _ _).2 ⟨0, hi.ne, ?_⟩
    rintro ⟨k, hk⟩
    have : max (x k) i = 0 := hk
    exact hi.ne' (Fin.le_zero_iff.1 (this ▸ le_max_right _ _))
  · rintro ⟨⟨m⟩⟩ _ ⟨⟨⟨x, hx⟩, s⟩, rfl⟩
    obtain ⟨j, hj, hjx⟩ := (mem_horn_iff_notMem_range _ _).1 hx
    refine (mem_horn_iff_notMem_range _ _).2 ⟨j, hj, ?_⟩
    rintro ⟨k, hk⟩
    have hk : (if s k = 0 then x k else max (x k) i) = j := hk
    split_ifs at hk with h
    · exact hjx ⟨k, hk⟩
    · rcases max_choice (x k) i with h' | h'
      · exact hjx ⟨k, h'.symm.trans hk⟩
      · exact hj (hk.symm.trans h')

/-- The pullback of a right anodyne map along a left fibration is right anodyne. -/
theorem rightAnodyneExtensions.of_isPullback {i : A ⟶ B} {i' : X ⟶ Y} {t : X ⟶ A} {y : Y ⟶ B}
    [LeftFibration y] (sq : IsPullback t i' i y) (hi : rightAnodyneExtensions i) :
    rightAnodyneExtensions i' := by
  have : (Over.pullback y ⋙ Over.forget Y).IsLeftAdjoint :=
    Over.isLeftAdjoint_pullback_comp_forget.{u} y
  rw [rightAnodyneExtensions_eq_llp_rlp] at hi ⊢
  refine llp_of_isPullback (I := rightHornInclusions.{u})
    (fun P Q P' Q' j j' p q z b hj sq₁ sq₂ ↦ ?_) hi sq
  have : LeftFibration q := .of_isPullback sq₂.flip
  obtain @⟨n, k, hk⟩ := hj
  rw [← rightAnodyneExtensions_eq_llp_rlp]
  exact rightAnodyneExtensions_of_isPullback_horn hk sq₁

/-- The pullback of a left anodyne map along a right fibration is left anodyne. -/
theorem leftAnodyneExtensions.of_isPullback {i : A ⟶ B} {i' : X ⟶ Y} {t : X ⟶ A} {y : Y ⟶ B}
    [RightFibration y] (sq : IsPullback t i' i y) (hi : leftAnodyneExtensions i) :
    leftAnodyneExtensions i' := by
  rw [← rightAnodyneExtensions_opFunctor_map_iff] at hi ⊢
  exact hi.of_isPullback (sq.map opFunctor)

end SSet
