/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Orthogonality and injectivity along distinguished triangles

Let `P` be a class of objects of a pretriangulated category, stable under shifts, and let
`T : X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` be a distinguished triangle. If every morphism from an object of `P`
to `X₂` factors uniquely through `X₁ ⟶ X₂`, then `X₃` is right orthogonal to `P`. This is the
long exact sequence of `Hom(K, -)` for objects `K` of `P`: surjectivity at `K` kills the image of
`Hom(K, X₂)` in `Hom(K, X₃)`, and injectivity at `K⟦-1⟧` kills the connecting map to
`Hom(K, X₁⟦1⟧)`.

This is how one shows that an object built as a cone is orthogonal to a class of objects
satisfying a lifting property, as for curved modules with projective underlying graded module
and totalizations of short exact sequences.

Dually, `X₃` has no nonzero morphism to any shift of an object `M` if and only if precomposition
with `X₁ ⟶ X₂` is a bijection `Hom(X₂, M⟦n⟧) → Hom(X₁, M⟦n⟧)` for every `n`
(`CategoryTheory.Pretriangulated.forall_hom_shift_eq_zero_iff`), by the long exact sequence of
`Hom(-, M)`.

At a single degree, precomposition with `X₁ ⟶ X₂` is injective on morphisms `X₂ ⟶ B` if and only
if every morphism `X₃ ⟶ B` becomes zero when precomposed with `X₂ ⟶ X₃`
(`CategoryTheory.Pretriangulated.Triangle.mor₁_comp_injective_iff`). Postcomposition with
`X₂ ⟶ X₃` is injective on morphisms `A ⟶ X₂` if and only if every morphism `A ⟶ X₁` becomes zero
when composed with `X₁ ⟶ X₂` (`CategoryTheory.Pretriangulated.Triangle.comp_mor₂_injective_iff`).
In particular one vanishing Hom group is enough:
* precomposition with `X₁ ⟶ X₂` is injective on morphisms `X₂ ⟶ B` when `X₃` has no nonzero
  morphism to `B` (`CategoryTheory.Pretriangulated.Triangle.mor₁_comp_injective`);
* postcomposition with `X₂ ⟶ X₃` is injective on morphisms `A ⟶ X₂` when `A` has no nonzero
  morphism to `X₁` (`CategoryTheory.Pretriangulated.Triangle.comp_mor₂_injective`);
* precomposition with `X₂ ⟶ X₃` is injective on morphisms `X₃ ⟶ B` when `X₁⟦1⟧` has no nonzero
  morphism to `B` (`CategoryTheory.Pretriangulated.Triangle.mor₂_comp_injective`);
* postcomposition with `X₁ ⟶ X₂` is injective on morphisms `A ⟶ X₁` when `A` has no nonzero
  morphism to `X₃⟦-1⟧` (`CategoryTheory.Pretriangulated.Triangle.comp_mor₁_injective`).
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C) [P.IsStableUnderShift ℤ]

/-- Let `T` be a distinguished triangle such that, for every object `K` of a shift-stable class
`P`, composition with `T.mor₁` is a bijection from morphisms `K ⟶ T.obj₁` to morphisms
`K ⟶ T.obj₂`. Then `T.obj₃` is right orthogonal to `P`. -/
theorem rightOrthogonal_obj₃_of_bijective (T : Triangle C) (hT : T ∈ distTriang C)
    (H : ∀ K, P K → Function.Bijective fun f : K ⟶ T.obj₁ ↦ f ≫ T.mor₁) :
    P.rightOrthogonal T.obj₃ := by
  intro K φ hK
  -- The connecting morphism `φ ≫ T.mor₃` vanishes: its unshift by `-1` lands in `T.obj₁` and
  -- becomes zero after composing with `T.mor₁`, so it is zero by injectivity at `K⟦-1⟧`.
  have hφ : φ ≫ T.mor₃ = 0 := by
    let e := shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)
    have h₀ : ((φ ≫ T.mor₃)⟦(-1 : ℤ)⟧' ≫ e.hom.app T.obj₁) ≫ T.mor₁ = 0 ≫ T.mor₁ := by
      have hn := e.hom.naturality T.mor₁
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_map] at hn
      rw [Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp, Category.assoc,
        comp_distTriang_mor_zero₃₁ T hT, comp_zero, Functor.map_zero, zero_comp, zero_comp]
    have h₁ := (H _ (P.le_shift (-1 : ℤ) K hK)).1 h₀
    rw [Preadditive.IsIso.comp_right_eq_zero] at h₁
    exact ((shiftFunctor C (-1 : ℤ)).map_eq_zero_iff).1 h₁
  obtain ⟨ψ, rfl⟩ := Triangle.coyoneda_exact₃ T hT φ hφ
  obtain ⟨χ, rfl⟩ := (H K hK).2 ψ
  rw [Category.assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero]

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Pretriangulated

open Limits

-- The full name `CategoryTheory.shiftFunctor`: in the `Triangle.` declarations below, a bare
-- `shiftFunctor` would resolve to `Triangle.shiftFunctor`.
variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, precomposition with `X₁ ⟶ X₂` is
injective on morphisms `X₂ ⟶ B` if and only if every morphism `X₃ ⟶ B` becomes zero when
precomposed with `X₂ ⟶ X₃`. -/
theorem Triangle.mor₁_comp_injective_iff (T : Triangle D) (hT : T ∈ distTriang D) {B : D} :
    (Function.Injective fun g : T.obj₂ ⟶ B ↦ T.mor₁ ≫ g) ↔ ∀ φ : T.obj₃ ⟶ B, T.mor₂ ≫ φ = 0 := by
  refine ⟨fun h φ ↦ h ?_, fun h ↦ ?_⟩
  · simp only [comp_distTriang_mor_zero₁₂_assoc T hT, zero_comp, comp_zero]
  · -- the function is the additive map `Preadditive.leftComp B T.mor₁`, by definition of
    -- `leftComp`
    refine (injective_iff_map_eq_zero (Preadditive.leftComp B T.mor₁)).2 fun g hg ↦ ?_
    obtain ⟨φ, rfl⟩ := T.yoneda_exact₂ hT g hg
    exact h φ

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, precomposition with `X₁ ⟶ X₂` is
injective on morphisms `X₂ ⟶ B` when `X₃` has no nonzero morphism to `B`. -/
theorem Triangle.mor₁_comp_injective (T : Triangle D) (hT : T ∈ distTriang D) {B : D}
    (h : ∀ φ : T.obj₃ ⟶ B, φ = 0) : Function.Injective fun g : T.obj₂ ⟶ B ↦ T.mor₁ ≫ g :=
  (T.mor₁_comp_injective_iff hT).2 fun φ ↦ by rw [h φ, comp_zero]

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, precomposition with `X₂ ⟶ X₃` is
injective on morphisms `X₃ ⟶ B` when `X₁⟦1⟧` has no nonzero morphism to `B`. -/
theorem Triangle.mor₂_comp_injective (T : Triangle D) (hT : T ∈ distTriang D) {B : D}
    (h : ∀ φ : T.obj₁⟦(1 : ℤ)⟧ ⟶ B, φ = 0) :
    Function.Injective fun g : T.obj₃ ⟶ B ↦ T.mor₂ ≫ g :=
  -- by definition of `Triangle.rotate`, `T.rotate` has first map `T.mor₂` and third vertex
  -- `T.obj₁⟦1⟧`
  T.rotate.mor₁_comp_injective (rot_of_distTriang _ hT) h

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, postcomposition with `X₂ ⟶ X₃` is
injective on morphisms `A ⟶ X₂` if and only if every morphism `A ⟶ X₁` becomes zero when composed
with `X₁ ⟶ X₂`. -/
theorem Triangle.comp_mor₂_injective_iff (T : Triangle D) (hT : T ∈ distTriang D) {A : D} :
    (Function.Injective fun f : A ⟶ T.obj₂ ↦ f ≫ T.mor₂) ↔ ∀ φ : A ⟶ T.obj₁, φ ≫ T.mor₁ = 0 := by
  refine ⟨fun h φ ↦ h ?_, fun h ↦ ?_⟩
  · simp only [Category.assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero, zero_comp]
  · -- the function is the additive map `Preadditive.rightComp A T.mor₂`, by definition of
    -- `rightComp`
    refine (injective_iff_map_eq_zero (Preadditive.rightComp A T.mor₂)).2 fun f hf ↦ ?_
    obtain ⟨φ, rfl⟩ := T.coyoneda_exact₂ hT f hf
    exact h φ

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, postcomposition with `X₂ ⟶ X₃` is
injective on morphisms `A ⟶ X₂` when `A` has no nonzero morphism to `X₁`. -/
theorem Triangle.comp_mor₂_injective (T : Triangle D) (hT : T ∈ distTriang D) {A : D}
    (h : ∀ φ : A ⟶ T.obj₁, φ = 0) : Function.Injective fun f : A ⟶ T.obj₂ ↦ f ≫ T.mor₂ :=
  (T.comp_mor₂_injective_iff hT).2 fun φ ↦ by rw [h φ, zero_comp]

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, postcomposition with `X₁ ⟶ X₂` is
injective on morphisms `A ⟶ X₁` when `A` has no nonzero morphism to `X₃⟦-1⟧`. -/
theorem Triangle.comp_mor₁_injective (T : Triangle D) (hT : T ∈ distTriang D) {A : D}
    (h : ∀ φ : A ⟶ T.obj₃⟦(-1 : ℤ)⟧, φ = 0) :
    Function.Injective fun f : A ⟶ T.obj₁ ↦ f ≫ T.mor₁ :=
  -- by definition of `Triangle.invRotate`, `T.invRotate` has first vertex `T.obj₃⟦-1⟧` and
  -- second map `T.mor₁`
  T.invRotate.comp_mor₂_injective (inv_rot_of_distTriang _ hT) h

/-- The third object of a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` has no nonzero
morphism to any shift of `M` if and only if precomposition with `X₁ ⟶ X₂` is a bijection
`Hom(X₂, M⟦n⟧) → Hom(X₁, M⟦n⟧)` for every `n`. -/
theorem forall_hom_shift_eq_zero_iff {T : Triangle D} (hT : T ∈ distTriang D) (M : D) :
    (∀ (n : ℤ) (φ : T.obj₃ ⟶ M⟦n⟧), φ = 0) ↔
      ∀ n : ℤ, Function.Bijective fun g : T.obj₂ ⟶ M⟦n⟧ ↦ T.mor₁ ≫ g := by
  -- Shifting by `1` identifies morphisms `X ⟶ M⟦n⟧` with morphisms `X⟦1⟧ ⟶ M⟦n + 1⟧`.
  let e (n : ℤ) : (M⟦n⟧)⟦(1 : ℤ)⟧ ≅ M⟦n + 1⟧ := (shiftFunctorAdd' D n 1 (n + 1) rfl).symm.app M
  constructor
  · intro h n
    refine ⟨T.mor₁_comp_injective hT (h n), fun k ↦ ?_⟩
    -- `k` extends along `X₁ ⟶ X₂` since its composite with `X₃⟦-1⟧ ⟶ X₁` vanishes.
    have hrot := inv_rot_of_distTriang T hT
    have key (k' : T.invRotate.obj₂ ⟶ M⟦n⟧) : ∃ g, k' = T.invRotate.mor₂ ≫ g :=
      Triangle.yoneda_exact₂ _ hrot k' (by
        apply (shiftFunctor D (1 : ℤ)).map_injective
        rw [Functor.map_zero, ← cancel_mono (e n).hom, zero_comp]
        have h' := h (n + 1) (((shiftFunctorCompIsoId D (-1 : ℤ) 1 (by lia)).app T.obj₃).inv ≫
          (T.invRotate.mor₁ ≫ k')⟦1⟧' ≫ (e n).hom)
        exact (Iso.cancel_iso_inv_left _ _ _).1 (h'.trans comp_zero.symm))
    obtain ⟨g, hg⟩ := key k
    -- `T.invRotate.mor₂` is `T.mor₁` by definition of `Triangle.invRotate`
    exact ⟨g, hg.symm⟩
  · intro h n φ
    -- The composite `X₂ ⟶ X₃ ⟶ M⟦n⟧` vanishes on `X₁`, so it is zero.
    have h₂ : T.mor₂ ≫ φ = 0 :=
      (h n).1 (by dsimp only; rw [comp_distTriang_mor_zero₁₂_assoc _ hT, comp_zero, zero_comp])
    obtain ⟨ψ, rfl⟩ := Triangle.yoneda_exact₃ T hT φ h₂
    -- `ψ : X₁⟦1⟧ ⟶ M⟦n⟧` extends along `X₁⟦1⟧ ⟶ X₂⟦1⟧`.
    let e' : M⟦n⟧ ≅ (M⟦n - 1⟧)⟦(1 : ℤ)⟧ := (shiftFunctorAdd' D (n - 1) 1 n (by lia)).app M
    obtain ⟨θ, hθ⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (ψ ≫ e'.hom)
    obtain ⟨χ, rfl⟩ := (h (n - 1)).2 θ
    rw [← cancel_mono e'.hom, Category.assoc, ← hθ, Functor.map_comp,
      comp_distTriang_mor_zero₃₁_assoc _ hT, zero_comp, zero_comp]

end CategoryTheory.Pretriangulated
