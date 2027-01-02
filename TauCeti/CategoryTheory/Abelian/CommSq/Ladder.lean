/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# The Mayer–Vietoris sequence of a ladder

Given a commutative ladder in an abelian category

```text
X₁ --f--> X₂ --g--> X₃ --h--> X₄
|α        |β        |γ        |δ
Y₁ --f'-> Y₂ --g'-> Y₃ --h'-> Y₄
```

with exact rows, `α` an epimorphism and `δ` a monomorphism, the sequence `X₂ ⟶ Y₂ ⊞ X₃ ⟶ Y₃` with
maps `(β, g)` and `(g', -γ)` is exact (`CategoryTheory.CommSq.exact_shortComplex'_of_epi_of_mono`).
In a ladder of long exact sequences in which every third vertical map is an isomorphism this gives
the middle term of the Mayer–Vietoris sequence, the Barratt–Whitehead lemma. The version for
additive groups and identities in place of `α` and `δ` is `Function.Exact.prod_sub`.

## References

* M. G. Barratt and J. H. C. Whitehead, *The first nonvanishing group of an `(n+1)`-ad*,
  Proc. London Math. Soc. (3) 6 (1956), 417–439.
* The proof lifts an element along `g` and corrects the lift by an element of `X₁`, both up to
  refinements. It follows Mathlib's proof of the four lemma,
  `CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono'`
  (`Mathlib/CategoryTheory/Abelian/DiagramLemmas/Four.lean`), which uses the same argument.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- **The Mayer–Vietoris sequence of a ladder at its middle term.** Given a commutative diagram

```text
X₁ --f--> X₂ --g--> X₃ --h--> X₄
|α        |β        |γ        |δ
Y₁ --f'-> Y₂ --g'-> Y₃ --h'-> Y₄
```

whose top row is exact at `X₃` and composes to zero at `X₂`, whose bottom row is exact at `Y₂` and
composes to zero at `Y₃`, with `α` an epimorphism and `δ` a monomorphism, the sequence
`X₂ ⟶ Y₂ ⊞ X₃ ⟶ Y₃` with maps `(β, g)` and `(g', -γ)` is exact. -/
theorem CommSq.exact_shortComplex'_of_epi_of_mono {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C} {f : X₁ ⟶ X₂}
    {g : X₂ ⟶ X₃} {h : X₃ ⟶ X₄} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃} {h' : Y₃ ⟶ Y₄} {α : X₁ ⟶ Y₁}
    {β : X₂ ⟶ Y₂} {γ : X₃ ⟶ Y₃} {δ : X₄ ⟶ Y₄} [Epi α] [Mono δ] (hfg : f ≫ g = 0) {hgh : g ≫ h = 0}
    (hX : (ShortComplex.mk g h hgh).Exact) {hfg' : f' ≫ g' = 0}
    (hY : (ShortComplex.mk f' g' hfg').Exact) (hgh' : g' ≫ h' = 0) (hαβ : f ≫ β = α ≫ f')
    (sq : CommSq β g g' γ) (hγδ : h ≫ δ = γ ≫ h') : sq.shortComplex'.Exact := by
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A z hz ↦ ?_
  obtain ⟨y, x, rfl⟩ : ∃ y x, z = biprod.lift y x :=
    ⟨z ≫ biprod.fst, z ≫ biprod.snd, biprod.hom_ext _ _ (by simp) (by simp)⟩
  have hyx : y ≫ g' = x ≫ γ := by simpa [← sub_eq_add_neg, sub_eq_zero] using hz
  -- `x` lifts to `X₂`, and the lift is corrected by the image of `X₁`.
  obtain ⟨A₁, π₁, _, x₂, hx₂⟩ := hX.exact_up_to_refinements x <| by
    rw [← cancel_mono δ, Category.assoc, hγδ, ← reassoc_of% hyx, hgh', comp_zero, zero_comp]
  dsimp at hx₂
  obtain ⟨A₂, π₂, _, y₁, hy₁⟩ := hY.exact_up_to_refinements (π₁ ≫ y - x₂ ≫ β) <| by
    simp [hyx, sq.w, reassoc_of% hx₂]
  obtain ⟨A₃, π₃, _, x₁, hx₁⟩ := surjective_up_to_refinements_of_epi α y₁
  dsimp at hy₁
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, epi_comp _ _, π₃ ≫ π₂ ≫ x₂ + x₁ ≫ f, ?_⟩
  apply biprod.hom_ext
  · have : π₃ ≫ π₂ ≫ (π₁ ≫ y - x₂ ≫ β) = x₁ ≫ f ≫ β := by
      rw [hy₁, reassoc_of% hx₁, hαβ]
    simpa [sub_eq_iff_eq_add'] using this
  · simp [hx₂, hfg]

end CategoryTheory
