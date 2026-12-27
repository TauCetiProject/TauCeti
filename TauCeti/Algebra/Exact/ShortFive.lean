/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma

/-!
# The short five lemma for groups

Given a commutative diagram of groups

```text
M₁ --f₁--> M₂ --f₂--> M₃
|i₁        |i₂        |i₃
N₁ --g₁--> N₂ --g₂--> N₃
```

with exact rows, `f₂` surjective, `g₁` injective and `i₁`, `i₃` bijective, the middle map `i₂` is
bijective (`MonoidHom.bijective_of_bijective_of_bijective_of_shortExact`, with additive counterpart
`AddMonoidHom.bijective_of_bijective_of_bijective_of_shortExact`). This is the case of short exact
rows of the five lemma of `Mathlib.Algebra.FiveLemma`, without the trivial outer terms.
-/

public section

/-- **The short five lemma.** In a commutative diagram of groups with exact rows `M₁ → M₂ → M₃` and
`N₁ → N₂ → N₃`, where `M₂ → M₃` is surjective and `N₁ → N₂` is injective, the middle vertical map
is bijective if the outer two are. -/
@[to_additive /-- **The short five lemma.** In a commutative diagram of additive groups with exact
rows `M₁ → M₂ → M₃` and `N₁ → N₂ → N₃`, where `M₂ → M₃` is surjective and `N₁ → N₂` is injective,
the middle vertical map is bijective if the outer two are. -/]
theorem MonoidHom.bijective_of_bijective_of_bijective_of_shortExact
    {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [Group M₁] [Group M₂] [Group M₃] [Group N₁] [Group N₂] [Group N₃]
    {f₁ : M₁ →* M₂} {f₂ : M₂ →* M₃} {g₁ : N₁ →* N₂} {g₂ : N₂ →* N₃}
    {i₁ : M₁ →* N₁} {i₂ : M₂ →* N₂} {i₃ : M₃ →* N₃}
    (hc₁ : g₁.comp i₁ = i₂.comp f₁) (hc₂ : g₂.comp i₂ = i₃.comp f₂)
    (hf : Function.MulExact f₁ f₂) (hf₂ : Function.Surjective f₂)
    (hg : Function.MulExact g₁ g₂) (hg₁ : Function.Injective g₁)
    (hi₁ : Function.Bijective i₁) (hi₃ : Function.Bijective i₃) : Function.Bijective i₂ := by
  have hf₁ : Function.Injective f₁ := by
    refine .of_comp (f := i₂) ?_
    rw [← coe_comp, ← hc₁]
    exact hg₁.comp hi₁.1
  have hg₂ : Function.Surjective g₂ := by
    refine .of_comp (g := i₂) ?_
    rw [← coe_comp, hc₂]
    exact hi₃.2.comp hf₂
  -- Extend the rows to `M₁ →1→ M₁ → M₂ → M₃ →1→ M₃` and `N₁ →1→ N₁ → N₂ → N₃ →1→ N₃`.
  exact bijective_of_surjective_of_bijective_of_bijective_of_injective 1 f₁ f₂ 1 1 g₁ g₂ 1
    i₁ i₁ i₂ i₃ i₃ (by ext; simp) hc₁ hc₂ (by ext; simp)
    (fun a ↦ by simp [map_eq_one_iff f₁ hf₁]) hf (fun a ↦ iff_of_true rfl (hf₂ a))
    (fun b ↦ by simp [map_eq_one_iff g₁ hg₁]) hg (fun b ↦ iff_of_true rfl (hg₂ b))
    hi₁.2 hi₁ hi₃ hi₃.1
