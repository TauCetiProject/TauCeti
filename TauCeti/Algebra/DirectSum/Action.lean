/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Actions on sums of homogeneous pieces

Suppose the homogeneous parameters in an additive family of endomorphisms shift degrees.
Each finite sum of homogeneous parameters then acts on the submodule of finite sums of
homogeneous vectors. This is the scalar-stability argument for the
graded coinduced module and the restricted graded dual. It follows
`TauCeti.Algebra.Category.GradedModuleCat.Coinduced` and Wentao Li's
`TauCeti.Algebra.Module.GradedModule.Product`.
-/

public section

/-- If homogeneous operators shift degrees, a finite sum of homogeneous operators preserves
the space of finite sums of homogeneous vectors. Neither family of pieces has to be independent. -/
theorem AddMonoidHom.apply_mem_range_coeLinearMap {R S B W ι κ : Type*}
    [Semiring R] [Semiring S] [AddCommMonoid B] [Module R B] [AddCommMonoid W] [Module S W]
    [DecidableEq ι] [DecidableEq κ] [VAdd ι κ] {ℬ : ι → Submodule R B} {P : κ → Submodule S W}
    (ρ : B →+ Module.End S W)
    (hρ : ∀ {i j b x}, b ∈ ℬ i → x ∈ P j → ρ b x ∈ P (i +ᵥ j))
    {b : B} (hb : b ∈ LinearMap.range (DirectSum.coeLinearMap ℬ))
    {x : W} (hx : x ∈ LinearMap.range (DirectSum.coeLinearMap P)) :
    ρ b x ∈ LinearMap.range (DirectSum.coeLinearMap P) := by
  rw [DirectSum.range_coeLinearMap] at hb hx ⊢
  induction hb using Submodule.iSup_induction' with
  | mem i b hb =>
    have h : (⨆ j, P j) ≤ (⨆ j, P j).comap (ρ b) :=
      iSup_le fun j _ hy ↦ Submodule.mem_iSup_of_mem (i +ᵥ j) (hρ hb hy)
    exact h hx
  | zero => simp
  | add b c _ _ hb hc =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hb hc
