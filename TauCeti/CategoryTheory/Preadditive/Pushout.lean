/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.WeakLimits.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Pushouts on kernels along split epimorphisms

Let `p : B ⟶ Y` be a split epimorphism over `D`. The induced map from a weak kernel of
`B ⟶ D` to a kernel of `Y ⟶ D`, together with `p`, forms a pushout. Indeed, the difference
of the identity of `B` and the projector defined by a section of `p` factors through the weak
kernel. Every compatible cocone therefore descends along `p`.
-/

public section

namespace CategoryTheory.IsPushout

open Category Limits

variable {C : Type*} [Category* C] [Preadditive C]

/-- A split epimorphism over a common target induces a pushout on kernels. For the lower
row it suffices to have a monomorphism killed by the map to the common target. -/
theorem of_isWeakLimit_kernelFork_of_isSplitEpi
    {A B D X Y : C} {i : A ⟶ B} {g : B ⟶ D} {w : i ≫ g = 0}
    (hi : IsWeakLimit (KernelFork.ofι i w)) {j : X ⟶ Y} [Mono j] {q : Y ⟶ D}
    (hj : j ≫ q = 0) {p : B ⟶ Y} [IsSplitEpi p] (hp : p ≫ q = g)
    {a : A ⟶ X} (ha : i ≫ p = a ≫ j) : IsPushout i a p j := by
  have lift {Z : C} (u : Z ⟶ B) (hu : u ≫ g = 0) : ∃ t : Z ⟶ A, t ≫ i = u :=
    ⟨hi.lift (KernelFork.ofι u hu), hi.fac (KernelFork.ofι u hu) WalkingParallelPair.zero⟩
  obtain ⟨k, hk⟩ := lift (p ≫ section_ p - 𝟙 B)
    (by rw [← hp, Preadditive.sub_comp]; simp)
  have hka : k ≫ a = 0 := by
    rw [← cancel_mono j, assoc, ← ha, ← assoc, hk, Preadditive.sub_comp]
    simp
  obtain ⟨l, hl⟩ := lift (j ≫ section_ p) (by rw [← hp]; simp [hj])
  have hla : l ≫ a = 𝟙 X := by
    rw [← cancel_mono j, assoc, ← ha, ← assoc, hl]
    simp
  refine IsPushout.of_isColimit' ⟨ha⟩ (PushoutCocone.IsColimit.mk ha
    (fun s ↦ section_ p ≫ s.inl) ?_ ?_ ?_)
  · intro s
    suffices h : (p ≫ section_ p - 𝟙 B) ≫ s.inl = 0 by
      simpa only [Preadditive.sub_comp, id_comp, assoc, sub_eq_zero] using h
    rw [← hk, assoc, s.condition, ← assoc, hka, zero_comp]
  · intro s
    rw [← assoc, ← hl, assoc, s.condition, ← assoc, hla, id_comp]
  · intro s m hm _
    rw [← hm, ← assoc, IsSplitEpi.id, id_comp]

end CategoryTheory.IsPushout
