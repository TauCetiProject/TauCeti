/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset

/-!
# Bi-invariant functions on a group

`Subgroup.IsBiInvariant K f` means that `f` is unchanged by left and right multiplication by
members of `K`, or equivalently is constant on each double coset `K x K`. This file provides
left and right invariance and closure under post-composition and pointwise algebraic operations.

## Attribution

The definition is adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>),
file `SFVKMathlib/MeasureTheory/Group/GelfandPair.lean` (`Subgroup.IsBiInvariant`).
-/

public section

variable {G : Type*} [Group G]

namespace Subgroup

/-- A function on `G` is **bi-invariant** under the subgroup `K` when `f (k₁ x k₂) = f x` for all
`k₁ k₂ ∈ K` and `x : G`. -/
def IsBiInvariant {V : Type*} (K : Subgroup G) (f : G → V) : Prop :=
  ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ x, f (k₁ * x * k₂) = f x

/-- The defining property of bi-invariance. -/
theorem isBiInvariant_iff {V : Type*} {K : Subgroup G} {f : G → V} :
    K.IsBiInvariant f ↔ ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ x, f (k₁ * x * k₂) = f x :=
  Iff.rfl

/-- Bi-invariance is equivalent to being constant on each double coset. -/
theorem isBiInvariant_iff_forall_mem_doubleCoset {V : Type*} {K : Subgroup G} {f : G → V} :
    K.IsBiInvariant f ↔ ∀ x y, y ∈ DoubleCoset.doubleCoset x K K → f y = f x := by
  constructor
  · intro hf x y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    exact hf a ha b hb x
  · intro hf a ha b hb x
    exact hf x (a * x * b) (DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b, hb, rfl⟩)

/-- Every function is bi-invariant under the trivial subgroup. -/
@[simp]
theorem isBiInvariant_bot {V : Type*} (f : G → V) : (⊥ : Subgroup G).IsBiInvariant f := by
  intro k₁ hk₁ k₂ hk₂ x
  rw [mem_bot] at hk₁ hk₂
  rw [hk₁, hk₂, one_mul, mul_one]

/-- A bi-invariant function is invariant under left multiplication by `K`. -/
theorem IsBiInvariant.apply_mul_left {V : Type*} {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) {k : G} (hk : k ∈ K) (x : G) : f (k * x) = f x := by
  simpa using hf k hk 1 K.one_mem x

/-- A bi-invariant function is invariant under right multiplication by `K`. -/
theorem IsBiInvariant.apply_mul_right {V : Type*} {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) {k : G} (hk : k ∈ K) (x : G) : f (x * k) = f x := by
  simpa using hf 1 K.one_mem k hk x

/-- A constant function is bi-invariant under every subgroup. -/
@[simp]
theorem isBiInvariant_const {V : Type*} (K : Subgroup G) (c : V) :
    K.IsBiInvariant (fun _ => c) := by
  intro k₁ _ k₂ _ x
  rfl

/-- Post-composition preserves bi-invariance. -/
theorem IsBiInvariant.comp {V W : Type*} {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) (g : V → W) : K.IsBiInvariant (g ∘ f) := by
  intro k₁ hk₁ k₂ hk₂ x
  exact congrArg g (hf k₁ hk₁ k₂ hk₂ x)

/-- The sum of bi-invariant functions is bi-invariant. -/
theorem IsBiInvariant.add {V : Type*} [Add V] {K : Subgroup G} {f h : G → V}
    (hf : K.IsBiInvariant f) (hh : K.IsBiInvariant h) : K.IsBiInvariant (f + h) := by
  intro k₁ hk₁ k₂ hk₂ x
  simp only [Pi.add_apply, hf k₁ hk₁ k₂ hk₂ x, hh k₁ hk₁ k₂ hk₂ x]

/-- Scalar multiplication preserves bi-invariance. -/
theorem IsBiInvariant.smul {S V : Type*} [SMul S V] {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) (c : S) : K.IsBiInvariant (c • f) :=
  hf.comp (c • ·)

/-- The pointwise product of bi-invariant functions is bi-invariant. -/
theorem IsBiInvariant.mul {V : Type*} [Mul V] {K : Subgroup G} {f h : G → V}
    (hf : K.IsBiInvariant f) (hh : K.IsBiInvariant h) : K.IsBiInvariant (f * h) := by
  intro k₁ hk₁ k₂ hk₂ x
  simp only [Pi.mul_apply, hf k₁ hk₁ k₂ hk₂ x, hh k₁ hk₁ k₂ hk₂ x]

/-- Negation preserves bi-invariance. -/
theorem IsBiInvariant.neg {V : Type*} [Neg V] {K : Subgroup G} {f : G → V}
    (hf : K.IsBiInvariant f) : K.IsBiInvariant (-f) :=
  hf.comp (-·)

end Subgroup
