/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/-!
# Frames of integer characters

A *character frame* over a set of points `X`, index type `J`, axis type `T` and value group `Γ`
attaches an integer character `deg j ∈ ℤ^T` to each index `j ∈ J` and a vector of radii
`ρ(x) ∈ Γ^T` to each point `x ∈ X`. The weight of `j` at `x` is the pairing `⟨deg j, ρ(x)⟩`.
On the extended index set `J ⊕ T`, each axis `t ∈ T` carries the unit character `e_t`, value `0`,
and weight `ρ(x)_t`.

This file develops the basic definitions and properties of character frames:

* `TauCeti.CharacterFrame`: the bundled structure of characters and radii.
* `CharacterFrame.weight`, `CharacterFrame.char`, `CharacterFrame.IsActive`: weights, extended
  characters, and the active set at each point (for a given value function `v : X → J → Γ`).
* `CharacterFrame.HasBounds`: nonnegative radii and values bounded above by weights.
* `CharacterFrame.IsAnchored`: existence of a positive integer `m` such that every point and axis
  have an active index of character `-m • e_t`.
* `CharacterFrame.Refines`: the preorder of refinements preserving bounds from above on weights,
  zero radii, and equal, zero and nonpositive characters.
* `CharacterFrame.IsAdmissible`, `CharacterFrame.RefinesComparisons`: admissibility of integer
  comparisons and refinement of a set of comparisons over a base frame.

These definitions are purely combinatorial and carry no valuation hypothesis. They support the
subdivision and ample-refinement theory used to build regular resolving centres from presentations
of marked algebras.
-/

public section

namespace TauCeti

/-- A *character frame* over points `X`, indices `J`, axes `T`, and values in `Γ`: an integer
character `deg j ∈ ℤ^T` for each index `j` and a tuple of radii `radius x ∈ Γ^T` for each point
`x`. -/
@[ext]
structure CharacterFrame (X J T Γ : Type*) where
  /-- The integer characters of the indices. -/
  deg : J → T → ℤ
  /-- The radii at each point. -/
  radius : X → T → Γ

namespace CharacterFrame

variable {X J T T' T'' Γ : Type*}

section Char

/-- The character of an extended index in `J ⊕ T`: `deg j` for `j ∈ J`, and the unit vector
`e_t` for an axis `t ∈ T`. -/
def char [DecidableEq T] (F : CharacterFrame X J T Γ) : J ⊕ T → T → ℤ
  | .inl j => F.deg j
  | .inr t => Pi.single t 1

@[simp]
lemma char_inl [DecidableEq T] (F : CharacterFrame X J T Γ) (j : J) :
    F.char (.inl j) = F.deg j := (rfl)

@[simp]
lemma char_inr [DecidableEq T] (F : CharacterFrame X J T Γ) (t : T) :
    F.char (.inr t) = Pi.single t 1 := (rfl)

end Char

section Basic

variable [Fintype T] [AddCommGroup Γ] (F : CharacterFrame X J T Γ) (v : X → J → Γ)

/-- The weight `w(x, j) = ⟨deg j, ρ(x)⟩` of an index `j` at a point `x`. -/
def weight (x : X) (j : J) : Γ :=
  ∑ t, F.deg j t • F.radius x t

lemma weight_def (x : X) (j : J) :
    F.weight x j = ∑ t, F.deg j t • F.radius x t := (rfl)

/-- The weight of a linear combination of characters is the corresponding combination of
weights. -/
lemma sum_zsmul_weight {ι : Type*} (s : Finset ι) (d : ι → ℤ) (j : ι → J) (x : X) :
    ∑ i ∈ s, d i • F.weight x (j i) = ∑ t, (∑ i ∈ s, d i * F.deg (j i) t) • F.radius x t := by
  simp_rw [weight_def, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- The pairing of an extended index's character with the radii equals the weight on `J` and the
radius on `T`. -/
lemma sum_char_zsmul_radius [DecidableEq T] (x : X) (i : J ⊕ T) :
    ∑ t, F.char i t • F.radius x t =
      match i with | .inl j => F.weight x j | .inr t => F.radius x t := by
  cases i with
  | inl j => rfl
  | inr t => simp [Pi.single_apply]

/-- An extended index `i ∈ J ⊕ T` is *active* at `x` when its value equals its weight; an axis
`t` has value `0` and weight `ρ(x)_t`. -/
def IsActive (x : X) : J ⊕ T → Prop
  | .inl j => v x j = F.weight x j
  | .inr t => F.radius x t = 0

@[simp]
lemma isActive_inl (x : X) (j : J) : F.IsActive v x (.inl j) ↔ v x j = F.weight x j :=
  Iff.rfl

@[simp]
lemma isActive_inr (x : X) (t : T) : F.IsActive v x (.inr t) ↔ F.radius x t = 0 :=
  Iff.rfl

/-- A frame *has bounds* for `v` when all radii are nonnegative and every value is at most its
weight. -/
def HasBounds [LE Γ] : Prop :=
  (∀ x t, 0 ≤ F.radius x t) ∧ ∀ x j, v x j ≤ F.weight x j

lemma hasBounds_iff [LE Γ] :
    F.HasBounds v ↔ (∀ x t, 0 ≤ F.radius x t) ∧ ∀ x j, v x j ≤ F.weight x j :=
  Iff.rfl

lemma HasBounds.radius_nonneg [LE Γ] {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hb : F.HasBounds v) (x : X) (t : T) : 0 ≤ F.radius x t :=
  hb.1 x t

lemma HasBounds.val_le_weight [LE Γ] {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hb : F.HasBounds v) (x : X) (j : J) : v x j ≤ F.weight x j :=
  hb.2 x j

/-- Under bounds, an index `j ∈ J` is active at `x` iff its value is not strictly below its
weight. -/
lemma HasBounds.isActive_inl_iff_not_lt [LinearOrder Γ] {F : CharacterFrame X J T Γ}
    {v : X → J → Γ} (hb : F.HasBounds v) (x : X) (j : J) :
    F.IsActive v x (.inl j) ↔ ¬ v x j < F.weight x j := by
  rw [isActive_inl, not_lt]
  exact ⟨ge_of_eq, fun h ↦ le_antisymm (hb.val_le_weight x j) h⟩

/-- A frame is *anchored* for `v` when some positive integer `m` gives, for every point `x` and
axis `t`, an active index `j ∈ J` with character `-m • e_t`. -/
def IsAnchored [DecidableEq T] : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ x t, ∃ j, F.IsActive v x (.inl j) ∧ F.deg j = -((m : ℤ) • Pi.single t 1)

lemma isAnchored_iff [DecidableEq T] :
    F.IsAnchored v ↔
      ∃ m : ℕ, 0 < m ∧ ∀ x t, ∃ j, F.IsActive v x (.inl j) ∧ F.deg j = -((m : ℤ) • Pi.single t 1) :=
  Iff.rfl

end Basic

section Refinement

variable [Fintype T] [Fintype T'] [Fintype T''] [AddCommGroup Γ]

/-- `F'` *refines* `F` when weights of `J` do not grow, zero radii stay zero, and equal, zero,
and nonpositive characters remain so. -/
def Refines [LE Γ] (F' : CharacterFrame X J T' Γ) (F : CharacterFrame X J T Γ) : Prop :=
  (∀ x j, F'.weight x j ≤ F.weight x j) ∧ (∀ x, F.radius x = 0 → F'.radius x = 0) ∧
    (∀ i j, F.deg i = F.deg j → F'.deg i = F'.deg j) ∧ (∀ j, F.deg j = 0 → F'.deg j = 0) ∧
    ∀ j, F.deg j ≤ 0 → F'.deg j ≤ 0

lemma refines_iff [LE Γ] (F' : CharacterFrame X J T' Γ) (F : CharacterFrame X J T Γ) :
    F'.Refines F ↔
      (∀ x j, F'.weight x j ≤ F.weight x j) ∧ (∀ x, F.radius x = 0 → F'.radius x = 0) ∧
        (∀ i j, F.deg i = F.deg j → F'.deg i = F'.deg j) ∧ (∀ j, F.deg j = 0 → F'.deg j = 0) ∧
        ∀ j, F.deg j ≤ 0 → F'.deg j ≤ 0 :=
  Iff.rfl

@[refl]
lemma Refines.refl [Preorder Γ] (F : CharacterFrame X J T Γ) : F.Refines F :=
  ⟨fun _ _ ↦ le_rfl, fun _ h ↦ h, fun _ _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩

lemma Refines.trans [Preorder Γ] {F'' : CharacterFrame X J T'' Γ} {F' : CharacterFrame X J T' Γ}
    {F : CharacterFrame X J T Γ} (h₁ : F''.Refines F') (h₂ : F'.Refines F) :
    F''.Refines F :=
  ⟨fun x j ↦ (h₁.1 x j).trans (h₂.1 x j), fun x h ↦ h₁.2.1 x (h₂.2.1 x h),
    fun i j h ↦ h₁.2.2.1 i j (h₂.2.2.1 i j h), fun j h ↦ h₁.2.2.2.1 j (h₂.2.2.2.1 j h),
    fun j h ↦ h₁.2.2.2.2 j (h₂.2.2.2.2 j h)⟩

/-- If `F'` has bounds and refines `F`, every index `j ∈ J` active for `F` at `x` remains active
for `F'` at `x`. -/
lemma Refines.isActive_inl_of_isActive [PartialOrder Γ] {F' : CharacterFrame X J T' Γ}
    {F : CharacterFrame X J T Γ} {v : X → J → Γ} (hr : F'.Refines F) (hb : F'.HasBounds v)
    {x : X} {j : J} (hj : F.IsActive v x (.inl j)) : F'.IsActive v x (.inl j) := by
  rw [isActive_inl] at hj ⊢
  exact le_antisymm (hb.val_le_weight x j) ((hr.1 x j).trans hj.symm.le)

/-- Contrapositive of `Refines.isActive_inl_of_isActive`: an index `j ∈ J` inactive for `F'` is
inactive for `F`. -/
lemma Refines.not_isActive_inl_of_not_isActive [PartialOrder Γ] {F' : CharacterFrame X J T' Γ}
    {F : CharacterFrame X J T Γ} {v : X → J → Γ} (hr : F'.Refines F) (hb : F'.HasBounds v)
    {x : X} {j : J} (hj : ¬ F'.IsActive v x (.inl j)) : ¬ F.IsActive v x (.inl j) :=
  fun h ↦ hj (hr.isActive_inl_of_isActive hb h)

/-- A comparison `d ∈ ℤ^J` is *admissible* at `x` for `F` when some `j ∈ J` satisfies
`d i ≤ (e_j) i` at every index `i ∈ J` inactive at `x`. -/
def IsAdmissible [DecidableEq J] (F : CharacterFrame X J T Γ) (v : X → J → Γ) (x : X)
    (d : J → ℤ) : Prop :=
  ∃ j : J, ∀ i, ¬ F.IsActive v x (.inl i) → d i ≤ (Pi.single j 1 : J → ℤ) i

lemma isAdmissible_iff [DecidableEq J] (F : CharacterFrame X J T Γ) (v : X → J → Γ) (x : X)
    (d : J → ℤ) :
    F.IsAdmissible v x d ↔
      ∃ j : J, ∀ i, ¬ F.IsActive v x (.inl i) → d i ≤ (Pi.single j 1 : J → ℤ) i :=
  Iff.rfl

/-- `F'` *refines the comparisons* of `D` over `F` when for every `x` and every `d ∈ D`
admissible at `x` for `F` with `⟨d, w(x)⟩ ≥ 0`, every axis `t` of `F'` with nonzero radius has
`(∑ j, d j • deg' j) t ≥ 0`. -/
def RefinesComparisons [Fintype J] [DecidableEq J] [LE Γ]
    (F' : CharacterFrame X J T' Γ) (F : CharacterFrame X J T Γ) (v : X → J → Γ)
    (D : Set (J → ℤ)) : Prop :=
  ∀ x, ∀ d ∈ D, F.IsAdmissible v x d → 0 ≤ ∑ j, d j • F.weight x j →
    ∀ t, F'.radius x t ≠ 0 → 0 ≤ ∑ j, d j * F'.deg j t

omit [Fintype T'] in
lemma refinesComparisons_iff [Fintype J] [DecidableEq J] [LE Γ]
    (F' : CharacterFrame X J T' Γ) (F : CharacterFrame X J T Γ) (v : X → J → Γ)
    (D : Set (J → ℤ)) :
    F'.RefinesComparisons F v D ↔
      ∀ x, ∀ d ∈ D, F.IsAdmissible v x d → 0 ≤ ∑ j, d j • F.weight x j →
        ∀ t, F'.radius x t ≠ 0 → 0 ≤ ∑ j, d j * F'.deg j t :=
  Iff.rfl

omit [Fintype T'] in
lemma RefinesComparisons.mono [Fintype J] [DecidableEq J] [LE Γ]
    {F' : CharacterFrame X J T' Γ} {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    {D₁ D₂ : Set (J → ℤ)} (h : F'.RefinesComparisons F v D₂) (hsub : D₁ ⊆ D₂) :
    F'.RefinesComparisons F v D₁ :=
  fun x d hd ↦ h x d (hsub hd)

omit [Fintype T'] in
@[simp]
lemma refinesComparisons_empty [Fintype J] [DecidableEq J] [LE Γ]
    (F' : CharacterFrame X J T' Γ) (F : CharacterFrame X J T Γ) (v : X → J → Γ) :
    F'.RefinesComparisons F v ∅ := by
  intro _ _ hd; exact hd.elim

omit [Fintype T'] in
lemma RefinesComparisons.insert [Fintype J] [DecidableEq J] [LE Γ]
    {F' : CharacterFrame X J T' Γ} {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    {d : J → ℤ} {D : Set (J → ℤ)} (hd : F'.RefinesComparisons F v {d})
    (hD : F'.RefinesComparisons F v D) : F'.RefinesComparisons F v (Set.insert d D) := by
  rintro x c (rfl | hc)
  · exact hd x c (Set.mem_singleton c)
  · exact hD x c hc

end Refinement

end CharacterFrame

end TauCeti
