/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Dynamics.PeriodicPts.Basic

/-!
# Permutations of a product acting on one factor, and the coordinate exchange

`Equiv.prodCongrLeft σ` permutes `α × β` by `σ b` on the first factor over each point `b` of the
second factor and fixes the second factor; `Equiv.prodCongrRight τ` permutes the second factor by
`τ a` over each point `a` of the first factor and fixes the first. Their powers act by the powers
of the `σ b` and `τ a`, so their cycles are the cycles of the `σ b` and `τ a` paired with single
points of the fixed factor. This is how the cyclic order of the intersection
points along each circle of a family of parallel circles, such as the horizontal or vertical
circles of a toroidal grid, is read off a single permutation.

The file also computes the sign of the coordinate exchange `Equiv.prodComm α α` of `α × α`, which
is the determinant of the transposition of square matrices indexed by `α`; the regular
discriminant of a matrix algebra uses it.

## Main definitions

* `Equiv.Perm.prodCongrLeftHom`, `Equiv.Perm.prodCongrRightHom`: `Equiv.prodCongrLeft` and
  `Equiv.prodCongrRight` as monoid homomorphisms.
* `Equiv.Perm.prodCongrReflHom`: `σ ↦ σ × id` as a monoid homomorphism.

## Main results

* `Equiv.Perm.prodCongrLeft_zpow`, `Equiv.Perm.prodCongrRight_zpow`: powers are taken on the
  permuted factor.
* `Equiv.Perm.sameCycle_prodCongrLeft_iff`, `Equiv.Perm.sameCycle_prodCongrRight_iff`: two points
  share a cycle exactly when they agree on the fixed factor and their other coordinates share a
  cycle of the permutation over that point.
* `Equiv.Perm.minimalPeriod_prodCongrLeft`, `Equiv.Perm.minimalPeriod_prodCongrRight`: the length of
  a cycle is that of the cycle in the permuted factor.
* `Equiv.Perm.IsCycleOn.prodCongrLeft`, `Equiv.Perm.IsCycleOn.prodCongrRight`: if the permutation
  over `b` is one cycle on `s`, then the product permutation is one cycle on the slice
  `s ×ˢ {b}`, respectively `{a} ×ˢ t`.
* `Equiv.Perm.permSnd`: permuting only the second coordinates of a family of pairs
  `z : ι → X × Y`, with its coordinate formula (`Equiv.Perm.permSnd_def`), identity,
  composition, and inverse-cancellation laws.
* `Equiv.Perm.sign_prodComm`: exchanging the two coordinates of `α × α` has sign
  `(-1) ^ (card α).choose 2`, one transposition for each pair of distinct points of `α`.
-/

open Function

public section

namespace Equiv.Perm

variable {α β : Type*}

/-- `Equiv.prodCongrLeft` as a monoid homomorphism: a family of permutations of the first factor of
a product, indexed by the second factor, acts on that factor. -/
def prodCongrLeftHom (α β : Type*) : (β → Perm α) →* Perm (α × β) where
  toFun := Equiv.prodCongrLeft
  map_one' := Equiv.ext fun ⟨_, _⟩ => by simp [Equiv.prodCongrLeft_apply]
  map_mul' _ _ := Equiv.ext fun ⟨_, _⟩ => by simp [Equiv.prodCongrLeft_apply]

@[simp]
theorem prodCongrLeftHom_apply (σ : β → Perm α) :
    prodCongrLeftHom α β σ = Equiv.prodCongrLeft σ := (rfl)

/-- `Equiv.prodCongrRight` as a monoid homomorphism: a family of permutations of the second factor
of a product, indexed by the first factor, acts on that factor. -/
def prodCongrRightHom (α β : Type*) : (α → Perm β) →* Perm (α × β) where
  toFun := Equiv.prodCongrRight
  map_one' := Equiv.ext fun ⟨_, _⟩ => by simp [Equiv.prodCongrRight_apply]
  map_mul' _ _ := Equiv.ext fun ⟨_, _⟩ => by simp [Equiv.prodCongrRight_apply]

@[simp]
theorem prodCongrRightHom_apply (τ : α → Perm β) :
    prodCongrRightHom α β τ = Equiv.prodCongrRight τ := (rfl)

/-- The permutations of the first factor of a product, acting on the product with the second factor
fixed, as a monoid homomorphism `σ ↦ σ × id`. -/
def prodCongrReflHom (α β : Type*) : Perm α →* Perm (α × β) :=
  (prodCongrLeftHom α β).comp (Pi.constMonoidHom β (Perm α))

@[simp]
theorem prodCongrReflHom_apply (σ : Perm α) :
    prodCongrReflHom α β σ = σ.prodCongr (Equiv.refl β) := (rfl)

/-- The powers of a family of permutations of the first factor of a product act on that factor. -/
theorem prodCongrLeft_zpow (σ : β → Perm α) (k : ℤ) :
    Equiv.prodCongrLeft σ ^ k = Equiv.prodCongrLeft fun b => σ b ^ k :=
  (map_zpow (prodCongrLeftHom α β) σ k).symm

/-- The powers of a family of permutations of the second factor of a product act on that
factor. -/
theorem prodCongrRight_zpow (τ : α → Perm β) (k : ℤ) :
    Equiv.prodCongrRight τ ^ k = Equiv.prodCongrRight fun a => τ a ^ k :=
  (map_zpow (prodCongrRightHom α β) τ k).symm

/-- Two points share a cycle of a family of permutations of the first factor exactly when their
first coordinates share a cycle of the permutation over their second coordinate and their second
coordinates agree. -/
theorem sameCycle_prodCongrLeft_iff (σ : β → Perm α) {x y : α × β} :
    SameCycle (Equiv.prodCongrLeft σ) x y ↔ (σ x.2).SameCycle x.1 y.1 ∧ x.2 = y.2 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp only [SameCycle, prodCongrLeft_zpow, Equiv.prodCongrLeft_apply, Prod.mk.injEq]
  exact ⟨fun ⟨k, ha, hb⟩ => ⟨⟨k, ha⟩, hb⟩, fun ⟨⟨k, ha⟩, hb⟩ => ⟨k, ha, hb⟩⟩

/-- Two points share a cycle of a family of permutations of the second factor exactly when their
first coordinates agree and their second coordinates share a cycle of the permutation over their
first coordinate. -/
theorem sameCycle_prodCongrRight_iff (τ : α → Perm β) {x y : α × β} :
    SameCycle (Equiv.prodCongrRight τ) x y ↔ x.1 = y.1 ∧ (τ x.1).SameCycle x.2 y.2 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp only [SameCycle, prodCongrRight_zpow, Equiv.prodCongrRight_apply, Prod.mk.injEq]
  exact ⟨fun ⟨k, ha, hb⟩ => ⟨ha, k, hb⟩, fun ⟨ha, k, hb⟩ => ⟨k, ha, hb⟩⟩

/-- Under a family of permutations of the first factor, a point returns to itself after as many
steps as its first coordinate does under the permutation over its second coordinate. -/
@[simp]
theorem minimalPeriod_prodCongrLeft (σ : β → Perm α) (x : α × β) :
    minimalPeriod (Equiv.prodCongrLeft σ) x = minimalPeriod (σ x.2) x.1 :=
  Semiconj.minimalPeriod_eq_of_injective (f := (·, x.2))
    (fun a ↦ (Equiv.prodCongrLeft_apply σ a x.2).symm) (Prod.mk_left_injective x.2) x.1

/-- Under a family of permutations of the second factor, a point returns to itself after as many
steps as its second coordinate does under the permutation over its first coordinate. -/
@[simp]
theorem minimalPeriod_prodCongrRight (τ : α → Perm β) (x : α × β) :
    minimalPeriod (Equiv.prodCongrRight τ) x = minimalPeriod (τ x.1) x.2 :=
  Semiconj.minimalPeriod_eq_of_injective (f := (x.1, ·))
    (fun b ↦ (Equiv.prodCongrRight_apply τ x.1 b).symm) (Prod.mk_right_injective x.1) x.2

/-- If the permutation of the first factor over `b` is one cycle on `s`, then the family acts on
the product as one cycle on the slice `s ×ˢ {b}`. -/
theorem IsCycleOn.prodCongrLeft {σ : β → Perm α} {s : Set α} {b : β} (h : (σ b).IsCycleOn s) :
    IsCycleOn (Equiv.prodCongrLeft σ) (s ×ˢ {b}) := by
  refine ⟨Equiv.bijOn _ fun p => ?_, fun p hp q hq => ?_⟩
  · obtain ⟨a, b'⟩ := p
    simp only [Equiv.prodCongrLeft_apply, Set.mem_prod, Set.mem_singleton_iff]
    exact and_congr_left fun hb => hb ▸ h.apply_mem_iff
  · refine (sameCycle_prodCongrLeft_iff σ).2 ⟨?_, hp.2.trans hq.2.symm⟩
    rw [Set.mem_singleton_iff.1 hp.2]
    exact h.2 hp.1 hq.1

/-- If the permutation of the second factor over `a` is one cycle on `t`, then the family acts on
the product as one cycle on the slice `{a} ×ˢ t`. -/
theorem IsCycleOn.prodCongrRight {τ : α → Perm β} {t : Set β} {a : α} (h : (τ a).IsCycleOn t) :
    IsCycleOn (Equiv.prodCongrRight τ) ({a} ×ˢ t) := by
  refine ⟨Equiv.bijOn _ fun p => ?_, fun p hp q hq => ?_⟩
  · obtain ⟨a', b⟩ := p
    simp only [Equiv.prodCongrRight_apply, Set.mem_prod, Set.mem_singleton_iff]
    exact and_congr_right fun ha => ha ▸ h.apply_mem_iff
  · refine (sameCycle_prodCongrRight_iff τ).2 ⟨hp.1.trans hq.1.symm, ?_⟩
    rw [Set.mem_singleton_iff.1 hp.1]
    exact h.2 hp.2 hq.2

/-- **The sign of the coordinate exchange.** The permutation `(a, b) ↦ (b, a)` of `α × α` has sign
`(-1) ^ (card α).choose 2`: it fixes the diagonal and exchanges `(a, b)` with `(b, a)` for each of
the `(card α).choose 2` pairs of distinct points. This is the determinant of the transposition of
square matrices indexed by `α`. -/
@[simp]
theorem sign_prodComm (α : Type*) [Fintype α] [DecidableEq α] :
    sign (Equiv.prodComm α α) = (-1 : ℤˣ) ^ (Fintype.card α).choose 2 := by
  have hsq : (Equiv.prodComm α α : Perm (α × α)) ^ 2 = 1 := by
    ext ⟨a, b⟩ <;> simp [sq]
  -- The fixed points are the diagonal pairs `(a, a)`.
  have hfix : Fintype.card (Function.fixedPoints (Equiv.prodComm α α : Perm (α × α))) =
      Fintype.card α := by
    refine Fintype.card_congr (Equiv.symm
      { toFun := fun a ↦ ⟨(a, a), by simp [Function.IsFixedPt]⟩
        invFun := fun p ↦ p.val.1
        left_inv := fun a ↦ rfl
        right_inv := fun ⟨⟨a, b⟩, h⟩ ↦ ?_ })
    obtain rfl : b = a := by simpa using congrArg Prod.fst h
    rfl
  rw [sign_of_pow_two_eq_one hsq, hfix, Fintype.card_prod, Nat.choose_two_right, ← Nat.mul_sub_one]

end Equiv.Perm

namespace Equiv.Perm

/-- Permuting only the second coordinates of a family of pairs `z : ι → X × Y`. -/
def permSnd {ι X Y : Type*} (σ : Perm ι) (z : ι → X × Y) : ι → X × Y :=
  fun i ↦ ((z i).fst, (z (σ i)).snd)

/-- Coordinate formula of `Equiv.Perm.permSnd`. -/
@[simp]
theorem permSnd_def {ι X Y : Type*} (σ : Perm ι) (z : ι → X × Y) (i : ι) :
    σ.permSnd z i = ((z i).fst, (z (σ i)).snd) := (rfl)

/-- The identity permutation fixes every family of pairs under `Equiv.Perm.permSnd`. -/
@[simp]
theorem permSnd_one {ι X Y : Type*} (z : ι → X × Y) :
    (1 : Perm ι).permSnd z = z := by
  ext i <;> rfl

/-- Composition law for `Equiv.Perm.permSnd`: permuting second coordinates by `σ` and then by `τ`
is permuting by `σ * τ`. -/
theorem permSnd_mul {ι X Y : Type*} (σ τ : Perm ι) (z : ι → X × Y) :
    (σ * τ).permSnd z = τ.permSnd (σ.permSnd z) := by
  ext i <;> rfl

/-- Applying `σ⁻¹` after `σ` via `Equiv.Perm.permSnd` recovers the original family. -/
@[simp]
theorem permSnd_inv_permSnd {ι X Y : Type*} (σ : Perm ι) (z : ι → X × Y) :
    σ⁻¹.permSnd (σ.permSnd z) = z := by
  ext i
  · rfl
  · simp

/-- Applying `σ` after `σ⁻¹` via `Equiv.Perm.permSnd` recovers the original family. -/
@[simp]
theorem permSnd_permSnd_inv {ι X Y : Type*} (σ : Perm ι) (z : ι → X × Y) :
    σ.permSnd (σ⁻¹.permSnd z) = z := by
  ext i
  · rfl
  · simp

end Equiv.Perm
