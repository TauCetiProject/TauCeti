/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Norm homomorphisms on semidirect products

Let a finite group `Q` act on a group `N` via `φ : Q →* MulAut N`, and let `ν : N →* A` be a monoid
homomorphism into a commutative monoid `A`. The **norm homomorphism**
`MonoidHom.normHom φ ν : N ⋊[φ] Q →* A` sends `s` to `∏ τ : Q, ν (φ τ s.left)`.

Because the twist by `a.right` in `(a * b).left = a.left * φ a.right b.left` permutes `Q`,
`normHom φ ν` is a monoid homomorphism. When `σ : Q` generates `Q` (`Subgroup.zpowers σ = ⊤`), the
orbit product coincides with the product over `0 ≤ i < orderOf σ`, so
`normHom φ ν s = ν (s ^ orderOf σ).left` on the coset `s.right = σ`. In particular, `normHom φ ν`
descends on the coset of `σ` (`MonoidHom.DescendsOnCoset`) to `ν` restricted to `N^σ`.

## Main results

* `MonoidHom.normHom`: the norm homomorphism `s ↦ ∏ τ : Q, ν (φ τ s.left)`.
* `MonoidHom.normHom_apply`, `MonoidHom.normHom_inl`, `MonoidHom.normHom_inr`,
  `MonoidHom.normHom_eq_pow_card`: evaluation formulas.
* `MonoidHom.comp_normHom`, `MonoidHom.normHom_one`, `MonoidHom.normHom_mul`: functoriality and
  pointwise multiplicativity in `ν`.
* `MonoidHom.normHom_eq_map_left_pow_orderOf`: when `Subgroup.zpowers σ = ⊤` and `s.right = σ`,
  `normHom φ ν s = ν (s ^ orderOf σ).left`.
* `MonoidHom.descendsOnCoset_normHom` and `MonoidHom.normHom_inl_mul_inr_of_isTwistedRoot`:
  coset descent to `N^σ` and evaluation on twisted roots `inl (ρ γ) * inr σ`.

## References

* Adapted from `New.exists_norm_char_semidirect` in `src/Lib/LocalGL/Shintani/CosetDescent.lean` of
  `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized from Galois actions on unit groups `Sˣ ⋊ Gal(k'/k)` with complex characters to
  arbitrary finite-group actions `φ : Q →* MulAut N` and monoid homomorphisms into any commutative
  monoid `A`.
-/

public section

namespace MonoidHom

open SemidirectProduct

variable {N Q A : Type*} [Group N] [Group Q] [Fintype Q] [CommMonoid A]

/-- Given a finite group `Q` acting on a group `N` via `φ : Q →* MulAut N` and a monoid
homomorphism `ν : N →* A` into a commutative monoid `A`, the **norm homomorphism**
`N ⋊[φ] Q →* A` sends `s` to `∏ τ : Q, ν (φ τ s.left)`. -/
def normHom (φ : Q →* MulAut N) (ν : N →* A) : N ⋊[φ] Q →* A where
  toFun s := ∏ τ : Q, ν (φ τ s.left)
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_left, map_mul, Finset.prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp (Equiv.mulRight a.right) fun τ : Q ↦ ν (φ τ b.left)]
    simp [map_mul]

/-- Evaluation of `MonoidHom.normHom` at `s : N ⋊[φ] Q`. -/
@[simp]
theorem normHom_apply (φ : Q →* MulAut N) (ν : N →* A) (s : N ⋊[φ] Q) :
    normHom φ ν s = ∏ τ : Q, ν (φ τ s.left) := by rfl

/-- On `inl x`, `MonoidHom.normHom` is the product of `ν` over the `Q`-orbit of `x`. -/
@[simp]
theorem normHom_inl (φ : Q →* MulAut N) (ν : N →* A) (x : N) :
    normHom φ ν (SemidirectProduct.inl x) = ∏ τ : Q, ν (φ τ x) := by rfl

/-- `MonoidHom.normHom` is trivial on the acting group `Q`. -/
@[simp]
theorem normHom_inr (φ : Q →* MulAut N) (ν : N →* A) (q : Q) :
    normHom φ ν (SemidirectProduct.inr q) = 1 := by simp [normHom_apply]

/-- Post-composition with a monoid homomorphism `f : A →* B` commutes with `MonoidHom.normHom`. -/
theorem comp_normHom {B : Type*} [CommMonoid B] (φ : Q →* MulAut N) (ν : N →* A) (f : A →* B) :
    f.comp (normHom φ ν) = normHom φ (f.comp ν) := by ext s; simp [map_prod]

/-- The norm homomorphism of the trivial homomorphism is trivial. -/
@[simp]
theorem normHom_one (φ : Q →* MulAut N) : normHom φ (1 : N →* A) = 1 := by ext s; simp

/-- `MonoidHom.normHom` is multiplicative in `ν`. -/
@[simp]
theorem normHom_mul (φ : Q →* MulAut N) (ν₁ ν₂ : N →* A) :
    normHom φ (ν₁ * ν₂) = normHom φ ν₁ * normHom φ ν₂ := by ext s; simp [Finset.prod_mul_distrib]

/-- If `ν` is constant on the `Q`-orbit of `s.left`, then `normHom φ ν s = ν s.left ^ |Q|`. -/
theorem normHom_eq_pow_card (φ : Q →* MulAut N) (ν : N →* A) (s : N ⋊[φ] Q)
    (hν : ∀ τ : Q, ν (φ τ s.left) = ν s.left) :
    normHom φ ν s = ν s.left ^ Fintype.card Q := by simp [hν]

/-- If `σ : Q` generates the finite group `Q` and `s` lies over `σ`, then `normHom φ ν s` equals
`ν (s ^ orderOf σ).left`. -/
theorem normHom_eq_map_left_pow_orderOf {φ : Q →* MulAut N} (ν : N →* A) {σ : Q}
    (hσ : Subgroup.zpowers σ = ⊤) {s : N ⋊[φ] Q} (hs : s.right = σ) :
    normHom φ ν s = ν (s ^ orderOf σ).left := by
  have hgen : ∀ τ : Q, τ ∈ Subgroup.zpowers σ := fun τ ↦ hσ.symm ▸ Subgroup.mem_top τ
  rw [normHom_apply, map_left_pow ν, hs]
  simpa only [map_pow] using
    (TauCeti.prod_range_orderOf_eq_prod σ hgen (fun τ ↦ ν (φ τ s.left))).symm

/-- If `σ : Q` generates the finite group `Q`, then `normHom φ ν` descends on the coset of `σ` to
the restriction of `ν` to the fixed subgroup `N^σ`. -/
theorem descendsOnCoset_normHom {φ : Q →* MulAut N} (ν : N →* A) {σ : Q}
    (hσ : Subgroup.zpowers σ = ⊤) :
    φ.DescendsOnCoset σ (normHom φ ν) (fun γ ↦ ν γ.val) := by
  rw [descendsOnCoset_iff_forall]
  intro s γ hs hγ
  rw [normHom_eq_map_left_pow_orderOf ν hσ hs, hγ, left_inl]

/-- If `σ : Q` generates the finite group `Q` and `ρ` is a twisted root function for `σ`, then
`normHom φ ν` evaluates at the root `inl (ρ γ) * inr σ` to `ν γ`. -/
theorem normHom_inl_mul_inr_of_isTwistedRoot {φ : Q →* MulAut N} (ν : N →* A) {σ : Q}
    (hσ : Subgroup.zpowers σ = ⊤) {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N}
    (hρ : φ.IsTwistedRoot σ ρ) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
    normHom φ ν (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) = ν γ :=
  descendsOnCoset_iff_forall.mp (descendsOnCoset_normHom ν hσ) _ γ (by simp)
    (hρ.inl_mul_inr_pow_orderOf γ)

end MonoidHom
