/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Units.Hom

/-!
# Reversing triangular factorizations of additive one-parameter maps

Let `x, y : Multiplicative A →* G` be additive one-parameter subgroups of a group `G` over a ring
`A`, and let `t : M →* G` be a homomorphism from a group `M`. In opposite-root Gauss
factorizations of Chevalley and reductive groups, one multiplication order expresses a product at
negated parameters `(-r, -s)` in opposite triangular form

```text
x(-r) y(-s) = y(-s v) t(m) x(-r v),
```

for instance with `v = u⁻¹` when `u = 1 + r s` or `u = 1 - r s` is a unit of `A`. Taking group
inverses reverses the three-factor product, negates each additive parameter back to `+`, and
inverts the middle factor `t(m)` to `t(m⁻¹)`, yielding the companion factorization in the opposite
multiplication order:

```text
y(s) x(r) = x(r v) t(m⁻¹) y(s v).
```

Keeping `v : A` and `m : M` arbitrary avoids assuming commutativity of `A` or fixing a sign
convention on `1 ± r s`, and applies uniformly whether `t` is a single coroot cocharacter
`Aˣ →* G` or a full split-torus homomorphism `(κ → Aˣ) →* G`.

## Main results

* `TauCeti.map_ofAdd_mul_map_ofAdd_eq_of_map_ofAdd_neg_mul_map_ofAdd_neg_eq`: group inversion
  turns a triangular factorization of `x(-r) y(-s)` into the opposite-order factorization of
  `y(s) x(r)` with inverted middle factor.
* `TauCeti.apply_eq_one_of_map_ofAdd_mul_map_ofAdd_eq`: suppose that the Gauss relation
  `x(a) y(b) = y(c⁻¹ b) t(c) x(c⁻¹ a)` holds for all `a`, `b` for which `c = 1 + a b` is a unit. If
  `x` is trivial, then so is `t(c)` for every unit `c`.
* `TauCeti.range_le_commutator_of_commutatorElement_eq`: if an element `h` of a subgroup `K`
  containing the values of `x` satisfies `⁅h, x(a)⁆ = x(u a)` for a unit `u`, then `⁅K, K⁆` contains
  the values of `x`. In a Chevalley group `h` is a value of a coroot.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 3, Lemmas 19--20.
* R. W. Carter, *Simple Groups of Lie Type*, §§6.4 and 12.1.
-/

public section

namespace TauCeti

/-- **Reversing a triangular factorization of additive one-parameter homomorphisms.** Given
`x, y : Multiplicative A →* G` and `t : M →* G`, inverting a factorization
`x(-r) y(-s) = y(-s v) t(m) x(-r v)` yields `y(s) x(r) = x(r v) t(m⁻¹) y(s v)`. -/
theorem map_ofAdd_mul_map_ofAdd_eq_of_map_ofAdd_neg_mul_map_ofAdd_neg_eq {A M G : Type*}
    [Ring A] [Group M] [Group G] {x y : Multiplicative A →* G} {t : M →* G} {r s v : A} {m : M}
    (h : x (Multiplicative.ofAdd (-r)) * y (Multiplicative.ofAdd (-s)) =
      y (Multiplicative.ofAdd (-s * v)) * t m * x (Multiplicative.ofAdd (-r * v))) :
    y (Multiplicative.ofAdd s) * x (Multiplicative.ofAdd r) =
      x (Multiplicative.ofAdd (r * v)) * t m⁻¹ * y (Multiplicative.ofAdd (s * v)) := by
  simpa only [mul_inv_rev, ← map_inv, ofAdd_neg, inv_inv, neg_mul, neg_neg, mul_assoc]
    using congrArg Inv.inv h

/-- **If one of two opposite root groups is trivial, then so is the coroot.** Let `x` and `y` be
homomorphisms from the additive group of a ring `A` to a monoid, and let `t c` be elements with
`x(a) y(b) = y(c⁻¹ b) t(c) x(c⁻¹ a)` for all `a`, `b` for which `c = 1 + ab` is a unit. If `x` is
trivial, then all `t c` are trivial. -/
theorem apply_eq_one_of_map_ofAdd_mul_map_ofAdd_eq {A G : Type*} [Ring A] [Monoid G]
    {x y : Multiplicative A →* G} {t : Aˣ → G}
    (h : ∀ (a b : A) (c : Aˣ), (c : A) = 1 + a * b →
      x (Multiplicative.ofAdd a) * y (Multiplicative.ofAdd b) =
        y (Multiplicative.ofAdd (↑c⁻¹ * b)) * t c * x (Multiplicative.ofAdd (↑c⁻¹ * a)))
    (hx : x = 1) (c : Aˣ) : t c = 1 := by
  subst hx
  simp only [one_apply, one_mul, mul_one] at h
  have hy (a : A) : IsUnit (y (Multiplicative.ofAdd a)) := (Group.isUnit _).map y
  -- The relation at `(c - 1, 1)`, `(1, c - 1)` and `((c - 1) c⁻¹, c)`.
  have h₁ := h (c - 1) 1 c (by rw [mul_one, add_sub_cancel])
  have h₂ := h 1 (c - 1) c (by rw [one_mul, add_sub_cancel])
  have h₃ := h ((c - 1) * ↑c⁻¹) c c (by rw [Units.inv_mul_cancel_right, add_sub_cancel])
  -- The third gives `y (c - 1) = t c`, so the second gives `y (1 - c⁻¹) = 1`.
  rw [Units.inv_mul, ← add_sub_cancel (1 : A) c, ofAdd_add, map_mul, (hy 1).mul_right_inj] at h₃
  rw [← h₃, eq_comm, (hy _).mul_eq_right, mul_sub, Units.inv_mul, mul_one] at h₂
  -- Hence `y 1 = y c⁻¹`, and the first gives `t c = 1`.
  rwa [← add_sub_cancel (↑c⁻¹ : A) 1, ofAdd_add, map_mul, h₂, mul_one, add_sub_cancel, mul_one,
    eq_comm, (hy _).mul_eq_left] at h₁

open scoped commutatorElement in
/-- **A one-parameter subgroup in a commutator subgroup.** Let `x` be a homomorphism from the
additive group of a ring `A` to a group. Suppose that a subgroup `K` contains the values of `x` and
an element `h` with `⁅h, x(a)⁆ = x(u a)` for all `a`, where `u` is a unit. Then `⁅K, K⁆` contains
the values of `x`. -/
theorem range_le_commutator_of_commutatorElement_eq {A G : Type*} [Ring A] [Group G]
    {x : Multiplicative A →* G} {K : Subgroup G} (hx : x.range ≤ K) {h : G} (hh : h ∈ K) {u : A}
    (hu : IsUnit u)
    (hcomm : ∀ a, ⁅h, x (Multiplicative.ofAdd a)⁆ = x (Multiplicative.ofAdd (u * a))) :
    x.range ≤ ⁅K, K⁆ := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨u, rfl⟩ := hu
  have ha := hcomm (↑u⁻¹ * a.toAdd)
  rw [Units.mul_inv_cancel_left, ofAdd_toAdd] at ha
  exact ha ▸ Subgroup.commutator_mem_commutator hh (hx ⟨_, rfl⟩)

end TauCeti
