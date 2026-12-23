/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Orders along an exact sequence of groups

The order-index formula `Nat.card f.ker * Nat.card f.range = Nat.card G` for a group homomorphism
`f` (`Subgroup.card_ker_mul_card_range`) turns exactness of a sequence of homomorphisms into
identities between the orders of its terms. Along a six-term exact sequence
`1 → A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → 1` the alternating product of the orders is `1`, written
without division as `|A₀| * |A₂| * |A₄| = |A₁| * |A₃| * |A₅|`: at each inner node the order of
the term is the product of the orders of the incoming and outgoing ranges.

The identity holds for `Nat.card` with no finiteness hypothesis, an infinite term contributing
the factor `0` to both sides; for finite groups it is the usual statement. It is the shape a long
exact cohomology sequence takes once one of its terms vanishes, and it is what turns the
additivity of an Euler characteristic along a short exact sequence of coefficients into a
statement about orders.

At a single node `A₀ → A₁ → A₂` the same count gives a divisibility `|A₁| ∣ |A₀| * |A₂|` as soon
as the kernel of the outgoing map lies in the range of the incoming one (in particular at a node of
an exact sequence), with no injectivity or surjectivity hypothesis: `|A₁|` is the product of the
orders of the kernel and the range of the outgoing map, which divide `|A₀|` and `|A₂|`. Hence `A₁`
is finite as soon as `A₀` and `A₂` are; this is recorded for exact sequences of bundled
homomorphisms of any type, in the form in which a long exact cohomology sequence delivers it.

## Main results

* `MonoidHom.card_dvd_card_mul_card_of_ker_le_range`: the order of the middle term of a sequence
  `A₀ → A₁ → A₂` whose outgoing kernel lies in the incoming range (for instance an exact one)
  divides the product of the orders of the outer ones.
* `MonoidHom.card_eq_card_mul_card_of_exact`: the order of the middle term of a short exact
  sequence `1 → A₀ → A₁ → A₂ → 1` is the product of the orders of the outer ones.
* `Function.MulExact.finite`, `Function.Exact.finite`: the middle term of an exact sequence of
  groups with finite outer terms is finite.
* `MonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact`: the nine-term alternating
  identity `|A₀| * |A₂| * |A₄| * |A₆| * |A₈| = |A₁| * |A₃| * |A₅| * |A₇|`, the shape of a long exact
  cohomology sequence cut off by a vanishing `H³`.
* `MonoidHom.card_mul_card_mul_card_of_exact`: the six-term alternating identity
  `|A₀| * |A₂| * |A₄| = |A₁| * |A₃| * |A₅|`, the nine-term one padded with trivial groups.
* `MonoidHom.natCard_eq_natCard_ker_mul_natCard_mul_natCard_range`:
  `|T| = |ker p| * |D| * |range r|` for `r : T → J` and a surjection `p : ker r → D`.
* `MonoidHom.natCard_pow_succ_eq_natCard_mul_natCard_range_mul_natCard_ker`:
  `|A| ^ (|ι| + 1) = |H| * |range d| * |ker j|` for `d : A → B` and a surjection
  `j : (ι → A) × ker d → H`.
-/

public section

namespace MonoidHom

variable {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Type*} [Group A₀] [Group A₁] [Group A₂] [Group A₃]
  [Group A₄] [Group A₅] [Group A₆] [Group A₇] [Group A₈]

/-- **The order of the middle term of an exact sequence.** For groups `A₀ → A₁ → A₂` such that the
kernel of `A₁ → A₂` lies in the range of `A₀ → A₁` (in particular for an exact sequence), `|A₁|`
divides `|A₀| * |A₂|`. For an exact sequence with finite outer terms, finiteness of `A₁` is
`Function.MulExact.finite`. -/
@[to_additive card_dvd_card_mul_card_of_ker_le_range /-- **The order of the middle term of an exact
sequence.** For additive groups `A₀ → A₁ → A₂` such that the kernel of `A₁ → A₂` lies in the range
of `A₀ → A₁` (in particular for an exact sequence), `|A₁|` divides `|A₀| * |A₂|`. For an exact
sequence with finite outer terms, finiteness of `A₁` is `Function.Exact.finite`. -/]
theorem card_dvd_card_mul_card_of_ker_le_range (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂)
    (h : f₁.ker ≤ f₀.range) : Nat.card A₁ ∣ Nat.card A₀ * Nat.card A₂ := by
  rw [← Subgroup.card_ker_mul_card_range f₁]
  exact mul_dvd_mul ((Subgroup.card_dvd_of_le h).trans (Subgroup.card_range_dvd f₀))
    (Subgroup.card_subgroup_dvd_card f₁.range)

/-- **The order of the middle term of a short exact sequence.** For a short exact sequence
`1 → A₀ → A₁ → A₂ → 1` of groups, `|A₁| = |A₀| * |A₂|`. -/
@[to_additive card_eq_card_mul_card_of_exact /-- **The order of the middle term of a short exact
sequence.** For a short exact sequence `0 → A₀ → A₁ → A₂ → 0` of additive groups,
`|A₁| = |A₀| * |A₂|`. -/]
theorem card_eq_card_mul_card_of_exact (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂)
    (h₀ : Function.Injective f₀) (h₁ : f₀.range = f₁.ker) (h₂ : Function.Surjective f₁) :
    Nat.card A₁ = Nat.card A₀ * Nat.card A₂ := by
  rw [← Subgroup.card_ker_mul_card_range f₁, ← h₁, range_eq_top.mpr h₂, Subgroup.card_top,
    Nat.card_congr (ofInjective h₀).toEquiv]

/-- **The alternating product of orders along a nine-term exact sequence.** For an exact sequence
`1 → A₀ → A₁ → ⋯ → A₇ → A₈ → 1` of groups,
`|A₀| * |A₂| * |A₄| * |A₆| * |A₈| = |A₁| * |A₃| * |A₅| * |A₇|`. -/
@[to_additive card_mul_card_mul_card_mul_card_mul_card_of_exact /-- **The alternating product of
orders along a nine-term exact sequence.** For an exact sequence `0 → A₀ → A₁ → ⋯ → A₇ → A₈ → 0` of
additive groups, `|A₀| * |A₂| * |A₄| * |A₆| * |A₈| = |A₁| * |A₃| * |A₅| * |A₇|`. -/]
theorem card_mul_card_mul_card_mul_card_mul_card_of_exact (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂)
    (f₂ : A₂ →* A₃) (f₃ : A₃ →* A₄) (f₄ : A₄ →* A₅) (f₅ : A₅ →* A₆) (f₆ : A₆ →* A₇)
    (f₇ : A₇ →* A₈) (h₀ : Function.Injective f₀) (h₁ : f₀.range = f₁.ker)
    (h₂ : f₁.range = f₂.ker) (h₃ : f₂.range = f₃.ker) (h₄ : f₃.range = f₄.ker)
    (h₅ : f₄.range = f₅.ker) (h₆ : f₅.range = f₆.ker) (h₇ : f₆.range = f₇.ker)
    (h₈ : Function.Surjective f₇) :
    Nat.card A₀ * Nat.card A₂ * Nat.card A₄ * Nat.card A₆ * Nat.card A₈ =
      Nat.card A₁ * Nat.card A₃ * Nat.card A₅ * Nat.card A₇ := by
  have e₀ : Nat.card A₀ = Nat.card f₀.range := Nat.card_congr (ofInjective h₀).toEquiv
  have e₈ : Nat.card A₈ = Nat.card f₇.range := by
    rw [range_eq_top.2 h₈, Subgroup.card_top]
  -- at each inner node, `|Aᵢ| = |ker fᵢ| * |range fᵢ| = |range fᵢ₋₁| * |range fᵢ|`
  rw [e₀, e₈, ← Subgroup.card_ker_mul_card_range f₁, ← h₁, ← Subgroup.card_ker_mul_card_range f₂,
    ← h₂, ← Subgroup.card_ker_mul_card_range f₃, ← h₃, ← Subgroup.card_ker_mul_card_range f₄,
    ← h₄, ← Subgroup.card_ker_mul_card_range f₅, ← h₅, ← Subgroup.card_ker_mul_card_range f₆,
    ← h₆, ← Subgroup.card_ker_mul_card_range f₇, ← h₇]
  ring

/-- **The alternating product of orders along a six-term exact sequence.** For an exact sequence
`1 → A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → 1` of groups, `|A₀| * |A₂| * |A₄| = |A₁| * |A₃| * |A₅|`. -/
@[to_additive card_mul_card_mul_card_of_exact /-- **The alternating product of orders along a
six-term exact sequence.** For an exact sequence `0 → A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → 0` of additive
groups, `|A₀| * |A₂| * |A₄| = |A₁| * |A₃| * |A₅|`. -/]
theorem card_mul_card_mul_card_of_exact (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂) (f₂ : A₂ →* A₃)
    (f₃ : A₃ →* A₄) (f₄ : A₄ →* A₅) (h₀ : Function.Injective f₀) (h₁ : f₀.range = f₁.ker)
    (h₂ : f₁.range = f₂.ker) (h₃ : f₂.range = f₃.ker) (h₄ : f₃.range = f₄.ker)
    (h₅ : Function.Surjective f₄) :
    Nat.card A₀ * Nat.card A₂ * Nat.card A₄ = Nat.card A₁ * Nat.card A₃ * Nat.card A₅ := by
  -- pad the sequence with three copies of the trivial group `⊥ ≤ A₅` and read off the nine-term
  -- identity
  have h := card_mul_card_mul_card_mul_card_mul_card_of_exact f₀ f₁ f₂ f₃ f₄
    (1 : A₅ →* (⊥ : Subgroup A₅)) (1 : (⊥ : Subgroup A₅) →* (⊥ : Subgroup A₅))
    (1 : (⊥ : Subgroup A₅) →* (⊥ : Subgroup A₅)) h₀ h₁ h₂ h₃ h₄
    ((range_eq_top.2 h₅).trans ker_one.symm) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Function.surjective_to_subsingleton _)
  simpa only [Subgroup.card_bot, mul_one] using h

/-- **Orders along a map and a surjection from its kernel**: for `r : T →* J` and a surjection
`p : ker r →* D`, `|T| = |ker p| * |D| * |range r|`. -/
@[to_additive natCard_eq_natCard_ker_mul_natCard_mul_natCard_range
/-- **Orders along a map and a surjection from its kernel**: for `r : T →+ J` and a surjection
`p : ker r →+ D`, `|T| = |ker p| * |D| * |range r|`. -/]
theorem natCard_eq_natCard_ker_mul_natCard_mul_natCard_range {T J D : Type*} [Group T] [Group J]
    [Group D] (r : T →* J) (p : r.ker →* D) (hp : Function.Surjective p) :
    Nat.card T = Nat.card p.ker * Nat.card D * Nat.card r.range := by
  rw [← Subgroup.card_ker_mul_card_range r, ← Subgroup.card_ker_mul_card_of_surjective hp]

/-- **Orders along a surjection from `(ι → A) × ker d`**: for `d : A →* B` and a surjection
`j : (ι → A) × ker d →* H`, `|A| ^ (|ι| + 1) = |H| * |range d| * |ker j|`. -/
@[to_additive natCard_pow_succ_eq_natCard_mul_natCard_range_mul_natCard_ker
/-- **Orders along a surjection from `(ι → A) × ker d`**: for `d : A →+ B` and a surjection
`j : (ι → A) × ker d →+ H`, `|A| ^ (|ι| + 1) = |H| * |range d| * |ker j|`. -/]
theorem natCard_pow_succ_eq_natCard_mul_natCard_range_mul_natCard_ker {ι A B H : Type*}
    [Fintype ι] [Group A] [Group B] [Group H] (d : A →* B) (j : (ι → A) × d.ker →* H)
    (hj : Function.Surjective j) :
    Nat.card A ^ (Fintype.card ι + 1) = Nat.card H * Nat.card d.range * Nat.card j.ker := by
  rw [pow_succ, ← Nat.card_eq_fintype_card, ← Nat.card_fun,
    ← Subgroup.card_ker_mul_card_range d, ← mul_assoc, ← Nat.card_prod,
    ← Subgroup.card_ker_mul_card_of_surjective hj, mul_rotate]

end MonoidHom

namespace Function.MulExact

variable {A₀ A₁ A₂ : Type*} [Group A₀] [Group A₁] [Group A₂] {F₀ F₁ : Type*} [FunLike F₀ A₀ A₁]
  [MonoidHomClass F₀ A₀ A₁] [FunLike F₁ A₁ A₂] [MonoidHomClass F₁ A₁ A₂] {f₀ : F₀} {f₁ : F₁}

/-- **The middle term of an exact sequence of groups with finite outer terms is finite.** If
`A₀ → A₁ → A₂` is an exact sequence of groups and `A₀`, `A₂` are finite, then `A₁` is finite. Its
order divides `|A₀| * |A₂|` by `MonoidHom.card_dvd_card_mul_card_of_ker_le_range`. -/
@[to_additive /-- **The middle term of an exact sequence of additive groups with finite outer terms
is finite.** If `A₀ → A₁ → A₂` is an exact sequence of additive groups and `A₀`, `A₂` are finite,
then `A₁` is finite. Its order divides `|A₀| * |A₂|` by
`AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range`. -/]
theorem finite (h : Function.MulExact f₀ f₁) [Finite A₀] [Finite A₂] : Finite A₁ :=
  Nat.finite_of_card_ne_zero <|
    ne_zero_of_dvd_ne_zero (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') <|
      MonoidHom.card_dvd_card_mul_card_of_ker_le_range (MonoidHom.ofClass f₀)
        (MonoidHom.ofClass f₁) fun x hx ↦ by simpa using (h x).1 (by simpa using hx)

end Function.MulExact
