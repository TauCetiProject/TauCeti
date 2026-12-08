/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Periodic

/-!
# Periodicity under integer combinations of two periods, in a product coordinate, under reflection,
of single-index families and of subgroup indicators

A function periodic under `c₁` and `c₂` is periodic under every integer combination
`m c₁ + n c₂` (`Function.Periodic.int_mul_add_int_mul`). For the periods `1` and `i` of a
function on `ℂ` these are the vectors of the lattice `ℤ + ℤ i`; for the periods `τ` and `1` of a
function on `ℂ` they are the vectors of the lattice `ℤ τ + ℤ`.

A function on a product is periodic under `(0, c)` exactly when it is `c`-periodic in its second
coordinate (`Function.periodic_zero_prodMk_iff`); for instance a map on the cylinder `ℝ × ℝ` of
period one in `t`. Such a function, or a predicate invariant under `b ↦ b + c` in its second
coordinate, is unchanged by `b ↦ b + n * c` for every `n ∈ ℤ`
(`Function.apply_add_int_mul_of_periodic`, `Function.iff_add_int_mul_of_periodic`). A function
that agrees with `f ∘ φ` along a line `{a} × γ` has every period that `φ` has along that line
(`Function.periodic_of_forall_comp_eq`).

A function with period `c` composed with the reflection `x ↦ -x` still has period `c`
(`Function.Periodic.comp_neg`). An even function with period `2 c` is symmetric about `c`,
`f (c - x) = f (c + x)` (`Function.Periodic.sub_eq_add_of_even`); for instance an even potential
of period `2 c` in Hill's equation, whose solutions then reflect about `c`.
Conversely, reflection symmetry about `c` characterizes period or antiperiod `2 • c` for even
and odd functions (`Function.Even.periodic_iff_forall_sub_eq_add`,
`Function.Even.antiperiodic_iff_forall_sub_eq_neg_add`,
`Function.Odd.periodic_iff_forall_sub_eq_neg_add`,
`Function.Odd.antiperiodic_iff_forall_sub_eq_add`).

The family which is a `c`-periodic function `g` at one index and zero at the others is
`c`-periodic at every index (`Function.Periodic.piSingle_apply`).

Restricting a `u`-periodic function to an additive subgroup containing `u` keeps the period `u`
(`Function.Periodic.indicator_addSubgroup`); for instance the indicator of a lattice is periodic
along the lattice.
-/

public section

namespace Function

variable {α β : Type*} [NonAssocRing α] {f : α → β} {c₁ c₂ : α}

/-- A function periodic under `c₁` and `c₂` is periodic under every integer combination
`m c₁ + n c₂`. -/
theorem Periodic.int_mul_add_int_mul (h₁ : Periodic f c₁) (h₂ : Periodic f c₂) (m n : ℤ) :
    Periodic f (m * c₁ + n * c₂) :=
  (h₁.int_mul m).add_period (h₂.int_mul n)

/-- A function on a product is periodic under `(0, c)` if and only if it is `c`-periodic in its
second coordinate. -/
theorem periodic_zero_prodMk_iff {γ δ : Type*} [AddZeroClass γ] [Add δ] {g : γ × δ → β}
    {c : δ} : Periodic g (0, c) ↔ ∀ a, Periodic (fun b ↦ g (a, b)) c :=
  ⟨fun h a b ↦ by simpa using h (a, b), fun h ⟨a, b⟩ ↦ by simpa using h a b⟩

/-- A function on a product with period `c` in its second coordinate has period `n * c` there for
every integer `n`. -/
theorem apply_add_int_mul_of_periodic {γ : Type*} {g : γ × α → β} {c : α}
    (hg : ∀ a b, g (a, b + c) = g (a, b)) (n : ℤ) (a : γ) (b : α) :
    g (a, b + n * c) = g (a, b) :=
  (Periodic.int_mul (f := fun b ↦ g (a, b)) (hg a) n) b

/-- A predicate on a product invariant under `b ↦ b + c` in its second coordinate is invariant
under `b ↦ b + n * c` for every integer `n`. -/
theorem iff_add_int_mul_of_periodic {γ : Type*} {P : γ × α → Prop} {c : α}
    (hP : ∀ a b, P (a, b + c) ↔ P (a, b)) (n : ℤ) (a : γ) (b : α) :
    P (a, b + n * c) ↔ P (a, b) :=
  (apply_add_int_mul_of_periodic (fun a b ↦ propext (hP a b)) n a b).to_iff

/-- A function `g` that agrees with `f ∘ φ` along a line `{a} × γ` has period `c` when `φ` has
period `c` along that line. For instance, an end structure `J_e(t)` agreeing with `J` in an end
chart of a cylindrical end has period one. -/
theorem periodic_of_forall_comp_eq {γ δ ε : Type*} [Add γ] {φ : δ × γ → ε} {f : ε → β}
    {g : γ → β} {a : δ} {c : γ} (hφ : ∀ b, φ (a, b + c) = φ (a, b))
    (hfg : ∀ b, f (φ (a, b)) = g b) : Periodic g c := fun b ↦ by
  rw [← hfg, ← hfg, hφ]

/-- A function with period `c`, composed with the reflection `x ↦ -x`, has period `c`. -/
theorem Periodic.comp_neg {γ : Type*} [AddCommGroup γ] {f : γ → β} {c : γ} (h : Periodic f c) :
    Periodic (fun x ↦ f (-x)) c := by
  simpa only [zero_sub] using h.const_sub 0

section Reflection

variable {γ δ : Type*} [AddCommGroup γ] {f : γ → δ} {c : γ}

/-- An even function with period `2 • c` is symmetric about `c`: `f (c - x) = f (c + x)`. -/
theorem Periodic.sub_eq_add_of_even (h : Periodic f (2 • c)) (heven : Function.Even f) (x : γ) :
    f (c - x) = f (c + x) := by
  rw [← add_sub_add_left_eq_sub c x c, ← two_nsmul, h.sub_eq', heven.eq]

/-- An even function has period `2 • c` exactly when it is even about `c`. -/
theorem Even.periodic_iff_forall_sub_eq_add (heven : Function.Even f) :
    Periodic f (2 • c) ↔ ∀ x, f (c - x) = f (c + x) := by
  refine ⟨fun h ↦ h.sub_eq_add_of_even heven, fun h x ↦ ?_⟩
  simpa [two_nsmul, sub_add_eq_sub_sub, add_comm, add_left_comm, add_assoc, heven.eq] using
    (h (c + x)).symm

/-- An even function has antiperiod `2 • c` exactly when it is odd about `c`. -/
theorem Even.antiperiodic_iff_forall_sub_eq_neg_add [InvolutiveNeg δ]
    (heven : Function.Even f) :
    Antiperiodic f (2 • c) ↔ ∀ x, f (c - x) = -f (c + x) := by
  constructor
  · intro h x
    rw [← add_sub_add_left_eq_sub c x c, ← two_nsmul, h.sub_eq', heven.eq]
  · intro h x
    simpa [two_nsmul, sub_add_eq_sub_sub, add_comm, add_left_comm, add_assoc, heven.eq] using
      (neg_eq_iff_eq_neg.1 (h (c + x)).symm)

/-- An odd function has period `2 • c` exactly when it is odd about `c`. -/
theorem Odd.periodic_iff_forall_sub_eq_neg_add [InvolutiveNeg δ] (hodd : Function.Odd f) :
    Periodic f (2 • c) ↔ ∀ x, f (c - x) = -f (c + x) := by
  constructor
  · intro h x
    rw [← add_sub_add_left_eq_sub c x c, ← two_nsmul, h.sub_eq', hodd.eq]
  · intro h x
    simpa [two_nsmul, sub_add_eq_sub_sub, add_comm, add_left_comm, add_assoc, hodd.eq] using
      (neg_eq_iff_eq_neg.1 (h (c + x)).symm)

/-- An odd function has antiperiod `2 • c` exactly when it is even about `c`. -/
theorem Odd.antiperiodic_iff_forall_sub_eq_add [InvolutiveNeg δ] (hodd : Function.Odd f) :
    Antiperiodic f (2 • c) ↔ ∀ x, f (c - x) = f (c + x) := by
  constructor
  · intro h x
    rw [← add_sub_add_left_eq_sub c x c, ← two_nsmul, h.sub_eq', hodd.eq, neg_neg]
  · intro h x
    simpa [two_nsmul, sub_add_eq_sub_sub, add_comm, add_left_comm, add_assoc, hodd.eq] using
      (h (c + x)).symm

end Reflection

/-- The family which is a `c`-periodic function `g` at the index `i` and zero at the other indices
is `c`-periodic at every index. -/
theorem Periodic.piSingle_apply {ι γ δ : Type*} [DecidableEq ι] [Add γ] [Zero δ] {g : γ → δ} {c : γ}
    (hg : Periodic g c) (i j : ι) : Periodic ((Pi.single i g : ι → γ → δ) j) c := by
  rcases eq_or_ne j i with rfl | h
  · simpa using hg
  · rw [Pi.single_eq_of_ne h]
    exact fun _ ↦ rfl

/-- The lift of a periodic function, composed with the quotient map, is the function itself. -/
@[simp]
theorem Periodic.lift_comp_coe {γ : Type*} [AddGroup γ] {f : γ → β} {c : γ} (h : Periodic f c) :
    h.lift ∘ ((↑) : γ → γ ⧸ AddSubgroup.zmultiples c) = f :=
  funext h.lift_coe

/-- Restricting a `u`-periodic function to an additive subgroup `U` containing `u` keeps the
period `u`: the indicator of `U` with values `f` is `u`-periodic. -/
theorem Periodic.indicator_addSubgroup {γ : Type*} [AddGroup γ] [Zero β] {f : γ → β} {u : γ}
    (hf : Periodic f u) {U : AddSubgroup γ} (hu : u ∈ U) :
    Periodic ((U : Set γ).indicator f) u := fun v ↦ by
  by_cases hv : v ∈ U
  · rw [Set.indicator_of_mem (U.add_mem hv hu), Set.indicator_of_mem hv, hf v]
  · rw [Set.indicator_of_notMem ((U.add_mem_cancel_right hu).not.mpr hv),
      Set.indicator_of_notMem hv]

end Function
