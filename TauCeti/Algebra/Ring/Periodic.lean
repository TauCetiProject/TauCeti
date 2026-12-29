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
public import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Ring

/-!
# Periodicity under integer combinations of two periods, in a product coordinate, under reflection,
of single-index families and of subgroup indicators, and functions with a multiplier under
translation

A function periodic under `c₁` and `c₂` is periodic under every integer combination
`m c₁ + n c₂` (`Function.Periodic.int_mul_add_int_mul`). For the periods `1` and `i` of a
function on `ℂ` these are the vectors of the lattice `ℤ + ℤ i`; for the periods `τ` and `1` of a
function on `ℂ` they are the vectors of the lattice `ℤ τ + ℤ`.

A function on a product is periodic under `(0, c)` exactly when it is `c`-periodic in its second
coordinate (`Function.periodic_zero_prodMk_iff`); for instance a map on the cylinder `ℝ × ℝ` of
period one in `t`. Such a function, or a predicate invariant under `b ↦ b + c` in its second
coordinate, is unchanged by `b ↦ b + n * c` for every `n ∈ ℤ`
(`Function.apply_add_int_mul_of_periodic`, `Function.iff_add_int_mul_of_periodic`), and likewise
for a function `c`-periodic in its first coordinate
(`Function.apply_add_int_mul_of_periodic_fst`). A function
that agrees with `f ∘ φ` along a line `{a} × γ` has every period that `φ` has along that line
(`Function.periodic_of_forall_comp_eq`). A function on a product periodic in its second
coordinate that eventually agrees, along a nontrivial filter in the first coordinate, with a
function `x` of the second forces `x` to have the same period
(`Function.periodic_of_eventually_eq`). If the end of one periodic slice matches the start of
another, the opposite endpoints also match (`Function.apply_seam_symm_of_periodic_snd`).

A function with period `c` composed with the reflection `x ↦ -x` still has period `c`
(`Function.Periodic.comp_neg`). A function into a torsion-free additive group has antiperiod
`0` only if it is zero (`Function.antiperiodic_zero_iff`). An even function with period `2 c` is
symmetric about `c`, `f (c - x) = f (c + x)` (`Function.Periodic.sub_eq_add_of_even`); for
instance an even potential of period `2 c` in Hill's equation, whose solutions then reflect about
`c`.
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

Functions with a multiplier `u(x + T) = ρ u(x)` satisfy the corresponding iteration formula
`Function.apply_add_nsmul_eq_pow_mul`; the coupled relation `u(x + T) = ρ u(x) + c v(x)`
with `v(x + T) = ρ v(x)` has iteration formula `Function.apply_add_succ_nsmul_eq_pow_mul_add`.
An involutive multiplier gives period `2 • T` (`Function.periodic_two_nsmul_of_forall_add_eq_mul`)
and passes through reflection (`Function.apply_neg_add_eq_mul`). A multiplier passes through
cancellation of a nonzero constant factor (`Function.forall_add_eq_mul_of_eq_mul`).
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

/-- If two maps are periodic in the second coordinate and the end of the first period matches
the start of the second, the end of the second period matches the start of the first. -/
theorem apply_seam_symm_of_periodic_snd {ι α β : Type*} [AddZeroClass α] {f g : ι × α → β}
    {p q : α} (hf : ∀ z : ι × α, f (z.1, z.2 + p) = f z)
    (hg : ∀ z : ι × α, g (z.1, z.2 + q) = g z)
    (h : ∀ s, f (s, p) = g (s, 0)) (s : ι) : g (s, q) = f (s, 0) := by
  have hfs : Periodic (fun t ↦ f (s, t)) p := fun t ↦ hf (s, t)
  have hgs : Periodic (fun t ↦ g (s, t)) q := fun t ↦ hg (s, t)
  exact hgs.eq.trans ((h s).symm.trans hfs.eq)

/-- A function on a product with period `c` in its second coordinate has period `n * c` there for
every integer `n`. -/
theorem apply_add_int_mul_of_periodic {γ : Type*} {g : γ × α → β} {c : α}
    (hg : ∀ a b, g (a, b + c) = g (a, b)) (n : ℤ) (a : γ) (b : α) :
    g (a, b + n * c) = g (a, b) :=
  (Periodic.int_mul (f := fun b ↦ g (a, b)) (hg a) n) b

/-- A function on a product with period `c` in its first coordinate has period `n * c` there for
every integer `n`. -/
theorem apply_add_int_mul_of_periodic_fst {γ : Type*} {g : α × γ → β} {c : α}
    (hg : ∀ a b, g (a + c, b) = g (a, b)) (n : ℤ) (a : α) (b : γ) :
    g (a + n * c, b) = g (a, b) :=
  (Periodic.int_mul (f := fun a ↦ g (a, b)) (fun a ↦ hg a b) n) a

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

/-- If a map `u` of period `c` in its second variable eventually agrees along a nontrivial filter
in the first variable with a function `x` of the second, then `x` has period `c`. For instance, the
Hamiltonian at an end of a Floer cylinder inherits the periodicity of the perturbation. -/
theorem periodic_of_eventually_eq {γ δ : Type*} [AddZeroClass γ] [Add δ] {u : γ × δ → β}
    {x : δ → β} {c : δ} {l : Filter γ} [l.NeBot] (hu : ∀ z, u (z + (0, c)) = u z)
    (h : ∀ᶠ s in l, ∀ t, u (s, t) = x t) :
    Periodic x c := by
  obtain ⟨s, hs⟩ := h.exists
  exact periodic_of_forall_comp_eq (f := id)
    (fun t ↦ by rw [← hu (s, t), Prod.mk_add_mk, add_zero]) hs

/-- A function with period `c`, composed with the reflection `x ↦ -x`, has period `c`. -/
theorem Periodic.comp_neg {γ : Type*} [AddCommGroup γ] {f : γ → β} {c : γ} (h : Periodic f c) :
    Periodic (fun x ↦ f (-x)) c := by
  simpa only [zero_sub] using h.const_sub 0

/-- A function with antiperiod `0` into a torsion-free additive group is zero, since there the
only element equal to its own negative is zero. -/
theorem antiperiodic_zero_iff {γ δ : Type*} [AddZeroClass γ] [AddGroup δ] [IsAddTorsionFree δ]
    {f : γ → δ} : Antiperiodic f 0 ↔ f = 0 :=
  ⟨fun h ↦ funext fun x ↦ self_eq_neg.1 (by simpa only [add_zero] using h x),
    fun h x ↦ by simp [h]⟩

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

/-- If `u(x + T) = ρ u(x)` for all `x`, then `u(x + n • T) = ρⁿ u(x)`. -/
theorem apply_add_nsmul_eq_pow_mul {A R : Type*} [AddMonoid A] [Monoid R] {T : A}
    {u : A → R} {ρ : R} (h : ∀ x, u (x + T) = ρ * u x) (n : ℕ) (x : A) :
    u (x + n • T) = ρ ^ n * u x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, h, ih]
    simp [pow_succ', mul_assoc]

/-- If `u(x + T) = ρ u(x) + c v(x)` and `v(x + T) = ρ v(x)` for all `x`, then
`u(x + (n + 1) • T) = ρⁿ⁺¹ u(x) + (n + 1) ρⁿ c v(x)`. -/
theorem apply_add_succ_nsmul_eq_pow_mul_add {A R : Type*} [AddMonoid A]
    [CommSemiring R] {T : A} {u v : A → R} {ρ c : R}
    (hv : ∀ x, v (x + T) = ρ * v x) (hu : ∀ x, u (x + T) = ρ * u x + c * v x) (n : ℕ)
    (x : A) :
    u (x + (n + 1) • T) = ρ ^ (n + 1) * u x + (n + 1 : ℕ) * ρ ^ n * c * v x := by
  induction n with
  | zero => simpa using hu x
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, hu, ih, apply_add_nsmul_eq_pow_mul hv]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- If `s² = 1` and `u(x + T) = s u(x)` for all `x`, then the reflection `x ↦ u(-x)` satisfies
the same relation: `u(-(x + T)) = s u(-x)`. -/
theorem apply_neg_add_eq_mul {A R : Type*} [AddCommGroup A] [Monoid R] {T : A}
    {u : A → R} {s : R} (hs : s ^ 2 = 1) (h : ∀ x, u (x + T) = s * u x) (x : A) :
    u (-(x + T)) = s * u (-x) := by
  have := h (-(x + T))
  rw [neg_add', sub_add_cancel] at this
  rw [this, neg_add', ← mul_assoc, ← sq, hs, one_mul]

/-- A function with an involutive multiplier under translation by `T` has period `2 • T`. -/
theorem periodic_two_nsmul_of_forall_add_eq_mul {A R : Type*} [AddMonoid A] [Monoid R]
    {T : A}
    {u : A → R} {s : R} (hs : s ^ 2 = 1)
    (h : ∀ x, u (x + T) = s * u x) : Periodic u (2 • T) := fun x ↦ by
  simpa [hs] using apply_add_nsmul_eq_pow_mul h 2 x

/-- A nonzero constant multiple of a function has a multiplier only if the function does. -/
theorem forall_add_eq_mul_of_eq_mul {A R : Type*} [Add A] [CommMonoidWithZero R]
    [IsCancelMulZero R] {T : A} {f u : A → R} {k s : R} (hk : k ≠ 0)
    (he : ∀ x, f x = k * u x) (hf : ∀ x, f (x + T) = s * f x) (x : A) :
    u (x + T) = s * u x := by
  apply mul_left_cancel₀ hk
  simpa [he, mul_assoc, mul_left_comm] using hf x

end Function
