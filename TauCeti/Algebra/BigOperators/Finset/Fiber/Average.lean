/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt

/-!
# Averaging over the fibres of a map

For a map `q : α → β` out of a finite type, `Function.fiberAverage q g` replaces a function
`g : α → E` by its average over the fibres of `q`: at `x` it is the average of `g` over the
points `y` with `q y = q x`. It is a linear projection onto the functions that are constant on
the fibres of `q`, and it preserves the sum of `g` over each fibre. On a finite space with
counting measure it is the conditional expectation for the partition into the fibres of `q`.

## Main declarations

* `Function.fiberAverage q g`: the average of `g` over the fibre of `q` through a point.
* `Function.fiberAverage_eq_comp`: the fibre average factors through `q`.
* `Function.fiberAverage_add`, `Function.fiberAverage_smul`, …: the fibre average is linear.
* `Function.fiberAverage_comp`: functions constant on the fibres of `q` are fixed, so
  `Function.fiberAverage_fiberAverage` the fibre average is idempotent.
* `Function.sum_filter_fiberAverage`: the fibre average has the same sum over each fibre.
-/

public section

namespace Function

variable {α β E : Type*} [Fintype α] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  (q : α → β)

/-- The average `#{y | q y = q x}⁻¹ • ∑_{q y = q x} g y` of `g` over the fibre of `q` through
`x`. -/
noncomputable def fiberAverage (g : α → E) (x : α) : E :=
  ((Finset.univ.filter (fun y ↦ q y = q x)).card : ℝ)⁻¹ •
    ∑ y ∈ Finset.univ.filter (fun y ↦ q y = q x), g y

/-- The defining formula of the fibre average. -/
theorem fiberAverage_def (g : α → E) (x : α) :
    fiberAverage q g x = ((Finset.univ.filter (fun y ↦ q y = q x)).card : ℝ)⁻¹ •
      ∑ y ∈ Finset.univ.filter (fun y ↦ q y = q x), g y := by
  rw [fiberAverage]

/-- The fibre average factors through `q`: it is the average over the fibre `q ⁻¹' {b}`,
evaluated at `b = q x`. -/
theorem fiberAverage_eq_comp (g : α → E) :
    fiberAverage q g = (fun b ↦ ((Finset.univ.filter (fun y ↦ q y = b)).card : ℝ)⁻¹ •
      ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), g y) ∘ q := by
  funext x
  rw [fiberAverage_def, Function.comp_apply]

/-- The fibre average is constant on each fibre of `q`. -/
theorem fiberAverage_eq_of_eq (g : α → E) {x y : α} (h : q x = q y) :
    fiberAverage q g x = fiberAverage q g y := by
  simp only [fiberAverage, h]

/-- The fibre average of zero is zero. -/
@[simp]
theorem fiberAverage_zero : fiberAverage q (0 : α → E) = 0 := by
  funext x
  simp only [fiberAverage_def, Pi.zero_apply, Finset.sum_const_zero, smul_zero]

/-- The fibre average is additive. -/
@[simp]
theorem fiberAverage_add (g h : α → E) :
    fiberAverage q (g + h) = fiberAverage q g + fiberAverage q h := by
  funext x
  simp only [fiberAverage_def, Pi.add_apply, Finset.sum_add_distrib, smul_add]

/-- The fibre average commutes with negation. -/
@[simp]
theorem fiberAverage_neg (g : α → E) : fiberAverage q (-g) = -fiberAverage q g := by
  funext x
  simp only [fiberAverage_def, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

/-- The fibre average commutes with subtraction. -/
@[simp]
theorem fiberAverage_sub (g h : α → E) :
    fiberAverage q (g - h) = fiberAverage q g - fiberAverage q h := by
  funext x
  simp only [fiberAverage_def, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- The fibre average commutes with scalar multiplication. -/
@[simp]
theorem fiberAverage_smul {R : Type*} [Monoid R] [DistribMulAction R E] [SMulCommClass ℝ R E]
    (c : R) (g : α → E) : fiberAverage q (c • g) = c • fiberAverage q g := by
  funext x
  simp only [fiberAverage_def, Pi.smul_apply, ← Finset.smul_sum, smul_comm _ c]

/-- A function constant on the fibres of `q` is its own fibre average. -/
@[simp]
theorem fiberAverage_comp (f : β → E) : fiberAverage q (f ∘ q) = f ∘ q := by
  funext x
  have hx : x ∈ Finset.univ.filter (fun y ↦ q y = q x) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  simp only [fiberAverage_def, Function.comp_apply]
  rw [Finset.sum_congr rfl fun y hy ↦ congrArg f (Finset.mem_filter.1 hy).2, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, hx⟩))]

/-- The fibre average of a constant function is that constant. -/
@[simp]
theorem fiberAverage_const (c : E) : fiberAverage q (fun _ ↦ c) = fun _ ↦ c :=
  fiberAverage_comp q (fun _ ↦ c)

/-- Taking the fibre average twice is the same as taking it once. -/
@[simp]
theorem fiberAverage_fiberAverage (g : α → E) :
    fiberAverage q (fiberAverage q g) = fiberAverage q g := by
  rw [fiberAverage_eq_comp q g, fiberAverage_comp]

/-- Summing the fibre average over a fibre of `q` gives the sum of `g` over it. -/
@[simp]
theorem sum_filter_fiberAverage (g : α → E) (b : β) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), fiberAverage q g y =
      ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), g y := by
  rcases (Finset.univ.filter (fun y ↦ q y = b)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp only [h, Finset.sum_empty]
  have hb : q x = b := (Finset.mem_filter.1 hx).2
  subst hb
  rw [Finset.sum_congr rfl fun y hy ↦ fiberAverage_eq_of_eq q g (Finset.mem_filter.1 hy).2,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, fiberAverage,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, hx⟩))]

end Function
