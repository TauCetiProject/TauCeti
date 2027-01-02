/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum
public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist

/-!
# Infinite order of the handle–peripheral Dehn twist

The algebraic pure mapping class group of `S⁺(g + 1, m)` contains the explicit twist
`handlePeripheralTwist j k`: for the last handle `(a, b)` and `t = b⁻¹ a b p₁ ⋯ pⱼ`, it sends
`b` to `b * t ^ k`, conjugates each of `p₁, …, pⱼ` by `t ^ k`, and fixes all other generators. This
file proves that these twists are nontrivial and have infinite order, both in
`Aut(S⁺(g + 1, m))` and in `pureMappingClassAut (g + 1) m`. It completes, for the algebraic pure
mapping class group, the Dehn twist order interface begun by the annulus Dehn twist and the handle
twists `twistA`/`twistB`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.handlePeripheralTwist_injective`: the integer twists
  `handlePeripheralTwist j k` are distinct.
* `TauCeti.SurfaceGroup.Orientable.handlePeripheralTwist_one_ne_one`,
  `orderOf_handlePeripheralTwist_one`: `handlePeripheralTwist j 1` has infinite order.
* `TauCeti.SurfaceGroup.Orientable.orderOf_handlePeripheralTwist_one_in_pureMappingClassAut`:
  the same in `pureMappingClassAut (g + 1) m`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The coordinate character of `S⁺(g, m)` at the generator `aᵢ`: it sends `aᵢ` to `1` and every
other `aⱼ`, every `bⱼ` and every peripheral element to `0`. -/
private def aCoord (g m : ℕ) (i : Fin g) : Orientable g m →* Multiplicative ℤ :=
  lift (fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1)
    (fun _ ↦ (1 : Multiplicative ℤ)) (fun _ ↦ (1 : Multiplicative ℤ)) <| by
      have h := orientableWord_of_commute
        (α := fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1)
        (β := fun _ ↦ (1 : Multiplicative ℤ)) (fun _ ↦ Commute.one_right _)
        (fun _ : Fin m ↦ (1 : Multiplicative ℤ))
      simpa using h

@[simp]
private theorem aCoord_a_self (g m : ℕ) (i : Fin g) :
    aCoord g m i (a g m i) = Multiplicative.ofAdd 1 := by
  simp [aCoord]

@[simp]
private theorem aCoord_a_of_ne {g m : ℕ} {i j : Fin g} (h : j ≠ i) :
    aCoord g m i (a g m j) = 1 := by
  simp [aCoord, h]

@[simp]
private theorem aCoord_b (g m : ℕ) (i : Fin g) (j : Fin g) :
    aCoord g m i (b g m j) = 1 := by
  simp [aCoord]

@[simp]
private theorem aCoord_peripheral (g m : ℕ) (i : Fin g) (j : Fin m) :
    aCoord g m i (peripheral g m j) = 1 := by
  simp [aCoord]

/-- A product of peripheral elements has coordinate `0` at every `a`-generator. -/
private theorem aCoord_list_prod_eq_one {g m : ℕ} (i : Fin g) (l : List (Orientable g m))
    (hl : ∀ x ∈ l, ∃ j : Fin m, x = peripheral g m j) :
    aCoord g m i l.prod = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨j, rfl⟩ := hl x (by simp)
      have hxs : ∀ y ∈ xs, ∃ j : Fin m, y = peripheral g m j := fun y hy => hl y (by simp [hy])
      simp [ih hxs]

/-- The character `aCoord` takes value `1` on the handle–peripheral loop `b⁻¹ a b p₁ ⋯ pⱼ`. -/
private theorem aCoord_handlePeripheralLoop (g m j : ℕ) :
    aCoord (g + 1) m (Fin.last g) (handlePeripheralLoop (g := g) (m := m) j) =
      Multiplicative.ofAdd 1 := by
  rw [handlePeripheralLoop_def]
  simp only [map_mul, map_inv, aCoord_b, aCoord_a_self, inv_one, one_mul, mul_one]
  have hP : aCoord (g + 1) m (Fin.last g)
      (List.take j (List.ofFn (peripheral (g + 1) m))).prod = 1 := by
    apply aCoord_list_prod_eq_one
    intro x hx
    obtain ⟨l, -, rfl⟩ := List.mem_ofFn.1 ((List.take_prefix j _).subset hx)
    exact ⟨l, rfl⟩
  rw [hP, mul_one]

/-- The integer twists `handlePeripheralTwist j k` are distinct. -/
theorem handlePeripheralTwist_injective (g m j : ℕ) :
    Function.Injective (fun k : ℤ => handlePeripheralTwist (g := g) (m := m) j k) := by
  intro k l h
  have hb := congrArg (fun φ : MulAut (Orientable (g + 1) m) =>
    φ (b (g + 1) m (Fin.last g))) h
  simp only [handlePeripheralTwist_b_last] at hb
  have ht : handlePeripheralLoop (g := g) (m := m) j ^ k =
      handlePeripheralLoop (g := g) (m := m) j ^ l := mul_left_cancel hb
  have hc := congrArg (aCoord (g + 1) m (Fin.last g)) ht
  simp only [map_zpow, aCoord_handlePeripheralLoop] at hc
  exact Multiplicative.ofAdd.injective (by simpa [← ofAdd_zsmul] using hc)

/-- The twist `handlePeripheralTwist j 1` is a nontrivial automorphism of `S⁺(g + 1, m)`. -/
theorem handlePeripheralTwist_one_ne_one (g m j : ℕ) :
    handlePeripheralTwist (g := g) (m := m) j 1 ≠ 1 := by
  intro h
  have h0 : handlePeripheralTwist (g := g) (m := m) j 1 =
      handlePeripheralTwist (g := g) (m := m) j 0 := by
    simpa [handlePeripheralTwist_zero] using h
  exact absurd (handlePeripheralTwist_injective g m j h0) (by norm_num)

/-- The twist `handlePeripheralTwist j 1` has infinite order in `Aut(S⁺(g + 1, m))`. -/
theorem orderOf_handlePeripheralTwist_one (g m j : ℕ) :
    orderOf (handlePeripheralTwist (g := g) (m := m) j 1) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn hpow
  have h0 : handlePeripheralTwist (g := g) (m := m) j (n * 1) =
      handlePeripheralTwist (g := g) (m := m) j 0 := by
    rw [← handlePeripheralTwist_pow, hpow, handlePeripheralTwist_zero]
  have h : (n : ℤ) * 1 = 0 := handlePeripheralTwist_injective g m j h0
  omega

/-- The twist `handlePeripheralTwist j 1` has infinite order in `pureMappingClassAut (g + 1) m`. -/
theorem orderOf_handlePeripheralTwist_one_in_pureMappingClassAut (g m j : ℕ) :
    orderOf (⟨handlePeripheralTwist (g := g) (m := m) j 1,
      handlePeripheralTwist_mem_pureMappingClassAut (g := g) (m := m) j 1⟩ :
        pureMappingClassAut (g + 1) m) = 0 := by
  rw [Subgroup.orderOf_mk]
  exact orderOf_handlePeripheralTwist_one g m j

end Orientable

end SurfaceGroup

end TauCeti
