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
# Infinite order of Dehn twists on a closed orientable surface

The algebraic pure mapping class group of a closed orientable surface contains the explicit
twists `twistA i k` (`bᵢ ↦ aᵢ ^ k * bᵢ`) and `twistB i k` (`aᵢ ↦ bᵢ ^ k * aᵢ`) of
`TauCeti.GroupTheory.SurfaceGroup.PureMappingClass.Twist`. This file proves that these explicit
Dehn twists have infinite order, both as automorphisms of `S⁺(g, 0)` and as elements of
`pureMappingClassAut g 0`. This is the closed-surface analogue of the annulus Dehn twist having
infinite order in the smooth mapping class group `Mod(A)` (`orderOf_annulusDehnTwist`).

## Main results

* `TauCeti.SurfaceGroup.Orientable.twistA_injective`: the integer powers of `twistA i` are
  distinct.
* `TauCeti.SurfaceGroup.Orientable.orderOf_twistA_one`,
  `orderOf_twistA_one_in_pureMappingClassAut`: `twistA i 1` has infinite order.
* `TauCeti.SurfaceGroup.Orientable.twistB_injective`,
  `orderOf_twistB_one`, `orderOf_twistB_one_in_pureMappingClassAut`: the analogous results for
  `twistB i 1`.
-/

public section

noncomputable section

namespace TauCeti

namespace SurfaceGroup

namespace Orientable

/-- The coordinate character of the closed orientable surface group at the generator `aᵢ`: it
sends `aᵢ` to `1`, every other `aⱼ` and every `bⱼ` to `0`. -/
private def aCoord (g : ℕ) (i : Fin g) : Orientable g 0 →* Multiplicative ℤ :=
  lift (fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1)
    (fun _ ↦ (1 : Multiplicative ℤ)) Fin.elim0 <| by
      have h := orientableWord_of_commute
        (α := fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1)
        (β := fun _ ↦ (1 : Multiplicative ℤ)) (fun _ ↦ Commute.one_right _) Fin.elim0
      simpa using h

/-- The coordinate character of the closed orientable surface group at the generator `bᵢ`: it
sends `bᵢ` to `1`, every other `bⱼ` and every `aⱼ` to `0`. -/
private def bCoord (g : ℕ) (i : Fin g) : Orientable g 0 →* Multiplicative ℤ :=
  lift (fun _ ↦ (1 : Multiplicative ℤ))
    (fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) Fin.elim0 <| by
      have h := orientableWord_of_commute
        (α := fun _ ↦ (1 : Multiplicative ℤ))
        (β := fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1)
        (fun _ ↦ Commute.one_left _) Fin.elim0
      simpa using h

@[simp]
private theorem aCoord_a_self (g : ℕ) (i : Fin g) :
    aCoord g i (a g 0 i) = Multiplicative.ofAdd 1 := by
  simp [aCoord]

@[simp]
private theorem aCoord_a_of_ne {g : ℕ} {i j : Fin g} (h : j ≠ i) :
    aCoord g i (a g 0 j) = 1 := by
  simp [aCoord, h]

@[simp]
private theorem bCoord_b_self (g : ℕ) (i : Fin g) :
    bCoord g i (b g 0 i) = Multiplicative.ofAdd 1 := by
  simp [bCoord]

@[simp]
private theorem bCoord_b_of_ne {g : ℕ} {i j : Fin g} (h : j ≠ i) :
    bCoord g i (b g 0 j) = 1 := by
  simp [bCoord, h]

/-- The integer powers of the twist `twistA i` are distinct. -/
theorem twistA_injective (g : ℕ) (i : Fin g) :
    Function.Injective (twistA (m := 0) i) := by
  intro k l h
  have hb := congrArg (fun φ : MulAut (Orientable g 0) => φ (b g 0 i)) h
  simp only [twistA_b_self] at hb
  have ha : a g 0 i ^ k = a g 0 i ^ l := mul_right_cancel hb
  have hc := congrArg (aCoord g i) ha
  simp only [map_zpow, aCoord_a_self] at hc
  exact Multiplicative.ofAdd.injective (by simpa [← ofAdd_zsmul] using hc)

/-- The twist `twistA i 1` is a nontrivial automorphism of the closed orientable surface group. -/
theorem twistA_one_ne_one (g : ℕ) (i : Fin g) :
    twistA (m := 0) i 1 ≠ 1 := by
  intro h
  have h0 : twistA (m := 0) i 1 = twistA (m := 0) i 0 := by
    simpa [twistA_zero] using h
  exact absurd (twistA_injective g i h0) (by norm_num)

/-- The twist `twistA i 1` has infinite order in `Aut(S⁺(g, 0))`. -/
theorem orderOf_twistA_one (g : ℕ) (i : Fin g) :
    orderOf (twistA (m := 0) i 1) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn hpow
  have h0 : twistA (m := 0) i (n * 1) = twistA (m := 0) i 0 := by
    rw [← twistA_pow, hpow, twistA_zero]
  have h : (n : ℤ) * 1 = 0 := twistA_injective g i h0
  omega

/-- The twist `twistA i 1` has infinite order in `pureMappingClassAut g 0`. -/
theorem orderOf_twistA_one_in_pureMappingClassAut (g : ℕ) (i : Fin g) :
    orderOf (⟨twistA (m := 0) i 1,
      twistA_mem_pureMappingClassAut (g := g) (m := 0) i 1⟩ :
        pureMappingClassAut g 0) = 0 := by
  rw [Subgroup.orderOf_mk]
  exact orderOf_twistA_one g i

/-- The integer powers of the twist `twistB i` are distinct. -/
theorem twistB_injective (g : ℕ) (i : Fin g) :
    Function.Injective (twistB (m := 0) i) := by
  intro k l h
  have ha := congrArg (fun φ : MulAut (Orientable g 0) => φ (a g 0 i)) h
  simp only [twistB_a_self] at ha
  have hb : b g 0 i ^ k = b g 0 i ^ l := mul_right_cancel ha
  have hc := congrArg (bCoord g i) hb
  simp only [map_zpow, bCoord_b_self] at hc
  exact Multiplicative.ofAdd.injective (by simpa [← ofAdd_zsmul] using hc)

/-- The twist `twistB i 1` is a nontrivial automorphism of the closed orientable surface group. -/
theorem twistB_one_ne_one (g : ℕ) (i : Fin g) :
    twistB (m := 0) i 1 ≠ 1 := by
  intro h
  have h0 : twistB (m := 0) i 1 = twistB (m := 0) i 0 := by
    simpa [twistB_zero] using h
  exact absurd (twistB_injective g i h0) (by norm_num)

/-- The twist `twistB i 1` has infinite order in `Aut(S⁺(g, 0))`. -/
theorem orderOf_twistB_one (g : ℕ) (i : Fin g) :
    orderOf (twistB (m := 0) i 1) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn hpow
  have h0 : twistB (m := 0) i (n * 1) = twistB (m := 0) i 0 := by
    rw [← twistB_pow, hpow, twistB_zero]
  have h : (n : ℤ) * 1 = 0 := twistB_injective g i h0
  omega

/-- The twist `twistB i 1` has infinite order in `pureMappingClassAut g 0`. -/
theorem orderOf_twistB_one_in_pureMappingClassAut (g : ℕ) (i : Fin g) :
    orderOf (⟨twistB (m := 0) i 1,
      twistB_mem_pureMappingClassAut (g := g) (m := 0) i 1⟩ :
        pureMappingClassAut g 0) = 0 := by
  rw [Subgroup.orderOf_mk]
  exact orderOf_twistB_one g i

end Orientable

end SurfaceGroup

end TauCeti
