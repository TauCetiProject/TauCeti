/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.PSub
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal

/-!
# A Kashiwara crystal over a Cartan datum with one simple root

Over a Cartan datum with one simple root `α`, there is an upper seminormal crystal on the natural
numbers in which `n` has weight `-n α`, `ε n = n` and `φ n = -n`, the raising operator is
`n + 1 ↦ n`, and the lowering operator is `n ↦ n + 1`. It is not seminormal. The crystal `B(∞)` of
the quantized enveloping algebra of `sl₂` has this form, with `n` the class of the `n`-th divided
power of the generator.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

variable [Unique ι]

/-- The upper seminormal crystal on the natural numbers over a Cartan datum with one simple root:
`n` has weight `-n α`, the raising operator is `n + 1 ↦ n`, and the lowering operator is
`n ↦ n + 1`. -/
noncomputable def nat : KashiwaraCrystal D ℕ :=
  ofLocallyNilpotent (fun n => -(n • D.root default)) (fun _ => Nat.ppred) (fun _ n => some (n + 1))
    (fun _ _ _ => by rw [Nat.ppred_eq_some, Option.some_inj])
    (fun i m n h => by
      rw [← Nat.ppred_eq_some.1 h, Nat.succ_eq_add_one, Subsingleton.elim i default, add_smul,
        one_smul]
      abel)
    fun _ => Option.exists_iterate_eq_none_of_lt (r := id) fun h =>
      Nat.lt_of_succ_le (Nat.ppred_eq_some.1 h).le

variable (i : ι) (n : ℕ)

@[simp] theorem nat_wt : (nat D).wt n = -(n • D.root default) := by simp [nat]

@[simp] theorem nat_e_zero : (nat D).e i 0 = none := by simp [nat]

@[simp] theorem nat_e_succ : (nat D).e i (n + 1) = some n := by simp [nat]

@[simp] theorem nat_f : (nat D).f i n = some (n + 1) := by simp [nat]

@[simp] theorem nat_ε : (nat D).ε i n = ((n : ℤ) : WithBot ℤ) := by
  rw [nat, ofLocallyNilpotent_ε, ← Option.eq_iterateLength (g := Nat.ppred) _ (s := id)
    (fun _ => Nat.ppred_eq_none.1) (fun _ _ => Nat.ppred_eq_some.1), id_eq]

@[simp] theorem nat_φ : (nat D).φ i n = ((-n : ℤ) : WithBot ℤ) := by
  have h : D.pairing ((nat D).wt n) (D.coroot i) = -(n * 2) := by
    simp [Subsingleton.elim i default, D.pairing_root_coroot_self]
  rw [φ_eq_ε_add, nat_ε, h, ← WithBot.coe_add]
  congr 1
  ring

@[simp]
theorem isUpperSeminormal_nat : (nat D).IsUpperSeminormal :=
  isUpperSeminormal_ofLocallyNilpotent ..

/-- The crystal on the natural numbers is not seminormal. -/
@[simp]
theorem not_isSeminormal_nat : ¬(nat D).IsSeminormal :=
  not_isSeminormal_of_f_ne_none (i := default) (by simp)

/-- The element `0` is the only one with `ε = 0`. -/
theorem nat_ε_eq_zero_iff : (nat D).ε i n = 0 ↔ n = 0 := by
  rw [nat_ε]
  norm_cast

end KashiwaraCrystal

end TauCeti
