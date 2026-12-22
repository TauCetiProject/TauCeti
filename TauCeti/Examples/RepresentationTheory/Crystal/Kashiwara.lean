/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.UpperSeminormal

/-!
# Kashiwara crystals with no simple root and with one simple root

* Over a Cartan datum with empty index set, a crystal is a set with a weight map, and the tensor
  product is the product of sets with the sum of the weights.
* Over a Cartan datum with one simple root `α`, there is an upper seminormal crystal on the natural
  numbers in which `n` has weight `-n α`, `ε n = n` and `φ n = -n`, the raising operator is
  `n + 1 ↦ n`, and the lowering operator is `n ↦ n + 1`. It is not seminormal. The crystal `B(∞)`
  of the quantized enveloping algebra of `sl₂` has this form, with `n` the class of the `n`-th
  divided power of the generator.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

section IsEmpty

variable [IsEmpty ι] (B : Type*)

/-- Over a Cartan datum with empty index set, a crystal is a set with a weight map. -/
def equivWeight : KashiwaraCrystal D B ≃ (B → X) where
  toFun c := c.wt
  invFun wt :=
    { wt := wt
      e := isEmptyElim
      f := isEmptyElim
      ε := isEmptyElim
      φ := isEmptyElim
      φ_eq_ε_add := isEmptyElim
      f_eq_some_iff := fun {i} => isEmptyElim i
      wt_of_e_eq_some := fun {i} => isEmptyElim i
      ε_of_e_eq_some := fun {i} => isEmptyElim i
      e_eq_none_of_ε_eq_bot := fun {i} => isEmptyElim i }
  left_inv _ := KashiwaraCrystal.ext rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  right_inv _ := rfl

@[simp]
theorem equivWeight_apply (c : KashiwaraCrystal D B) : equivWeight D B c = c.wt := (rfl)

@[simp]
theorem equivWeight_symm_wt (wt : B → X) : ((equivWeight D B).symm wt).wt = wt := (rfl)

/-- Over a Cartan datum with empty index set, the tensor product is the product of sets with the sum
of the weights. -/
theorem tensor_equivWeight_symm {B₁ B₂ : Type*} (w₁ : B₁ → X) (w₂ : B₂ → X) :
    ((equivWeight D B₁).symm w₁).tensor ((equivWeight D B₂).symm w₂) =
      (equivWeight D (B₁ × B₂)).symm fun x => w₁ x.1 + w₂ x.2 :=
  (equivWeight D _).injective (by ext x; simp)

end IsEmpty

section Unique

variable [Unique ι]

/-- The raising operator `n + 1 ↦ n` on the natural numbers, undefined at `0`. -/
private def natPred : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

private theorem natPred_eq_some_iff {m n : ℕ} : natPred m = some n ↔ m = n + 1 := by
  cases m <;> simp [natPred]

private theorem exists_iterate_natPred_eq_none (n : ℕ) :
    ∃ k, Option.iterate natPred k n = none :=
  Option.exists_iterate_eq_none_of_lt (r := id)
    (fun h => by rw [natPred_eq_some_iff] at h; simp [h]) n

/-- The upper seminormal crystal on the natural numbers over a Cartan datum with one simple root:
`n` has weight `-n α`, and the lowering operator is `n ↦ n + 1`. -/
noncomputable def nat : KashiwaraCrystal D ℕ :=
  ofNilpotent (fun n => -(n • D.root default)) (fun _ => natPred) (fun _ n => some (n + 1))
    (fun _ _ _ => by rw [natPred_eq_some_iff, Option.some_inj, eq_comm])
    (fun i m n h => by
      rw [natPred_eq_some_iff] at h
      rw [h, Subsingleton.elim i default, add_smul, one_smul]
      abel)
    fun _ => exists_iterate_natPred_eq_none

variable (i : ι) (n : ℕ)

@[simp] theorem nat_wt : (nat D).wt n = -(n • D.root default) := by simp [nat]

@[simp] theorem nat_e_zero : (nat D).e i 0 = none := by simp [nat, natPred]

@[simp] theorem nat_e_succ : (nat D).e i (n + 1) = some n := by simp [nat, natPred]

@[simp] theorem nat_f : (nat D).f i n = some (n + 1) := by simp [nat]

@[simp] theorem nat_ε : (nat D).ε i n = ((n : ℤ) : WithBot ℤ) := by
  rw [nat, ofNilpotent_ε, ← Option.eq_iterateLength _ (s := id)]
  · rfl
  · intro m hm
    cases m with
    | zero => rfl
    | succ m => simp [natPred] at hm
  · intro m k h
    exact (natPred_eq_some_iff.1 h).symm

@[simp] theorem nat_φ : (nat D).φ i n = ((-n : ℤ) : WithBot ℤ) := by
  rw [φ_eq_ε_add, nat_ε, nat_wt, Subsingleton.elim i default, map_neg, map_nsmul,
    LinearMap.neg_apply, LinearMap.smul_apply, D.pairing_root_coroot_self, ← WithBot.coe_add]
  congr 1
  simp only [nsmul_eq_mul]
  ring

theorem isUpperSeminormal_nat : (nat D).IsUpperSeminormal :=
  isUpperSeminormal_ofNilpotent ..

/-- The crystal on the natural numbers is not seminormal. -/
theorem not_isSeminormal_nat : ¬(nat D).IsSeminormal :=
  not_isSeminormal_of_f_ne_none (i := default) (by simp)

/-- The element `0` is the only one with `ε = 0`. -/
theorem nat_ε_eq_zero_iff : (nat D).ε i n = 0 ↔ n = 0 := by
  rw [nat_ε]
  norm_cast

end Unique

end KashiwaraCrystal

end TauCeti
