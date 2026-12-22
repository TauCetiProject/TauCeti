/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
-- The finite certificates evaluate the coroot tables.
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.Basic
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Basic
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic

/-!
# The minuscule fundamental weights

A fundamental weight `ωₖ` of a root system is **minuscule** if it pairs with every coroot to `-1`,
`0` or `1`, that is, if the coefficient of `αₖ^∨` in every coroot is `-1`, `0` or `1`. This file
determines the minuscule fundamental weights of every Dynkin type. In the Bourbaki numbering
`1, …, n` they are

* every `ωₖ` in type `Aₙ`,
* `ωₙ` in type `Bₙ`, the weight of the spin representation,
* `ω₁` in type `Cₙ`, the weight of the vector representation,
* `ω₁`, `ωₙ₋₁` and `ωₙ` in type `Dₙ`,
* `ω₁` and `ω₆` in type `E₆`, and `ω₇` in type `E₇`,

and there are none in types `E₈`, `F₄` and `G₂`. The nodes are those of
`TauCeti.DynkinType.cartanMatrix`, numbered from `0`; the numbering of Mathlib's `CartanMatrix.D n`
is the reverse of Bourbaki's.

## Main definitions

* `TauCeti.DynkinType.IsMinuscule`: the nodes whose fundamental weight is minuscule, by type.

## Main results

* `TauCeti.DynkinType.isMinuscule_iff`: `t.IsMinuscule k` holds exactly when the fundamental
  weight `ωₖ` of the simply connected root datum of type `t` is minuscule.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plates I–IX, and Chapters 7–9, Ch. VIII,
  §7, no. 3.
-/

public section

namespace TauCeti.DynkinType

/-- The **nodes of a Dynkin type whose fundamental weight is minuscule**, in the numbering of
`TauCeti.DynkinType.cartanMatrix`: see `TauCeti.DynkinType.isMinuscule_iff`. -/
def IsMinuscule : (t : DynkinType) → Fin t.rank → Prop
  | .A _, _ => True
  | .B n, k => (k : ℕ) + 1 = n
  | .C _, k => (k : ℕ) = 0
  | .D n, k => (k : ℕ) ≤ 1 ∨ (k : ℕ) + 1 = n
  | .E6, k => (k : ℕ) = 0 ∨ (k : ℕ) = 5
  | .E7, k => (k : ℕ) = 6
  | .E8, _ | .F4, _ | .G2, _ => False

instance (t : DynkinType) (k : Fin t.rank) : Decidable (t.IsMinuscule k) :=
  match t with
  | .A _ => inferInstanceAs (Decidable True)
  | .B n => inferInstanceAs (Decidable ((k : ℕ) + 1 = n))
  | .C _ => inferInstanceAs (Decidable ((k : ℕ) = 0))
  | .D n => inferInstanceAs (Decidable ((k : ℕ) ≤ 1 ∨ (k : ℕ) + 1 = n))
  | .E6 => inferInstanceAs (Decidable ((k : ℕ) = 0 ∨ (k : ℕ) = 5))
  | .E7 => inferInstanceAs (Decidable ((k : ℕ) = 6))
  | .E8 | .F4 | .G2 => inferInstanceAs (Decidable False)

@[simp] theorem isMinuscule_A {n : ℕ} (k : Fin n) : (A n).IsMinuscule k := trivial

@[simp] theorem isMinuscule_B_iff {n : ℕ} {k : Fin n} :
    (B n).IsMinuscule k ↔ (k : ℕ) + 1 = n := Iff.rfl

@[simp] theorem isMinuscule_C_iff {n : ℕ} {k : Fin n} :
    (C n).IsMinuscule k ↔ (k : ℕ) = 0 := Iff.rfl

@[simp] theorem isMinuscule_D_iff {n : ℕ} {k : Fin n} :
    (D n).IsMinuscule k ↔ (k : ℕ) ≤ 1 ∨ (k : ℕ) + 1 = n := Iff.rfl

@[simp] theorem isMinuscule_E6_iff {k : Fin 6} : E6.IsMinuscule k ↔ (k : ℕ) = 0 ∨ (k : ℕ) = 5 :=
  Iff.rfl

@[simp] theorem isMinuscule_E7_iff {k : Fin 7} : E7.IsMinuscule k ↔ (k : ℕ) = 6 := Iff.rfl

@[simp] theorem not_isMinuscule_E8 (k : Fin 8) : ¬ E8.IsMinuscule k := id

@[simp] theorem not_isMinuscule_F4 (k : Fin 4) : ¬ F4.IsMinuscule k := id

@[simp] theorem not_isMinuscule_G2 (k : Fin 2) : ¬ G2.IsMinuscule k := id

/-! ### The coroot coordinates, type by type -/

private theorem abs_coroot_A_le_one {n : ℕ} (j : Fin (n * (n + 1))) (k : Fin n) :
    |(typeASimplyConnectedRootDatum n).coroot j k| ≤ 1 := by
  obtain ⟨p, rfl⟩ := (typeAIndexEquiv n).surjective j
  rw [coroot_typeAIndexEquiv]
  split_ifs <;> simp

open TypeB in
private theorem forall_abs_coroot_B_iff {n : ℕ} (k : Fin n) :
    (∀ j, |(typeBSimplyConnectedRootDatum n).coroot j k| ≤ 1) ↔ (k : ℕ) + 1 = n := by
  constructor
  · -- the coroot `2e₀` of the short root `e₀` has coordinate `2` before the last node
    intro h
    by_contra hk
    let u : Fin (2 * n) := ⟨0, by omega⟩
    obtain ⟨j, hj⟩ := mem_range_coroot_typeBSimplyConnectedRootDatum_iff.mpr
      ⟨u, u, (isPair_iff u u).mpr (Or.inl rfl), rfl⟩
    have hj' := h j
    have hu : axis u = 0 ∧ sgn u = 1 := by simp [axis_def, sgn_def, u, k.pos]
    rw [hj, corootOfPair_apply, ite_eq_right hk, hu.1, hu.2] at hj'
    norm_num at hj'
  · intro hk j
    obtain ⟨u, v, -, hj⟩ := mem_range_coroot_typeBSimplyConnectedRootDatum_iff.mp ⟨j, rfl⟩
    rw [hj, corootOfPair_apply, ite_eq_left hk]
    split_ifs
    · rcases sgn_eq_one_or_neg_one u with hs | hs <;> simp [hs]
    · simp

open TypeC in
private theorem forall_abs_coroot_C_iff {n : ℕ} (k : Fin n) :
    (∀ j, |(typeCSimplyConnectedRootDatum n).coroot j k| ≤ 1) ↔ (k : ℕ) = 0 := by
  constructor
  · -- the coroot `e₀ + e₁` has coordinate `2` after the first node
    intro h
    by_contra hk
    have := k.isLt
    have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
    have hj := h (typeCIndexEquiv n (⟨1, by omega⟩, ⟨0, by omega⟩, false))
    rw [coroot_typeCIndexEquiv_of_gt h01] at hj
    simp only [signedCoweight_false, Pi.add_apply, coweight_apply] at hj
    rw [ite_eq_left (by omega), ite_eq_left (by omega)] at hj
    norm_num at hj
  · intro hk j
    obtain ⟨⟨a, c, s⟩, rfl⟩ := (typeCIndexEquiv n).surjective j
    rcases lt_trichotomy a c with hac | rfl | hac
    · rw [coroot_typeCIndexEquiv_of_lt hac]
      cases s <;> simp only [signedCoweight_false, signedCoweight_true, Pi.sub_apply, Pi.neg_apply,
        coweight_apply] <;> split_ifs <;> norm_num
    · rw [coroot_typeCIndexEquiv_diag]
      cases s <;> simp only [signedCoweight_false, signedCoweight_true, Pi.neg_apply,
        coweight_apply] <;> split_ifs <;> norm_num
    · rw [coroot_typeCIndexEquiv_of_gt hac]
      have ha : ¬ (a : ℕ) ≤ k := by have := Fin.lt_def.mp hac; omega
      cases s <;> simp only [signedCoweight_false, signedCoweight_true, Pi.add_apply, Pi.neg_apply,
        coweight_apply, ite_eq_right ha] <;> split_ifs <;> norm_num

private theorem forall_abs_coroot_D_iff {n : ℕ} (hn : 4 ≤ n) (k : Fin n) :
    (∀ j, |(typeDSimplyConnectedRootDatum n hn).coroot j k| ≤ 1) ↔
      (k : ℕ) ≤ 1 ∨ (k : ℕ) + 1 = n := by
  have hrev : (k.rev : ℕ) = n - (k + 1) := Fin.val_rev k
  have := k.isLt
  constructor
  · -- the coroot `e₀ + e₁` has coordinate `2` at the inner nodes
    intro h
    by_contra! hk
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hj := h ((typeDRootEquiv n hn).symm (typeDRootAdd h01))
    rw [coroot_typeDSimplyConnectedRootDatum, typeDSimpleRootCoordinates_apply,
      Equiv.apply_symm_apply, coe_typeDRootAdd,
      typeDBourbakiSimpleRootCoordinates_of_add_two_lt _ _ (by omega)] at hj
    have h1 : 1 ≤ (k.rev : ℕ) := by omega
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_Iic,
      Fin.le_def, zero_le, h1, ite_true] at hj
    norm_num at hj
  · intro hk j
    obtain ⟨a, c, hac, hx⟩ :=
      TypeDRoot.exists_eq_single_sub_or_add_or_neg_add (typeDRootEquiv n hn j)
    have hac' : (a : ℕ) ≠ c := Fin.val_ne_of_ne hac
    have hv := even_sum_typeDRoot (typeDRootEquiv n hn j)
    rw [coroot_typeDSimplyConnectedRootDatum, typeDSimpleRootCoordinates_apply, abs_le]
    rcases (by omega : (k.rev : ℕ) = 0 ∨ (k.rev : ℕ) + 2 = n ∨ (k.rev : ℕ) + 1 = n) with
      h0 | h2 | h1
    · -- Bourbaki's node `1`: the coordinate is the first entry of the root
      have hI : Finset.Iic k.rev = {k.rev} := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        omega
      rw [typeDBourbakiSimpleRootCoordinates_of_add_two_lt _ _ (by omega), hI,
        Finset.sum_singleton]
      rcases hx with hx | hx | hx <;> rw [hx] <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.single_apply, Fin.ext_iff] <;>
        split_ifs <;> omega
    · -- Bourbaki's node `n - 1`: half the sum of the entries, minus the last entry
      have h := two_mul_typeDBourbakiSimpleRootCoordinates_of_add_two_eq (by omega) hv h2
      rcases hx with hx | hx | hx <;> rw [hx] at h ⊢ <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_pi_single', Finset.mem_univ,
          ite_true] at h <;>
        simp only [Pi.single_apply, Fin.ext_iff] at h <;>
        split_ifs at h <;> omega
    · -- Bourbaki's node `n`: half the sum of the entries
      have h := two_mul_typeDBourbakiSimpleRootCoordinates_of_add_one_eq (by omega) hv h1
      rcases hx with hx | hx | hx <;> rw [hx] at h ⊢ <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_pi_single', Finset.mem_univ,
          ite_true] at h <;>
        omega

private theorem forall_abs_coroot_E6_iff (k : Fin 6) :
    (∀ j, |e6Coroot j k| ≤ 1) ↔ (k : ℕ) = 0 ∨ (k : ℕ) = 5 := by
  revert k; decide +kernel

private theorem forall_abs_coroot_E7_iff (k : Fin 7) :
    (∀ j, |e7Coroot j k| ≤ 1) ↔ (k : ℕ) = 6 := by
  revert k; decide +kernel

private theorem not_forall_abs_coroot_E8 (k : Fin 8) : ¬ ∀ j, |e8Coroot j k| ≤ 1 := by
  intro h
  have h' := h 119
  rw [e8Coroot_apply_last_positive] at h'
  clear h
  revert h' k
  decide

private theorem not_forall_abs_coroot_F4 (k : Fin 4) : ¬ ∀ j, |f4Coroot j k| ≤ 1 := by
  revert k; decide +kernel

private theorem not_forall_abs_coroot_G2 (k : Fin 2) : ¬ ∀ j, |g2Coroot j k| ≤ 1 := by
  revert k; decide +kernel

/-! ### The classification -/

/-- `t.IsMinuscule k` holds exactly when the `k`-th coordinate in the simple coroots of every coroot
of type `t` is `-1`, `0` or `1`. -/
theorem isMinuscule_iff_forall_abs_coroot_le_one {t : DynkinType} (ht : t.Valid) {k : Fin t.rank} :
    t.IsMinuscule k ↔ ∀ j, |(t.simplyConnectedRootDatum ht).coroot j k| ≤ 1 := by
  cases t with
  | A n =>
    rw [simplyConnectedRootDatum_A]
    exact iff_of_true (isMinuscule_A k) fun j ↦ abs_coroot_A_le_one j k
  | B n =>
    rw [simplyConnectedRootDatum_B]
    exact isMinuscule_B_iff.trans (forall_abs_coroot_B_iff k).symm
  | C n =>
    rw [simplyConnectedRootDatum_C]
    exact isMinuscule_C_iff.trans (forall_abs_coroot_C_iff k).symm
  | D n =>
    rw [simplyConnectedRootDatum_D]
    exact isMinuscule_D_iff.trans (forall_abs_coroot_D_iff (valid_D.mp ht) k).symm
  | E6 =>
    simp only [simplyConnectedRootDatum_E6, e6SimplyConnectedRootDatum_coroot]
    exact isMinuscule_E6_iff.trans (forall_abs_coroot_E6_iff k).symm
  | E7 =>
    simp only [simplyConnectedRootDatum_E7, e7SimplyConnectedRootDatum_coroot]
    exact isMinuscule_E7_iff.trans (forall_abs_coroot_E7_iff k).symm
  | E8 =>
    simp only [simplyConnectedRootDatum_E8, e8SimplyConnectedRootDatum_coroot]
    exact iff_of_false (not_isMinuscule_E8 k) (not_forall_abs_coroot_E8 k)
  | F4 =>
    simp only [simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_coroot]
    exact iff_of_false (not_isMinuscule_F4 k) (not_forall_abs_coroot_F4 k)
  | G2 =>
    simp only [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_coroot]
    exact iff_of_false (not_isMinuscule_G2 k) (not_forall_abs_coroot_G2 k)

/-- **The minuscule fundamental weights**: `t.IsMinuscule k` holds exactly when the fundamental
weight `ωₖ` pairs with every coroot to `-1`, `0` or `1`. -/
theorem isMinuscule_iff {t : DynkinType} (ht : t.Valid) {k : Fin t.rank} :
    t.IsMinuscule k ↔
      ∀ j, |(t.simplyConnectedRootDatum ht).coroot' j (Pi.single k 1)| ≤ 1 := by
  simp only [isMinuscule_iff_forall_abs_coroot_le_one ht, coroot'_simplyConnectedRootDatum_apply,
    single_dotProduct, one_mul]

end TauCeti.DynkinType
