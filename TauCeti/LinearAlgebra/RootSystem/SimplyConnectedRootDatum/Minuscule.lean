/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Minuscule
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.Bounds
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Positive
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.HighestRoot
-- The finite certificate evaluates the coroot table.
import all TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic

/-!
# The minuscule fundamental weights

A fundamental weight `ωₖ` of a root system is **minuscule** if it pairs with every coroot to `-1`,
`0` or `1`, that is, if the coefficient of `αₖ^∨` in every coroot is `-1`, `0` or `1`. This file
shows that the minuscule fundamental weights of every Dynkin type are those of the nodes listed in
`TauCeti.DynkinType.IsMinuscule`.

## Main results

* `TauCeti.DynkinType.isMinuscule_iff`: `t.IsMinuscule k` holds exactly when the fundamental
  weight `ωₖ` of the simply connected root datum of type `t` is minuscule.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plates I–IX, and Chapters 7–9, Ch. VIII,
  §7, no. 3.
-/

public section

namespace TauCeti.DynkinType

/-! ### The coroot coordinates, type by type -/

/-- An upper bound for a coordinate of all coroots is a bound for its absolute value, since the
negative of a coroot is a coroot. -/
private theorem abs_coroot_le {ι M : Type*} [AddCommGroup M] {n : ℕ}
    (P : RootPairing ι ℤ M (Fin n → ℤ)) {k : Fin n} {c : ℤ} (h : ∀ j, P.coroot j k ≤ c) (j : ι) :
    |P.coroot j k| ≤ c := by
  obtain ⟨j', hj'⟩ := P.neg_coroot_mem j
  have h' := h j'
  rw [hj', Pi.neg_apply] at h'
  exact abs_le.mpr ⟨neg_le.mp h', h j⟩

/-- If the coroot at `j₀` has the largest `k`-th coordinate, it decides whether the bound holds. -/
private theorem forall_abs_coroot_le_one_iff {ι M : Type*} [AddCommGroup M] {n : ℕ}
    (P : RootPairing ι ℤ M (Fin n → ℤ)) {k : Fin n} {j₀ : ι}
    (h₀ : ∀ j, P.coroot j k ≤ P.coroot j₀ k) :
    (∀ j, |P.coroot j k| ≤ 1) ↔ P.coroot j₀ k ≤ 1 :=
  ⟨fun h ↦ (le_abs_self _).trans (h j₀), fun h ↦ abs_coroot_le P fun j ↦ (h₀ j).trans h⟩

private theorem abs_coroot_A_le_one {n : ℕ} (j : Fin (n * (n + 1))) (k : Fin n) :
    |(typeASimplyConnectedRootDatum n).coroot j k| ≤ 1 :=
  abs_coroot_le _ (fun j ↦ by
    simpa using rootCoefficients_typeA_le_one j ⟨typeASimpleIndex n k, by simp⟩) j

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
  · -- twice the coordinate is the pairing with the long root `2e₀`
    intro hk j
    have h := abs_pairing_typeCSimplyConnectedRootDatum_le_two (typeCIndexEquiv n (k, k, false)) j
    have hw : weight n k = Pi.single k 1 := by
      ext i
      simp [weight_apply, Pi.single_apply, Fin.ext_iff, hk, eq_comm]
    rw [← RootPairing.root_coroot_eq_pairing, root_typeCIndexEquiv_of_not_lt (lt_irrefl k),
      signedWeight_false, hw, toLinearMap_typeCSimplyConnectedRootDatum, add_dotProduct,
      single_one_dotProduct, abs_le] at h
    exact abs_le.mpr ⟨by omega, by omega⟩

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
    rw [coroot_typeDSimplyConnectedRootDatum, typeDSimpleRootCoordinates_apply]
    generalize typeDRootEquiv n hn j = x
    have hv := even_sum_typeDRoot x
    rcases (by omega : (k.rev : ℕ) = 0 ∨ (k.rev : ℕ) + 2 = n ∨ (k.rev : ℕ) + 1 = n) with
      h0 | h2 | h1
    · -- Bourbaki's node `1`: the coordinate is the first entry of the root
      have hI : Finset.Iic k.rev = {k.rev} := by
        ext i
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
        omega
      rw [typeDBourbakiSimpleRootCoordinates_of_add_two_lt _ _ (by omega), hI,
        Finset.sum_singleton]
      exact x.abs_apply_le_one _
    · -- Bourbaki's node `n - 1`: half the sum of the entries, minus the last entry
      have h := two_mul_typeDBourbakiSimpleRootCoordinates_of_add_two_eq (by omega) hv h2
      have h' := x.abs_sum_sub_two_mul_le_two ⟨n - 1, by omega⟩
      rw [abs_le] at h' ⊢
      omega
    · -- Bourbaki's node `n`: half the sum of the entries
      have h := two_mul_typeDBourbakiSimpleRootCoordinates_of_add_one_eq (by omega) hv h1
      have h' := x.abs_sum_le_two
      rw [abs_le] at h' ⊢
      omega

private theorem forall_abs_coroot_E6_iff (k : Fin 6) :
    (∀ j, |e6SimplyConnectedRootDatum.coroot j k| ≤ 1) ↔ (k : ℕ) = 0 ∨ (k : ℕ) = 5 := by
  rw [forall_abs_coroot_le_one_iff _ (j₀ := 35) fun j ↦ by simpa using e6Coroot_le_apply_35 j k,
    e6SimplyConnectedRootDatum_coroot, e6Coroot_apply_35]
  revert k; decide

private theorem forall_abs_coroot_E7_iff (k : Fin 7) :
    (∀ j, |e7SimplyConnectedRootDatum.coroot j k| ≤ 1) ↔ (k : ℕ) = 6 := by
  rw [forall_abs_coroot_le_one_iff _ (j₀ := 62) fun j ↦ by simpa using e7Coroot_le_apply_62 j k,
    e7SimplyConnectedRootDatum_coroot, e7Coroot_apply_62]
  revert k; decide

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
    rw [simplyConnectedRootDatum_E6]
    exact isMinuscule_E6_iff.trans (forall_abs_coroot_E6_iff k).symm
  | E7 =>
    rw [simplyConnectedRootDatum_E7]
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
