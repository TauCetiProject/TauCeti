/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

/-!
# Parahoric and Iwahori column-lifting lemmas for `GL_n`

This file collects matrix-subgroup lemmas for the Iwahori subgroup `iwahori n A` and the parahoric
subgroup `P_m := parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) I` of `GL_n`, together with
its refinement `P'_m` where row `m` also lies in `I` off the diagonal.

## Main results

* `TauCeti.permutationGL_swap_mem_parahoricSubgroup_min`: for `m ≤ j`, the transposition matrix
  `permutationGL (Equiv.swap m j)` lies in `P_m`.
* `TauCeti.parahoricSubgroup_update_bot_le_min`: `P'_m ≤ P_m`.
* `TauCeti.parahoricSubgroupMinCol`: the subgroup of `P_m` whose column `m` lies in `I` off
  the diagonal.
* `TauCeti.mem_parahoricSubgroup_min_of_pred`: if `m₀` bounds every index strictly below `m` and
  `p ∈ P_{m₀}` has column `m₀` in `I` strictly below the diagonal, then `p ∈ P_m`.
* `TauCeti.exists_mem_iwahori_mul_swap_residue_col_eq`: lifting a residue-field column with last
  nonzero entry at `j` to column `m` of `u * permutationGL (Equiv.swap m j)` with `u ∈ Iw`.
* `TauCeti.not_exists_mem_parahoricSubgroup_min_residue_col_eq_of_vanish`: a residue-field column
  vanishing on `{r | m ≤ r}` cannot be column `m` modulo `𝔪` of any element of `P_m`.

## References

* Adapted from `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized to
  any commutative ring and ideal (or commutative local ring) and any finite linearly ordered index
  type.
-/

public section

open Finset Matrix

namespace TauCeti

/-- For `m ≤ j`, the transposition matrix `permutationGL (Equiv.swap m j)` lies in the parahoric
subgroup `parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) I`. -/
theorem permutationGL_swap_mem_parahoricSubgroup_min {R n : Type*} [CommRing R] [Fintype n]
    [LinearOrder n] (I : Ideal R) {m j : n} (hmj : m ≤ j) :
    permutationGL (k := R) (Equiv.swap m j) ∈
      parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I := by
  rw [mem_parahoricSubgroup]
  intro a b hab
  have hba : min b m < min a m := OrderDual.ofDual_lt_ofDual.mp hab
  have hbm : b < m := by grind
  have hne : Equiv.swap m j a ≠ b := by
    intro h
    have heq : a = Equiv.swap m j b := by rw [← h, Equiv.swap_apply_self]
    rw [Equiv.swap_apply_of_ne_of_ne hbm.ne (lt_of_lt_of_le hbm hmj).ne] at heq
    grind
  simp [permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hne]

/-- Lowering the weight of `m` to `⊥` refines the parahoric subgroup
`parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) I`. -/
theorem parahoricSubgroup_update_bot_le_min {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n]
    (I : Ideal R) (m : n) :
    parahoricSubgroup
        (Function.update (fun i : n ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥) I ≤
      parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I := by
  refine parahoricSubgroup_le_of_lt_imp_lt (fun a b hab ↦ ?_) I
  have hba : min b m < min a m := OrderDual.ofDual_lt_ofDual.mp hab
  have hbm : b ≠ m := by grind
  by_cases ham : a = m
  · subst ham
    simp only [Function.update_self, Function.update_of_ne hbm, WithBot.bot_lt_coe]
  · simp only [Function.update_of_ne ham, Function.update_of_ne hbm, WithBot.coe_lt_coe]
    exact hab

/-- The subgroup of `parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) I` consisting of
matrices whose column `m` lies in `I` off the diagonal. -/
def parahoricSubgroupMinCol {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n]
    (I : Ideal R) (m : n) : Subgroup (GL n R) :=
  parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I ⊓
    parahoricSubgroup (fun i : n ↦ decide (i = m)) I

/-- Membership in `parahoricSubgroupMinCol I m`. -/
@[simp]
theorem mem_parahoricSubgroupMinCol {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n]
    (I : Ideal R) (m : n) (p : GL n R) :
    p ∈ parahoricSubgroupMinCol I m ↔
      p ∈ parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I ∧
        ∀ r ≠ m, (p : Matrix n n R) r m ∈ I := by
  rw [parahoricSubgroupMinCol, Subgroup.mem_inf]
  refine and_congr_right fun _ ↦ ?_
  rw [mem_parahoricSubgroup]
  refine ⟨fun h r hr ↦ h r m (by simp [hr]), fun h a b hab ↦ ?_⟩
  simp only [Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq] at hab
  rcases hab with ⟨ha, rfl⟩
  exact h a ha

/-- If `m₀` is an upper bound for all indices strictly below `m`, then an element of `P_{m₀}` whose
column `m₀` lies in `I` strictly below the diagonal belongs to `P_m`. -/
theorem mem_parahoricSubgroup_min_of_pred {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n]
    (I : Ideal R) {m₀ m : n} (hpred : ∀ b : n, b < m → b ≤ m₀) {p : GL n R}
    (hp : p ∈ parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m₀)) I)
    (hp_col : ∀ r : n, m₀ < r → (p : Matrix n n R) r m₀ ∈ I) :
    p ∈ parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I := by
  refine (mem_parahoricSubgroup _ _).mpr fun a b hab ↦ ?_
  have hba : min b m < min a m := OrderDual.ofDual_lt_ofDual.mp hab
  have hbm : b < m := by simp only [lt_min_iff, min_lt_iff] at hba; grind
  have hba' : b < a := by simp only [lt_min_iff, min_lt_iff] at hba; grind
  rcases (hpred b hbm).eq_or_lt with rfl | hlt
  · exact hp_col a hba'
  · exact (mem_parahoricSubgroup _ _).mp hp a b
      (OrderDual.toDual_lt_toDual.mpr (by simp only [lt_min_iff, min_lt_iff]; grind))

/-- A residue-field column `c : n → ResidueField A` with last nonzero entry at `j` lifts to
column `m` of `u * permutationGL (Equiv.swap m j)` for some `u ∈ iwahori n A`. -/
theorem exists_mem_iwahori_mul_swap_residue_col_eq {A n : Type*} [CommRing A] [IsLocalRing A]
    [Fintype n] [LinearOrder n] {c : n → IsLocalRing.ResidueField A} {m j : n} (hcj : c j ≠ 0)
    (hbelow : ∀ r > j, c r = 0) :
    ∃ u ∈ iwahori n A,
      (GeneralLinearGroup.map (IsLocalRing.residue A)
        (u * permutationGL (Equiv.swap m j))).val.col m = c := by
  obtain ⟨c', rfl⟩ : ∃ c' : n → A, IsLocalRing.residue A ∘ c' = c :=
    (IsLocalRing.residue_surjective (R := A)).comp_left c
  have hunit : IsUnit (c' j) :=
    IsLocalRing.notMem_maximalIdeal.mp fun h ↦ hcj ((IsLocalRing.residue_eq_zero_iff _).mpr h)
  have hmem : ∀ r > j, c' r ∈ IsLocalRing.maximalIdeal A := fun r hr ↦
    (IsLocalRing.residue_eq_zero_iff _).mp (hbelow r hr)
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_upperTriangularCongruenceSubgroup_updateCol_one hunit hmem
  refine ⟨u, hu, ?_⟩
  ext r
  rw [Matrix.col_apply, GeneralLinearGroup.map_apply, coe_mul_permutationGL_apply, hu_eq]
  simp

/-- A residue-field column vanishing at all indices `r ≥ m` cannot occur as column `m` modulo the
maximal ideal of any element of `parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) 𝔪`. -/
theorem not_exists_mem_parahoricSubgroup_min_residue_col_eq_of_vanish {A n : Type*} [CommRing A]
    [IsLocalRing A] [Fintype n] [LinearOrder n] {m : n} {c : n → IsLocalRing.ResidueField A}
    (hvan : ∀ r ≥ m, c r = 0) :
    ¬∃ p ∈ parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) (IsLocalRing.maximalIdeal A),
      (GeneralLinearGroup.map (IsLocalRing.residue A) p).val.col m = c := by
  rintro ⟨p, hp, rfl⟩
  let g : GL n (IsLocalRing.ResidueField A) := GeneralLinearGroup.map (IsLocalRing.residue A) p
  have hsum : ∑ r : n, g⁻¹.val m r * g.val r m = 1 := by
    rw [← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply_eq]
  have hzero : ∑ r : n, g⁻¹.val m r * g.val r m = 0 := sum_eq_zero fun r _ ↦ by
    by_cases hr : m ≤ r
    · have hcr : g.val r m = 0 := by
        simpa [g, Matrix.col_apply] using hvan r hr
      rw [hcr, mul_zero]
    · have hlt : r < m := lt_of_not_ge hr
      have hmem : (p⁻¹.val : Matrix n n A) m r ∈ IsLocalRing.maximalIdeal A :=
        (mem_parahoricSubgroup _ _).mp (inv_mem hp) m r
          (OrderDual.toDual_lt_toDual.mpr (by simpa [min_eq_left hlt.le] using hlt))
      have h0 : g⁻¹.val m r = 0 := by
        simpa [g, ← map_inv, GeneralLinearGroup.map_apply] using
          (IsLocalRing.residue_eq_zero_iff _).mpr hmem
      rw [h0, zero_mul]
  exact zero_ne_one (hzero.symm.trans hsum)

end TauCeti
