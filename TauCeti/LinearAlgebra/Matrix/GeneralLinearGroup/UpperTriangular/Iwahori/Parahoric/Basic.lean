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

/-- If `M * N = 1` and all off-diagonal entries of column `m` of `N` lie in an ideal `I`, then all
off-diagonal entries of column `m` of `M` also lie in `I`. -/
theorem mem_ideal_of_mul_eq_one_of_col_mem {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {I : Ideal R} {M N : Matrix n n R} (hmul : M * N = 1) {m : n}
    (hN : ∀ r ≠ m, N r m ∈ I) {r : n} (hr : r ≠ m) : M r m ∈ I := by
  have hsum (i : n) : ∑ k ∈ univ.erase m, M i k * N k m ∈ I :=
    I.sum_mem fun k hk ↦ I.mul_mem_left _ (hN k (ne_of_mem_erase hk))
  have hrow (i : n) :
      M i m * N m m + ∑ k ∈ univ.erase m, M i k * N k m = (1 : Matrix n n R) i m := by
    rw [add_sum_erase _ (fun k ↦ M i k * N k m) (mem_univ m)]
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul i) m
  have h1 : M m m * N m m + ∑ k ∈ univ.erase m, M m k * N k m = 1 := by
    simpa using hrow m
  have hpm : M r m * N m m ∈ I := by
    have h0 : M r m * N m m + ∑ k ∈ univ.erase m, M r k * N k m = 0 := by
      simpa [Matrix.one_apply_ne hr] using hrow r
    rw [eq_neg_of_add_eq_zero_left h0]
    exact I.neg_mem (hsum r)
  have heq : M r m = M m m * (M r m * N m m) + M r m * ∑ k ∈ univ.erase m, M m k * N k m := by
    grind
  rw [heq]
  exact I.add_mem (I.mul_mem_left _ hpm) (I.mul_mem_left _ (hsum m))

/-- The subgroup of `parahoricSubgroup (fun i ↦ OrderDual.toDual (min i m)) I` consisting of
matrices whose column `m` lies in `I` off the diagonal. -/
def parahoricSubgroupMinCol {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n]
    (I : Ideal R) (m : n) : Subgroup (GL n R) where
  carrier := { p | p ∈ parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I ∧
    ∀ r ≠ m, (p : Matrix n n R) r m ∈ I }
  mul_mem' {p q} hp hq := ⟨mul_mem hp.1 hq.1, fun r hr ↦ by
    rw [Units.val_mul, Matrix.mul_apply]
    refine I.sum_mem fun k _ ↦ ?_
    by_cases hkm : k = m
    · subst hkm; exact I.mul_mem_right _ (hp.2 r hr)
    · exact I.mul_mem_left _ (hq.2 k hkm)⟩
  one_mem' := ⟨one_mem _, fun r hr ↦ by simp [Matrix.one_apply_ne hr]⟩
  inv_mem' {p} hp := ⟨inv_mem hp.1, fun _ hr ↦
    mem_ideal_of_mul_eq_one_of_col_mem (Units.inv_mul p) hp.2 hr⟩

/-- Membership in `parahoricSubgroupMinCol I m`. -/
@[simp]
theorem mem_parahoricSubgroupMinCol {R n : Type*} [CommRing R] [Fintype n] [LinearOrder n]
    (I : Ideal R) (m : n) (p : GL n R) :
    p ∈ parahoricSubgroupMinCol I m ↔
      p ∈ parahoricSubgroup (fun i : n ↦ OrderDual.toDual (min i m)) I ∧
        ∀ r ≠ m, (p : Matrix n n R) r m ∈ I :=
  Iff.rfl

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
