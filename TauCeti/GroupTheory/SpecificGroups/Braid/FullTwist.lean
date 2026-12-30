/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Braid.TailSubgroup
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.SpecificGroups.Braid.Squares
import TauCeti.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.List.OfFn

/-!
# Full twists and the sphere relation

Write δ for the ascending product of all elementary braids. The full twist δⁿ factors as
the first strand going around the others, followed algebraically by a full twist on the
remaining strands. Thus killing both full twists imposes exactly the two extra relations
in the presentation of the mapping class group of the marked sphere (Magnus, 1934,
Über Automorphismen von Fundamentalgruppen berandeter Flächen).

* `fullTwist_eq_sphereRelator_mul` gives the factorization in the braid group.
* `normalClosure_fullTwist_sphereRelator` identifies the two sets of defining relations
  at the level of normal subgroups.
* `fullTwist_mem_center` gives centrality directly from the braid relations.
* `orderOf_mk_prodSigmaIco_zero` computes the order of the rotation in the quotient.
* `normalClosure_fullTwist_sphereRelator_three` identifies the kernel on three strands.
-/

public section

namespace TauCeti.BraidGroup

variable {n : ℕ}

/-- The full twist on all strands, the Garside square. -/
def fullTwist (n : ℕ) : BraidGroup n := prodSigmaIco 0 (n - 1) ^ n

/-- The full twist as a power of the ascending product. -/
theorem fullTwist_def (n : ℕ) :
    fullTwist n = prodSigmaIco 0 (n - 1) ^ n := (rfl)

/-- The sphere relator, the positive braid going through the generators in increasing
and then decreasing order, including the last crossing twice. -/
def sphereRelator (n : ℕ) : BraidGroup n :=
  prodSigmaIco 0 (n - 1) * ((List.finRange (n - 1)).reverse.map sigma).prod

/-- The two passes through the elementary braids in the sphere relator. -/
theorem sphereRelator_def (n : ℕ) :
    sphereRelator n =
      prodSigmaIco 0 (n - 1) * ((List.finRange (n - 1)).reverse.map sigma).prod := (rfl)

-- In δᵏ, pull the first crossing of each copy to the left through all preceding copies.
private theorem pow_eq_reverse_mul_pow {k : ℕ} (hk : k ≤ n - 1) :
    prodSigmaIco (n := n) 0 (n - 1) ^ k =
      (List.ofFn fun i : Fin k ↦ sigma (n := n) (i.castLE hk)).reverse.prod *
        prodSigmaIco 1 (n - 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin (n - 1) := ⟨0, by omega⟩
    let j : Fin (n - 1) := ⟨k, hk⟩
    have first : prodSigmaIco 0 (n - 1) = sigma i * prodSigmaIco 1 (n - 1) :=
      (sigma_mul_prodSigmaIco i.isLt le_rfl).symm
    have move := prodSigmaIco_pow_mul_sigma (k := k) (i := i) (j := j)
      (by simp [i, j]) (Nat.zero_le _) j.isLt
    rw [pow_succ, List.ofFn_succ']
    simp only [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons]
    conv_lhs => rhs; rw [first]
    rw [← mul_assoc, move, ih (by omega), pow_succ]
    simp only [mul_assoc, Fin.castLE_castSucc, Fin.castLE_mk, Fin.last, j]

/-- The full twist is the sphere relator times the full twist on strands 1 through
`n - 1`. The latter is written in the ambient braid group. -/
theorem fullTwist_eq_sphereRelator_mul (n : ℕ) :
    fullTwist n = sphereRelator n * prodSigmaIco 1 (n - 1) ^ (n - 1) := by
  cases n with
  | zero => exact eq_one_of_le_one (by decide) _ |>.trans (eq_one_of_le_one (by decide) _).symm
  | succ m =>
    have h := pow_eq_reverse_mul_pow (n := m + 1) (k := m) le_rfl
    simp only [Nat.add_sub_cancel, List.ofFn_eq_map, Fin.castLE_refl] at h
    simp only [fullTwist_def, sphereRelator_def, Nat.add_sub_cancel, pow_succ' _ m, h,
      mul_assoc, List.map_reverse]
    -- The generator index in the list is Fin (m + 1 - 1), definitionally Fin m.
    rfl

/-- In a presentation killing the full twist, killing the sphere relator is equivalent
to killing the full twist on the remaining strands. -/
theorem normalClosure_fullTwist_sphereRelator (n : ℕ) :
    Subgroup.normalClosure {fullTwist n, sphereRelator n} =
      Subgroup.normalClosure {fullTwist n, prodSigmaIco 1 (n - 1) ^ (n - 1)} := by
  have same (H : Subgroup (BraidGroup n)) :
      {fullTwist n, sphereRelator n} ⊆ (H : Set _) ↔
        {fullTwist n, prodSigmaIco 1 (n - 1) ^ (n - 1)} ⊆ (H : Set _) := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    apply and_congr_right
    intro h
    rw [fullTwist_eq_sphereRelator_mul] at h
    exact ⟨fun hs ↦ (H.mul_mem_cancel_left hs).mp h, fun ht ↦ (H.mul_mem_cancel_right ht).mp h⟩
  exact le_antisymm
    (Subgroup.normalClosure_le_normal ((same _).mpr Subgroup.subset_normalClosure))
    (Subgroup.normalClosure_le_normal ((same _).mp Subgroup.subset_normalClosure))

-- Two more rotations carry the last crossing back to the first.
private theorem sq_mul_sigma_last (i j : Fin (n - 1)) (hi : i.val = 0)
    (hj : j.val + 1 = n - 1) :
    prodSigmaIco 0 (n - 1) ^ 2 * sigma j = sigma i * prodSigmaIco 0 (n - 1) ^ 2 := by
  let δ := prodSigmaIco (n := n) 0 (n - 1)
  have last : δ = prodSigmaIco 0 j.val * sigma j := by
    exact (congrArg (prodSigmaIco (n := n) 0) hj.symm).trans
      (prodSigmaIco_succ (Nat.zero_le _) j.isLt)
  have first : sigma i * prodSigmaIco 1 (n - 1) = δ := by
    simpa only [hi] using sigma_mul_prodSigmaIco i.isLt le_rfl
  have shift : δ * prodSigmaIco 0 j.val = prodSigmaIco 1 (n - 1) * δ := by
    simpa only [hj] using prodSigmaIco_mul_prodSigmaIco (Nat.zero_le 0) j.isLt le_rfl
  have split : δ ^ 2 = prodSigmaIco 1 (n - 1) * δ * sigma j := by
    rw [sq, ← shift, mul_assoc, ← last]
  calc
    δ ^ 2 * sigma j = δ * δ * sigma j := by rw [sq]
    _ = sigma i * (prodSigmaIco 1 (n - 1) * δ * sigma j) := by
      rw [← mul_assoc, ← mul_assoc, first]
    _ = sigma i * δ ^ 2 := by rw [← split]

/-- The full twist is central on any number of strands. -/
theorem fullTwist_mem_center (n : ℕ) : fullTwist n ∈ Subgroup.center (BraidGroup n) := by
  rw [← Subgroup.centralizer_eq_center_of_closure_eq_top closure_range_sigma,
    Subgroup.mem_centralizer_iff]
  rintro _ ⟨i, rfl⟩
  have hi := i.isLt
  let first : Fin (n - 1) := ⟨0, by omega⟩
  let last : Fin (n - 1) := ⟨n - 2, by omega⟩
  let δ := prodSigmaIco (n := n) 0 (n - 1)
  have up : SemiconjBy (δ ^ (last.val - i.val)) (sigma i) (sigma last) :=
    prodSigmaIco_pow_mul_sigma (by simp [last]; omega) (Nat.zero_le _) last.isLt
  have wrap : SemiconjBy (δ ^ 2) (sigma last) (sigma first) :=
    sq_mul_sigma_last first last rfl (by simp [last]; omega)
  have back : SemiconjBy (δ ^ i.val) (sigma first) (sigma i) :=
    prodSigmaIco_pow_mul_sigma (by simp [first]) (Nat.zero_le _) i.isLt
  have cycle := back.mul_left (wrap.mul_left up)
  have count : i.val + (2 + (last.val - i.val)) = n := by simp [last]; omega
  rw [← pow_add, ← pow_add, count] at cycle
  rw [fullTwist_def]
  exact cycle.eq.symm

/-! ### Strand permutations in the sphere presentation -/

/-- The full twist fixes every strand. -/
@[simp]
theorem permHom_fullTwist (n : ℕ) : permHom n (fullTwist n) = 1 := by
  rw [fullTwist_def, map_pow, permHom_prodSigmaIco_zero_sub_one]
  by_cases hn : n = 0
  · rw [hn, pow_zero]
  · exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_finRotate hn).dvd

/-- The return pass through the generators undoes the outgoing permutation. -/
@[simp]
theorem permHom_sphereRelator (n : ℕ) : permHom n (sphereRelator n) = 1 := by
  have inv (i : Fin (n - 1)) : (transposition i)⁻¹ = transposition i :=
    inv_eq_of_mul_eq_one_right (transposition_mul_self i)
  rw [sphereRelator_def, map_mul, map_prodSigmaIco, map_list_prod]
  simp [List.map_reverse, List.prod_reverse_noncomm, Function.comp_def, inv]

/-- Strand permutation factors through the two extra relations of the sphere presentation. -/
theorem normalClosure_fullTwist_sphereRelator_le_pureSubgroup (n : ℕ) :
    Subgroup.normalClosure {fullTwist n, sphereRelator n} ≤ pureSubgroup n := by
  apply Subgroup.normalClosure_le_normal
  simp [Set.insert_subset_iff, mem_pureSubgroup]

/-- For at least one strand, the rotation has exact order `n` in the sphere presentation. -/
theorem orderOf_mk_prodSigmaIco_zero (hn : n ≠ 0) :
    orderOf (QuotientGroup.mk' (Subgroup.normalClosure {fullTwist n, sphereRelator n})
      (prodSigmaIco 0 (n - 1))) = n := by
  let N := Subgroup.normalClosure {fullTwist n, sphereRelator n}
  have hN : N ≤ (permHom n).ker := by
    rw [← pureSubgroup_eq_ker]
    exact normalClosure_fullTwist_sphereRelator_le_pureSubgroup n
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, ← fullTwist_def, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure (by simp)
  · have h := orderOf_map_dvd (QuotientGroup.lift N (permHom n) hN)
      (QuotientGroup.mk' N (prodSigmaIco 0 (n - 1)))
    simpa only [QuotientGroup.mk'_apply, QuotientGroup.lift_mk,
      permHom_prodSigmaIco_zero_sub_one, orderOf_finRotate hn] using h

/-- On three strands the sphere relations generate the entire pure subgroup.
Thus `quotientPureSubgroupEquiv` identifies this presentation with the symmetric group. -/
theorem normalClosure_fullTwist_sphereRelator_three :
    Subgroup.normalClosure {fullTwist 3, sphereRelator 3} = pureSubgroup 3 := by
  refine le_antisymm (normalClosure_fullTwist_sphereRelator_le_pureSubgroup 3) ?_
  rw [normalClosure_fullTwist_sphereRelator, pureSubgroup_eq_normalClosure]
  let N := Subgroup.normalClosure {fullTwist 3, prodSigmaIco 1 (3 - 1) ^ (3 - 1)}
  have h₁ : sigma (n := 3) 1 ^ 2 ∈ N := by
    have tail : prodSigmaIco (n := 3) 1 (3 - 1) = sigma 1 := by
      rw [prodSigmaIco_succ (b := 1) le_rfl (by decide), prodSigmaIco_self, one_mul]
      -- The index constructed by the product recursion is the numeral 1 in Fin 2.
      rfl
    rw [← tail]
    exact Subgroup.subset_normalClosure (Or.inr rfl)
  let δ := prodSigmaIco (n := 3) 0 2
  have shift : SemiconjBy δ (sigma 0) (sigma 1) :=
    prodSigmaIco_mul_sigma (by decide) (by decide) (by decide) le_rfl
  have h₀ := (inferInstance : N.Normal).conj_mem' _ h₁ δ
  rw [mul_assoc, ← (shift.pow_right 2).eq, inv_mul_cancel_left] at h₀
  apply Subgroup.normalClosure_le_normal
  exact Set.range_subset_iff.mpr (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)

end TauCeti.BraidGroup
