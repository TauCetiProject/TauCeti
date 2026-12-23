/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Siegel.WeylGroup
import TauCeti.Data.Fin.Rev

/-!
# Kostant's sequences for the Siegel parabolic

Number the basis of the standard representation of `Sp_{2m}` by `0, …, 2m - 1` as in
`TauCeti.Symplectic.siegelWeylPerm`; indices start at `0`, so the index `k` here is `k + 1` in the
numbering of Boxer and Pilloni. For a Weyl element `w`, Kostant's sequence `a₀, …, a_m`
(`TauCeti.Symplectic.siegelKostantSequence`) counts in `aᵢ` the `j < i` for which `w` sends
`m + j` into `m, …, 2m - 1`. It starts at `0` and grows by `0` or `1` at each step, and on
Kostant's representatives of the Siegel parabolic it determines `w`.

## Main definitions

* `TauCeti.Symplectic.siegelKostantSequence`: Kostant's sequence of a Weyl element.

## Main results

* `TauCeti.Symplectic.siegelKostantSequence_eq_card_filter`: each term as the number of the
  `j < i` that `w` sends into the upper half.
* `TauCeti.Symplectic.siegelKostantSequence_zero` and
  `TauCeti.Symplectic.siegelKostantSequence_succ`: the first term and the steps.
* `TauCeti.Symplectic.siegelKostantSequence_injOn`: Kostant's sequence determines Kostant's
  representative, so there are `2^m` sequences
  (`TauCeti.Symplectic.ncard_image_siegelKostantSequence`).
* `TauCeti.Symplectic.siegelKostantSequence_weylGroup_one_apply`: the sequence `0, 1, …, m` of the
  identity.
* `TauCeti.Symplectic.image_siegelKostantSequence_one`,
  `TauCeti.Symplectic.image_siegelKostantSequence_two` and
  `TauCeti.Symplectic.siegelKostantSequence_two_ne`: the sequences in genus one and two, with the
  sequence of each representative in `TauCeti.Symplectic.siegelKostantSequence_one_of_ne_one` and
  `TauCeti.Symplectic.image_pair_siegelKostantSequence_two`.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §3.1, p. 34.
-/

public section

namespace TauCeti.Symplectic

universe u

variable {m : ℕ}

noncomputable section

/-- **Kostant's sequence** of a Weyl element `w`: its term at `i ≤ m` counts the `j < i` such that
`w` sends `m + j` into the upper half `m, …, 2m - 1`. -/
def siegelKostantSequence (m : ℕ) (w : (diagonalRootDatum.{u} m).weylGroup) (i : Fin (m + 1)) :
    ℕ :=
  Nat.count (fun j ↦ ∃ h : j < m, m ≤ (siegelWeylPerm.{u} m w (Fin.addNat ⟨j, h⟩ m) : ℕ)) i

open scoped Finset in
/-- **The terms of Kostant's sequence**: the term at `i` is the number of `j < i` such that `w`
sends `m + j` into the upper half `m, …, 2m - 1`. -/
theorem siegelKostantSequence_eq_card_filter (w : (diagonalRootDatum.{u} m).weylGroup)
    (i : Fin (m + 1)) :
    siegelKostantSequence.{u} m w i =
      #{j : Fin m | (j : ℕ) < i ∧ m ≤ (siegelWeylPerm.{u} m w (j.addNat m) : ℕ)} := by
  rw [siegelKostantSequence, Nat.count_eq_card_filter_range, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hj, h, hw⟩
    exact ⟨⟨j, h⟩, ⟨hj, hw⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hw⟩, rfl⟩
    exact ⟨hj, j.isLt, hw⟩

/-- Kostant's sequence starts at `0`. -/
@[simp]
theorem siegelKostantSequence_zero (w : (diagonalRootDatum.{u} m).weylGroup) :
    siegelKostantSequence.{u} m w 0 = 0 := by
  simp [siegelKostantSequence]

/-- **The steps of Kostant's sequence**: the term at `i + 1` exceeds the term at `i` by one if `w`
sends `m + i` into the upper half, and by zero otherwise. -/
theorem siegelKostantSequence_succ (w : (diagonalRootDatum.{u} m).weylGroup) (i : Fin m) :
    siegelKostantSequence.{u} m w i.succ = siegelKostantSequence.{u} m w i.castSucc +
      if m ≤ (siegelWeylPerm.{u} m w (i.addNat m) : ℕ) then 1 else 0 := by
  rw [siegelKostantSequence, siegelKostantSequence, Fin.val_succ, Fin.val_castSucc, Nat.count_succ]
  simp [i.isLt]

/-- The terms of Kostant's sequence grow by at most one at each step. -/
theorem siegelKostantSequence_succ_le (w : (diagonalRootDatum.{u} m).weylGroup) (i : Fin m) :
    siegelKostantSequence.{u} m w i.succ ≤ siegelKostantSequence.{u} m w i.castSucc + 1 := by
  rw [siegelKostantSequence_succ]
  split_ifs <;> simp

/-- **Kostant's sequence of the identity** counts every index: `a_i(1) = i`. -/
@[simp]
theorem siegelKostantSequence_weylGroup_one_apply (i : Fin (m + 1)) :
    siegelKostantSequence.{u} m 1 i = i := by
  rw [siegelKostantSequence_eq_card_filter]
  simp only [map_one, Equiv.Perm.coe_one, id_eq, Fin.val_addNat, le_add_iff_nonneg_left,
    zero_le, and_true]
  rw [Fin.card_filter_val_lt]
  exact min_eq_right (Nat.lt_succ_iff.mp i.isLt)

/-- The indices that `w` sends into `m, …, 2m - 1` are the images of `m, …, 2m - 1` under `w⁻¹`. -/
private theorem range_siegelWeylPerm_inv_addNat (w : (diagonalRootDatum.{u} m).weylGroup) :
    Set.range (fun a : Fin m ↦ siegelWeylPerm.{u} m w⁻¹ (a.addNat m)) =
      siegelWeylPerm.{u} m w ⁻¹' {k | m ≤ (k : ℕ)} := by
  simp_rw [← Fin.natAdd_eq_addNat]
  rw [Set.range_comp', Fin.range_natAdd, map_inv, Equiv.Perm.coe_inv, Equiv.image_symm_eq_preimage]

/-- **Kostant's sequence determines Kostant's representative**: two Weyl elements `w` with `w⁻¹`
minimal in `w⁻¹ W_M` and with the same Kostant sequence are equal. -/
theorem siegelKostantSequence_injOn :
    Set.InjOn (siegelKostantSequence.{u} m)
      {w | (weylCoxeterSystem _ (siegelRootBase.{u} m)).IsMinimalCosetRep
        (siegelLeviSet m) w⁻¹} := by
  intro v hv w hw h
  have hup (a : Fin m) :
      m ≤ (siegelWeylPerm.{u} m v (a.addNat m) : ℕ) ↔
        m ≤ (siegelWeylPerm.{u} m w (a.addNat m) : ℕ) := by
    have h' := siegelKostantSequence_succ v a
    rw [h, siegelKostantSequence_succ w a, Nat.add_left_cancel_iff] at h'
    split_ifs at h' <;> omega
  have hall (k : Fin (m + m)) :
      m ≤ (siegelWeylPerm.{u} m v k : ℕ) ↔ m ≤ (siegelWeylPerm.{u} m w k : ℕ) := by
    induction k using Fin.addCases with
    | left a =>
      rw [← Fin.rev_rev (Fin.castAdd m a), Fin.rev_castAdd, siegelWeylPerm_rev,
        siegelWeylPerm_rev, Fin.le_val_rev_iff, Fin.le_val_rev_iff, ← not_le, ← not_le, hup]
    | right a =>
      rw [Fin.natAdd_eq_addNat]
      exact hup a
  have hrange : (Set.range fun a : Fin m ↦
      siegelCyclicRank m (siegelWeylPerm.{u} m v⁻¹ (a.addNat m))) =
        Set.range fun a : Fin m ↦ siegelCyclicRank m (siegelWeylPerm.{u} m w⁻¹ (a.addNat m)) := by
    rw [Set.range_comp' (siegelCyclicRank m), Set.range_comp' (siegelCyclicRank m),
      range_siegelWeylPerm_inv_addNat, range_siegelWeylPerm_inv_addNat]
    exact congrArg _ (Set.ext hall)
  have hf := ((isMinimalCosetRep_inv_siegelLeviSet_iff.mp hv).range_inj_of_wellFoundedLT
    (isMinimalCosetRep_inv_siegelLeviSet_iff.mp hw)).mp hrange
  exact inv_injective (eq_of_forall_siegelWeylPerm_addNat_eq fun a ↦
    siegelCyclicRank_injective (congr_fun hf a))

/-- **There are `2^m` Kostant sequences**, one for each Kostant representative. -/
theorem ncard_image_siegelKostantSequence :
    (siegelKostantSequence.{u} m ''
      {w | (weylCoxeterSystem _ (siegelRootBase.{u} m)).IsMinimalCosetRep
        (siegelLeviSet m) w⁻¹}).ncard = 2 ^ m :=
  siegelKostantSequence_injOn.ncard_image.trans natCard_isMinimalCosetRep_inv_siegelLeviSet

/-- **Genus one**: Kostant's sequences are `(0, 0)` and `(0, 1)`. -/
theorem image_siegelKostantSequence_one :
    siegelKostantSequence.{u} 1 ''
      {w | (weylCoxeterSystem _ (siegelRootBase.{u} 1)).IsMinimalCosetRep (siegelLeviSet 1) w⁻¹} =
        {![0, 0], ![0, 1]} := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨w, -, rfl⟩
    have h0 := siegelKostantSequence_zero w
    have h1 := siegelKostantSequence_succ w 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, h0, zero_add] at h1
    have key : siegelKostantSequence.{u} 1 w = ![0, siegelKostantSequence.{u} 1 w 1] := by
      funext i
      fin_cases i <;> simp [h0]
    rw [key]
    split_ifs at h1 <;> simp [h1]
  · rw [ncard_image_siegelKostantSequence]
    have : ({![0, 0], ![0, 1]} : Set (Fin (1 + 1) → ℕ)) =
        ↑({![0, 0], ![0, 1]} : Finset (Fin (1 + 1) → ℕ)) := by simp
    rw [this, Set.ncard_coe_finset]
    exact Finset.card_le_two

/-- **Genus one**: the nontrivial Weyl element has Kostant sequence `(0, 0)`. -/
theorem siegelKostantSequence_one_of_ne_one {w : (diagonalRootDatum.{u} 1).weylGroup}
    (hw : w ≠ 1) : siegelKostantSequence.{u} 1 w = ![0, 0] := by
  funext i
  fin_cases i
  · exact siegelKostantSequence_zero w
  · have h := siegelKostantSequence_succ w 0
    simp only [siegelWeylPerm_one_eq_swap hw, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      siegelKostantSequence_zero, zero_add] at h
    simpa using h

/-- **Genus two**: Kostant's sequences are `(0, 0, 0)`, `(0, 0, 1)`, `(0, 1, 1)` and
`(0, 1, 2)`. -/
theorem image_siegelKostantSequence_two :
    siegelKostantSequence.{u} 2 ''
      {w | (weylCoxeterSystem _ (siegelRootBase.{u} 2)).IsMinimalCosetRep (siegelLeviSet 2) w⁻¹} =
        {![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, 2]} := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨w, -, rfl⟩
    have h0 := siegelKostantSequence_zero w
    have h1 := siegelKostantSequence_succ w 0
    have h2 := siegelKostantSequence_succ w 1
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two, Fin.castSucc_one, h0,
      zero_add] at h1 h2
    have key : siegelKostantSequence.{u} 2 w =
        ![0, siegelKostantSequence.{u} 2 w 1, siegelKostantSequence.{u} 2 w 2] := by
      funext i
      fin_cases i <;> simp [h0]
    rw [key]
    split_ifs at h1 h2 <;> simp [h1, h2]
  · rw [ncard_image_siegelKostantSequence]
    have : ({![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, 2]} : Set (Fin (2 + 1) → ℕ)) =
        ↑({![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, 2]} : Finset (Fin (2 + 1) → ℕ)) := by
      simp
    rw [this, Set.ncard_coe_finset]
    exact Finset.card_le_four

open scoped Finset in
/-- **Genus two**: the Kostant representatives `w` with `(w⁻¹ 2, w⁻¹ 3)` equal to `(2, 3)`,
`(2, 0)`, `(3, 1)` and `(0, 1)` have the Kostant sequences `(0, 1, 2)`, `(0, 1, 1)`, `(0, 0, 1)`
and `(0, 0, 0)`. -/
theorem image_pair_siegelKostantSequence_two :
    (fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
      ((siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3), siegelKostantSequence.{u} 2 w)) ''
        {w | (weylCoxeterSystem _ (siegelRootBase.{u} 2)).IsMinimalCosetRep
          (siegelLeviSet 2) w⁻¹} =
      {((2, 3), ![0, 1, 2]), ((2, 0), ![0, 1, 1]), ((3, 1), ![0, 0, 1]), ((0, 1), ![0, 0, 0])} := by
  -- The sequence depends only on the pair `(w⁻¹ 2, w⁻¹ 3)`.
  have hF : (fun w : (diagonalRootDatum.{u} 2).weylGroup ↦
      ((siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3), siegelKostantSequence.{u} 2 w)) =
        (fun q : Fin (2 + 2) × Fin (2 + 2) ↦ (q, fun i : Fin (2 + 1) ↦
          #{j : Fin 2 | (j : ℕ) < i ∧ (j.addNat 2 = q.1 ∨ j.addNat 2 = q.2)})) ∘
        fun w ↦ (siegelWeylPerm.{u} 2 w⁻¹ 2, siegelWeylPerm.{u} 2 w⁻¹ 3) := by
    funext w
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    funext i
    simp only [siegelKostantSequence_eq_card_filter, two_le_siegelWeylPerm_two_iff]
  rw [hF, Set.image_comp, image_siegelWeylPerm_two_pair_isMinimalCosetRep]
  simp only [Set.image_insert_eq, Set.image_singleton]
  congr <;> funext i <;> fin_cases i <;> decide

/-- **Genus two**: `(0, 0, 2)` is not Kostant's sequence of any Weyl element. -/
theorem siegelKostantSequence_two_ne (w : (diagonalRootDatum.{u} 2).weylGroup) :
    siegelKostantSequence.{u} 2 w ≠ ![0, 0, 2] := by
  intro h
  have := siegelKostantSequence_succ_le w 1
  rw [h] at this
  simp at this

end

end TauCeti.Symplectic
