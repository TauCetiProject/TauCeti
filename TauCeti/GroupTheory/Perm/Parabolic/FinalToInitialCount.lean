/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import TauCeti.GroupTheory.Perm.LevelMatrix

/-!
# Strand counts for two parabolic blocks

For two cuts of the same ordered set of strands, count the strands from the final source
block that end in the initial target block. This count classifies the double cosets of the two
block parabolics. Each count in the admissible interval has a unique distinguished representative.
The count used in the Mackey filtration of quiver Hecke algebras is weakly increasing in Bruhat
order, so deleting letters from a reduced crossing word cannot increase it.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, §2.1, for Bruhat order in type A.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.18, for the Mackey filtration.
-/

public section

open Finset TauCeti

namespace Equiv.Perm

variable {n : ℕ}

/-- The number of positions at or above the source cut whose images are below the target cut. -/
def finalToInitialCount (w : Perm (Fin n)) (source target : ℕ) : ℕ :=
  #{x : Fin n | source ≤ (x : ℕ) ∧ (w x : ℕ) < target}

/-- The strand count counts entries in the final-to-initial block. -/
theorem finalToInitialCount_def (w : Perm (Fin n)) (source target : ℕ) :
    w.finalToInitialCount source target =
      #{x : Fin n | source ≤ (x : ℕ) ∧ (w x : ℕ) < target} :=
  (rfl)

/-- For the identity, the count is the excess of target initial positions over source initial
positions. -/
@[simp]
theorem finalToInitialCount_one (source target : ℕ) :
    (1 : Perm (Fin n)).finalToInitialCount source target = min n target - min n source := by
  rw [finalToInitialCount_def]
  have hfilter : (univ.filter fun x : Fin n => source ≤ (x : ℕ) ∧
      ((1 : Perm (Fin n)) x : ℕ) < target) =
      (univ.filter fun x : Fin n => (x : ℕ) < target) \
        (univ.filter fun x : Fin n => (x : ℕ) < source) := by
    ext x
    rw [mem_filter, mem_sdiff, mem_filter, mem_filter]
    simp [not_lt, and_comm]
  rw [hfilter, card_sdiff, ← filter_and, Fin.card_filter_val_lt]
  have hinter : (univ.filter fun x : Fin n => (x : ℕ) < source ∧ (x : ℕ) < target) =
      (univ.filter fun x : Fin n => (x : ℕ) < min source target) := by
    simp only [lt_min_iff]
  rw [hinter, Fin.card_filter_val_lt]
  omega

private theorem finalToInitialCount_le_mul_swap {w : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (hw : w i < w j) (source target : ℕ) :
    w.finalToInitialCount source target ≤
      (w * Equiv.swap i j).finalToInitialCount source target := by
  simp only [finalToInitialCount_def]
  by_cases hi : source ≤ (i : ℕ)
  · -- Both exchanged positions are in the final source block. Reindex by the swap.
    refine card_le_card_of_injOn (Equiv.swap i j) (fun x hx ↦ ?_) (Equiv.swap i j).injective.injOn
    simp only [mem_coe] at hx ⊢
    rw [mem_filter] at hx ⊢
    simp only [mem_univ, true_and] at hx ⊢
    rw [mul_apply, Equiv.swap_apply_self]
    refine ⟨?_, hx.2⟩
    by_cases hxi : x = i
    · subst x
      rw [Equiv.swap_apply_left]
      exact hi.trans (Fin.le_iff_val_le_val.mp hij.le)
    by_cases hxj : x = j
    · subst x
      simpa only [Equiv.swap_apply_right] using hi
    simpa only [Equiv.swap_apply_of_ne_of_ne hxi hxj] using hx.1
  · -- The earlier position is outside the final source block. The later one can only gain.
    refine card_le_card fun x hx ↦ ?_
    rw [mem_filter] at hx ⊢
    simp only [mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [mul_apply]
    have hxi : x ≠ i := fun h ↦ hi (h ▸ hx.1)
    by_cases hxj : x = j
    · subst x
      rw [Equiv.swap_apply_right]
      exact (Fin.lt_def.mp hw).trans hx.2
    simpa only [Equiv.swap_apply_of_ne_of_ne hxi hxj] using hx.2

/-- The strand count is weakly increasing along a Bruhat edge. -/
private theorem finalToInitialCount_le_of_bruhatStep {u v : Perm (Fin n)}
    (h : (permCoxeterSystem n).BruhatStep u v) (source target : ℕ) :
    u.finalToInitialCount source target ≤ v.finalToInitialCount source target := by
  obtain ⟨_, ⟨w, r, rfl⟩, rfl, hlength⟩ := ((permCoxeterSystem n).bruhatStep_iff).mp h
  simp only [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap,
    ← Equiv.swap_apply_apply, Equiv.swap_mul_eq_mul_swap] at hlength ⊢
  let i := u⁻¹ (w (BraidGroup.strand r))
  let j := u⁻¹ (w (BraidGroup.strandSucc r))
  have hne : i ≠ j := (u⁻¹).injective.ne (w.injective.ne (BraidGroup.strand_ne_strandSucc r))
  rcases hne.lt_or_gt with hij | hji
  · exact finalToInitialCount_le_mul_swap hij
      ((permCoxeterSystem_length_lt_mul_swap_iff hij).mp hlength) source target
  · rw [Equiv.swap_comm i j] at hlength ⊢
    exact finalToInitialCount_le_mul_swap hji
      ((permCoxeterSystem_length_lt_mul_swap_iff hji).mp hlength) source target

/-- Moving upwards in Bruhat order can only increase a final-to-initial strand count. -/
theorem finalToInitialCount_le_of_bruhatLE {u v : Perm (Fin n)}
    (h : (permCoxeterSystem n).BruhatLE u v) (source target : ℕ) :
    u.finalToInitialCount source target ≤ v.finalToInitialCount source target := by
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (finalToInitialCount_le_of_bruhatStep hstep source target)

/-! ## Invariance under permutations within the source and target blocks -/

/-- The final-to-initial strand count is the `(1, 0)` entry of the two-block level matrix. -/
@[simp]
theorem levelMatrix_twoBlockPartition_apply_one_zero (w : Perm (Fin n))
    (source target : ℕ) :
    levelMatrix (twoBlockPartition n source) (twoBlockPartition n target) w 1 0 =
      w.finalToInitialCount source target := by
  rw [levelMatrix_apply, finalToInitialCount_def]
  simp [twoBlockPartition_apply]

/-- Inverting the permutation and exchanging the cuts preserves the count after adding
the size of the corresponding initial source block. -/
theorem finalToInitialCount_inv (w : Perm (Fin n)) (source target : ℕ) :
    w⁻¹.finalToInitialCount target source + min n target =
      w.finalToInitialCount source target + min n source := by
  have hrow := sum_levelMatrix_right (twoBlockPartition n source) (twoBlockPartition n target) w 0
  have hcol := sum_levelMatrix_left (twoBlockPartition n source) (twoBlockPartition n target) w 0
  rw [Fin.sum_univ_two, card_twoBlockPartition_zero] at hrow hcol
  rw [← levelMatrix_twoBlockPartition_apply_one_zero, levelMatrix_inv, Matrix.transpose_apply,
    ← levelMatrix_twoBlockPartition_apply_one_zero w]
  omega

/-- Permuting inside the source and target blocks preserves the final-to-initial strand count. -/
theorem finalToInitialCount_mul_mul_of_mem_parabolic (w : Perm (Fin n)) {source target : ℕ}
    {p q : Perm (Fin n)}
    (hp : p ∈ (permCoxeterSystem n).parabolic (levelParabolicSet fun x => target ≤ (x : ℕ)))
    (hq : q ∈ (permCoxeterSystem n).parabolic (levelParabolicSet fun x => source ≤ (x : ℕ))) :
    (p * w * q).finalToInitialCount source target = w.finalToInitialCount source target := by
  rw [← levelParabolicSet_twoBlockPartition] at hp hq
  rw [parabolic_levelParabolicSet_eq_fiberSubgroup (monotone_twoBlockPartition target)] at hp
  rw [parabolic_levelParabolicSet_eq_fiberSubgroup (monotone_twoBlockPartition source)] at hq
  simpa only [levelMatrix_twoBlockPartition_apply_one_zero] using
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ => M 1 0)
      (levelMatrix_mul_mul_of_mem_fiberSubgroup _ _ w hp hq)

/-- Deleting letters of a reduced expression for a permutation in a two-block double coset
can only leave the strand count unchanged or decrease it. The bound uses any representative
of that double coset. -/
theorem finalToInitialCount_wordProd_le_of_sublist {source target : ℕ} {w p q : Perm (Fin n)}
    (hp : p ∈ (permCoxeterSystem n).parabolic (levelParabolicSet fun x => target ≤ (x : ℕ)))
    (hq : q ∈ (permCoxeterSystem n).parabolic (levelParabolicSet fun x => source ≤ (x : ℕ)))
    {σ ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω)
    (hprod : (permCoxeterSystem n).wordProd ω = p * w * q) (hsub : σ.Sublist ω) :
    ((permCoxeterSystem n).wordProd σ).finalToInitialCount source target ≤
      w.finalToInitialCount source target := by
  have h := finalToInitialCount_le_of_bruhatLE
    ((permCoxeterSystem n).bruhatLE_wordProd_of_sublist hω hsub) source target
  rwa [hprod, finalToInitialCount_mul_mul_of_mem_parabolic w hp hq] at h

/-! ## Classification of the two-block double cosets -/

private theorem levelMatrix_twoBlockPartition_eq_iff {source target : ℕ} {u v : Perm (Fin n)} :
    levelMatrix (twoBlockPartition n source) (twoBlockPartition n target) u =
      levelMatrix (twoBlockPartition n source) (twoBlockPartition n target) v ↔
    u.finalToInitialCount source target = v.finalToInitialCount source target := by
  constructor
  · intro h
    simpa only [levelMatrix_twoBlockPartition_apply_one_zero] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ => M 1 0) h
  · intro h
    let U := levelMatrix (twoBlockPartition n source) (twoBlockPartition n target) u
    let V := levelMatrix (twoBlockPartition n source) (twoBlockPartition n target) v
    have h10 : U 1 0 = V 1 0 := by
      simpa only [U, V, levelMatrix_twoBlockPartition_apply_one_zero] using h
    have hrow (i : Fin 2) : U i 0 + U i 1 = V i 0 + V i 1 := by
      simpa only [Fin.sum_univ_two, U, V] using
        (sum_levelMatrix_right (twoBlockPartition n source) (twoBlockPartition n target) u i).trans
          (sum_levelMatrix_right (twoBlockPartition n source) (twoBlockPartition n target) v i).symm
    have hcol (j : Fin 2) : U 0 j + U 1 j = V 0 j + V 1 j := by
      simpa only [Fin.sum_univ_two, U, V] using
        (sum_levelMatrix_left (twoBlockPartition n source) (twoBlockPartition n target) u j).trans
          (sum_levelMatrix_left (twoBlockPartition n source) (twoBlockPartition n target) v j).symm
    have h00 : U 0 0 = V 0 0 := by
      have := hcol 0
      omega
    have h11 : U 1 1 = V 1 1 := by
      have := hrow 1
      omega
    have h01 : U 0 1 = V 0 1 := by
      have := hrow 0
      omega
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11

/-- The final-to-initial strand count classifies double cosets of two-block parabolics. -/
theorem mem_doubleCoset_parabolic_iff_finalToInitialCount_eq {u v : Perm (Fin n)}
    (source target : ℕ) :
    u ∈ DoubleCoset.doubleCoset v
      ((permCoxeterSystem n).parabolic (levelParabolicSet fun x => target ≤ (x : ℕ)))
      ((permCoxeterSystem n).parabolic (levelParabolicSet fun x => source ≤ (x : ℕ))) ↔
    u.finalToInitialCount source target = v.finalToInitialCount source target := by
  rw [← levelParabolicSet_twoBlockPartition, ← levelParabolicSet_twoBlockPartition,
    mem_doubleCoset_parabolic_iff_levelMatrix_eq (monotone_twoBlockPartition source)
      (monotone_twoBlockPartition target), levelMatrix_twoBlockPartition_eq_iff]

/-- The count lies between the excess of target initial positions over source initial
positions and the smaller of the source final and target initial block sizes. -/
theorem finalToInitialCount_mem_Icc (w : Perm (Fin n)) (source target : ℕ) :
    w.finalToInitialCount source target ∈
      Set.Icc (min n target - min n source) (min (n - min n source) (min n target)) := by
  let M := levelMatrix (twoBlockPartition n source) (twoBlockPartition n target) w
  have hrow₀ : M 0 0 + M 0 1 = min n source := by
    simpa only [Fin.sum_univ_two, card_twoBlockPartition_zero, M] using
      sum_levelMatrix_right (twoBlockPartition n source) (twoBlockPartition n target) w 0
  have hrow₁ : M 1 0 + M 1 1 = n - min n source := by
    simpa only [Fin.sum_univ_two, card_twoBlockPartition_one, M] using
      sum_levelMatrix_right (twoBlockPartition n source) (twoBlockPartition n target) w 1
  have hcol₀ : M 0 0 + M 1 0 = min n target := by
    simpa only [Fin.sum_univ_two, card_twoBlockPartition_zero, M] using
      sum_levelMatrix_left (twoBlockPartition n source) (twoBlockPartition n target) w 0
  have hcount : M 1 0 = w.finalToInitialCount source target :=
    levelMatrix_twoBlockPartition_apply_one_zero w source target
  rw [Set.mem_Icc, ← hcount]
  exact ⟨by omega, le_min (by omega) (by omega)⟩

/-- Each feasible strand count is realized by a unique distinguished double-coset
representative. The lower bound is the excess of target initial positions over source
initial positions, and the upper bound is the smaller of the two interacting block sizes. -/
theorem existsUnique_isMinimalCosetRep_finalToInitialCount (source target c : ℕ)
    (hc : c ∈ Set.Icc (min n target - min n source) (min (n - min n source) (min n target))) :
    ∃! w : Perm (Fin n),
      (permCoxeterSystem n).IsMinimalCosetRep
        (levelParabolicSet fun x => source ≤ (x : ℕ)) w ∧
      (permCoxeterSystem n).IsMinimalCosetRep
        (levelParabolicSet fun x => target ≤ (x : ℕ)) w⁻¹ ∧
      w.finalToInitialCount source target = c := by
  obtain ⟨hlower, hupper⟩ := Set.mem_Icc.mp hc
  obtain ⟨hsource, htarget⟩ := le_min_iff.mp hupper
  let s := min n source
  let t := min n target
  let M : Matrix (Fin 2) (Fin 2) ℕ := !![t - c, s + c - t; c, n - s - c]
  have hM : M.HasMarginals (fun i => #{x : Fin n | twoBlockPartition n source x = i})
      (fun j => #{x : Fin n | twoBlockPartition n target x = j}) := by
    rw [Matrix.hasMarginals_def]
    constructor
    · intro i
      fin_cases i <;>
        simp [Fin.sum_univ_two, M, card_twoBlockPartition_zero, card_twoBlockPartition_one] <;>
        omega
    · intro j
      fin_cases j <;>
        simp [Fin.sum_univ_two, M, card_twoBlockPartition_zero, card_twoBlockPartition_one] <;>
        omega
  let E := levelMatrixEquiv (monotone_twoBlockPartition (m := n) source)
    (monotone_twoBlockPartition target)
  obtain ⟨⟨w, hw, hw'⟩, he⟩ := E.surjective ⟨M, hM⟩
  have hm : levelMatrix (twoBlockPartition n source) (twoBlockPartition n target) w = M := by
    simpa only [E, coe_levelMatrixEquiv_apply] using congrArg Subtype.val he
  have hs : w.finalToInitialCount source target = c := by
    rw [← levelMatrix_twoBlockPartition_apply_one_zero, hm]
    simp [M]
  have h₁ := (isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition source)).mpr hw
  have h₂ := (isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition target)).mpr hw'
  rw [levelParabolicSet_twoBlockPartition] at h₁ h₂
  refine ⟨w, ⟨h₁, h₂, hs⟩, ?_⟩
  rintro v ⟨hv, hv', hvcount⟩
  rw [← levelParabolicSet_twoBlockPartition] at hv hv'
  exact eq_of_levelMatrix_eq (monotone_twoBlockPartition source)
    (monotone_twoBlockPartition target)
    ((isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition source)).mp hv)
    ((isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition target)).mp hv') hw hw'
    (levelMatrix_twoBlockPartition_eq_iff.mpr (hvcount.trans hs.symm))

end Equiv.Perm
