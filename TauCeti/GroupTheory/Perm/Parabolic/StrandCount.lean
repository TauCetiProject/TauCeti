/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import TauCeti.GroupTheory.Perm.LevelMatrix
public import TauCeti.GroupTheory.Perm.Parabolic
import TauCeti.Data.Fintype.Fin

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
def strandCount (w : Perm (Fin n)) (source target : ℕ) : ℕ :=
  #{x : Fin n | source ≤ (x : ℕ) ∧ (w x : ℕ) < target}

/-- The strand count counts entries in the final-to-initial block. -/
theorem strandCount_def (w : Perm (Fin n)) (source target : ℕ) :
    w.strandCount source target = #{x : Fin n | source ≤ (x : ℕ) ∧ (w x : ℕ) < target} := (rfl)

private theorem strandCount_le_mul_swap {w : Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (hw : w i < w j) (source target : ℕ) :
    w.strandCount source target ≤ (w * Equiv.swap i j).strandCount source target := by
  simp only [strandCount_def]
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
private theorem strandCount_le_of_bruhatStep {u v : Perm (Fin n)}
    (h : (permCoxeterSystem n).BruhatStep u v) (source target : ℕ) :
    u.strandCount source target ≤ v.strandCount source target := by
  obtain ⟨_, ⟨w, r, rfl⟩, rfl, hlength⟩ := ((permCoxeterSystem n).bruhatStep_iff).mp h
  simp only [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap,
    ← Equiv.swap_apply_apply, Equiv.swap_mul_eq_mul_swap] at hlength ⊢
  let i := u⁻¹ (w (BraidGroup.strand r))
  let j := u⁻¹ (w (BraidGroup.strandSucc r))
  have hne : i ≠ j := (u⁻¹).injective.ne (w.injective.ne (BraidGroup.strand_ne_strandSucc r))
  have hcount (a b : Fin n) (hab : a < b)
      (hlen : (permCoxeterSystem n).length u < (permCoxeterSystem n).length (u * Equiv.swap a b)) :
      u.strandCount source target ≤ (u * Equiv.swap a b).strandCount source target := by
    refine strandCount_le_mul_swap hab (lt_of_not_ge fun hrev ↦ ?_) source target
    have hlt : u b < u a := lt_of_le_of_ne hrev (u.injective.ne hab.ne.symm)
    have hinv : (a, b) ∈ (univ : Finset (Fin n)).inversions u :=
      mem_inversions.mpr ⟨mem_univ _, mem_univ _, hab, hlt⟩
    have hshort := card_inversions_comp_swap_lt hinv
    rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion,
      coe_mul] at hlen
    simp only [Finset.inversions_univ] at hshort
    exact hshort.not_gt hlen
  rcases hne.lt_or_gt with hij | hji
  · exact hcount i j hij hlength
  · rw [Equiv.swap_comm i j] at hlength ⊢
    exact hcount j i hji hlength

/-- Moving upwards in Bruhat order can only increase a final-to-initial strand count. -/
theorem strandCount_le_of_bruhatLE {u v : Perm (Fin n)}
    (h : (permCoxeterSystem n).BruhatLE u v) (source target : ℕ) :
    u.strandCount source target ≤ v.strandCount source target := by
  rw [CoxeterSystem.bruhatLE_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (strandCount_le_of_bruhatStep hstep source target)

/-! ## Invariance under permutations within the source and target blocks -/

private theorem monotone_blockCut (cut : ℕ) :
    Monotone (fun x : Fin n => cut ≤ (x : ℕ)) :=
  fun _ _ h hx => hx.trans (Fin.le_iff_val_le_val.mp h)

/-- Permuting inside the source and target blocks preserves the final-to-initial strand count. -/
theorem strandCount_mul_of_mem_parabolic (w : Perm (Fin n)) {source target : ℕ}
    {p q : Perm (Fin n)}
    (hp : p ∈ (permCoxeterSystem n).parabolic (levelParabolicSet fun x => target ≤ (x : ℕ)))
    (hq : q ∈ (permCoxeterSystem n).parabolic (levelParabolicSet fun x => source ≤ (x : ℕ))) :
    (p * w * q).strandCount source target = w.strandCount source target := by
  rw [parabolic_levelParabolicSet_eq_fiberSubgroup (monotone_blockCut target)] at hp
  rw [parabolic_levelParabolicSet_eq_fiberSubgroup (monotone_blockCut source)] at hq
  simp only [strandCount_def]
  refine card_equiv q fun x => ?_
  have hp' := not_congr (Iff.of_eq (mem_fiberSubgroup.mp hp (w (q x))))
  simp only [not_le] at hp'
  have hq' : (source ≤ (q x : ℕ)) = (source ≤ (x : ℕ)) := mem_fiberSubgroup.mp hq x
  simp only [mem_filter, mem_univ, true_and]
  rw [mul_apply, mul_apply, hp', hq']

/-- Deleting letters of a reduced expression for a permutation in a two-block double coset
can only leave the strand count unchanged or decrease it. The bound uses any representative
of that double coset. -/
theorem strandCount_wordProd_le_of_sublist {source target : ℕ} {w p q : Perm (Fin n)}
    (hp : p ∈ (permCoxeterSystem n).parabolic (levelParabolicSet fun x => target ≤ (x : ℕ)))
    (hq : q ∈ (permCoxeterSystem n).parabolic (levelParabolicSet fun x => source ≤ (x : ℕ)))
    {σ ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω)
    (hprod : (permCoxeterSystem n).wordProd ω = p * w * q) (hsub : σ.Sublist ω) :
    ((permCoxeterSystem n).wordProd σ).strandCount source target ≤
      w.strandCount source target := by
  have h := strandCount_le_of_bruhatLE
    ((permCoxeterSystem n).bruhatLE_wordProd_of_sublist hω hsub) source target
  rwa [hprod, strandCount_mul_of_mem_parabolic w hp hq] at h

/-! ## Classification of the two-block double cosets -/

private theorem levelParabolicSet_twoBlockPartition (cut : ℕ) :
    levelParabolicSet (twoBlockPartition n cut) = levelParabolicSet fun x => cut ≤ (x : ℕ) := by
  ext i
  rw [mem_levelParabolicSet, twoBlockPartition_eq_twoBlockPartition_iff, mem_levelParabolicSet]
  simp only [eq_iff_iff, ← not_lt, not_iff_not]

private theorem levelMatrix_twoBlockPartition_apply_one_zero (w : Perm (Fin n))
    (source target : ℕ) :
    levelMatrix (twoBlockPartition n source) (twoBlockPartition n target) w 1 0 =
      w.strandCount source target := by
  rw [levelMatrix_apply, strandCount_def]
  simp [twoBlockPartition_apply]

private theorem eq_of_strandCount_eq_of_minimal {source target : ℕ} {u v : Perm (Fin n)}
    (hu : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet fun x => source ≤ (x : ℕ)) u)
    (hu' : (permCoxeterSystem n).IsMinimalCosetRep
      (levelParabolicSet fun x => target ≤ (x : ℕ)) u⁻¹)
    (hv : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet fun x => source ≤ (x : ℕ)) v)
    (hv' : (permCoxeterSystem n).IsMinimalCosetRep
      (levelParabolicSet fun x => target ≤ (x : ℕ)) v⁻¹)
    (h : u.strandCount source target = v.strandCount source target) : u = v := by
  have increasing (cut : ℕ) (w : Perm (Fin n))
      (hw : (permCoxeterSystem n).IsMinimalCosetRep
        (levelParabolicSet fun x => cut ≤ (x : ℕ)) w)
      {a b : Fin n} (hab : a < b)
      (he : twoBlockPartition n cut a = twoBlockPartition n cut b) : w a < w b :=
    (isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition cut)).mp
      ((levelParabolicSet_twoBlockPartition cut).symm ▸ hw) hab he
  refine eq_of_levelMatrix_eq (monotone_twoBlockPartition source)
    (monotone_twoBlockPartition target)
    (fun _ _ => increasing source u hu) (fun _ _ => increasing target u⁻¹ hu')
    (fun _ _ => increasing source v hv) (fun _ _ => increasing target v⁻¹ hv') ?_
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
theorem mem_doubleCoset_parabolic_iff_strandCount_eq {u v : Perm (Fin n)} (source target : ℕ) :
    u ∈ DoubleCoset.doubleCoset v
      ((permCoxeterSystem n).parabolic (levelParabolicSet fun x => target ≤ (x : ℕ)))
      ((permCoxeterSystem n).parabolic (levelParabolicSet fun x => source ≤ (x : ℕ))) ↔
    u.strandCount source target = v.strandCount source target := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact strandCount_mul_of_mem_parabolic v hp hq
  · intro h
    let J := levelParabolicSet fun x : Fin n => target ≤ (x : ℕ)
    let K := levelParabolicSet fun x : Fin n => source ≤ (x : ℕ)
    obtain ⟨p, d, q, hp, hq, hd', hd, rfl, -⟩ :=
      (permCoxeterSystem n).exists_length_additive_parabolic_double_factorization J K u
    obtain ⟨p', d', q', hp', hq', hd'', hd₂, rfl, -⟩ :=
      (permCoxeterSystem n).exists_length_additive_parabolic_double_factorization J K v
    rw [strandCount_mul_of_mem_parabolic d hp hq, strandCount_mul_of_mem_parabolic d' hp' hq'] at h
    obtain rfl := eq_of_strandCount_eq_of_minimal hd hd' hd₂ hd'' h
    refine ⟨p * p'⁻¹, mul_mem hp (inv_mem hp'), q'⁻¹ * q, mul_mem (inv_mem hq') hq, ?_⟩
    group

private theorem card_twoBlockPartition_zero (cut : ℕ) :
    #{x : Fin n | twoBlockPartition n cut x = 0} = min n cut := by
  simpa [twoBlockPartition_apply] using (Fin.card_filter_val_lt (n := n) (m := cut))

private theorem card_twoBlockPartition_one (cut : ℕ) :
    #{x : Fin n | twoBlockPartition n cut x = 1} = n - min n cut := by
  simpa [twoBlockPartition_apply] using
    (Fin.card_filter_le_val n cut).trans (Nat.sub_eq_sub_min n cut)

/-- The count lies between the excess of target initial positions over source initial
positions and the smaller of the source final and target initial block sizes. -/
theorem strandCount_mem_Icc (w : Perm (Fin n)) (source target : ℕ) :
    w.strandCount source target ∈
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
  have hcount : M 1 0 = w.strandCount source target :=
    levelMatrix_twoBlockPartition_apply_one_zero w source target
  rw [Set.mem_Icc, ← hcount]
  exact ⟨by omega, le_min (by omega) (by omega)⟩

/-- Each feasible strand count is realized by a unique distinguished double-coset
representative. The lower bound is the excess of target initial positions over source
initial positions, and the upper bound is the smaller of the two interacting block sizes. -/
theorem existsUnique_isMinimalCosetRep_strandCount (source target c : ℕ)
    (hc : c ∈ Set.Icc (min n target - min n source) (min (n - min n source) (min n target))) :
    ∃! w : Perm (Fin n),
      (permCoxeterSystem n).IsMinimalCosetRep
        (levelParabolicSet fun x => source ≤ (x : ℕ)) w ∧
      (permCoxeterSystem n).IsMinimalCosetRep
        (levelParabolicSet fun x => target ≤ (x : ℕ)) w⁻¹ ∧
      w.strandCount source target = c := by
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
  have hs : w.strandCount source target = c := by
    rw [← levelMatrix_twoBlockPartition_apply_one_zero, hm]
    simp [M]
  have h₁ := (isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition source)).mpr hw
  have h₂ := (isMinimalCosetRep_levelParabolicSet_iff (monotone_twoBlockPartition target)).mpr hw'
  rw [levelParabolicSet_twoBlockPartition] at h₁ h₂
  refine ⟨w, ⟨h₁, h₂, hs⟩, ?_⟩
  rintro v ⟨hv, hv', hvcount⟩
  exact eq_of_strandCount_eq_of_minimal hv hv' h₁ h₂ (hvcount.trans hs.symm)

end Equiv.Perm
