/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.LinearAlgebra.Matrix.MaxPlus.Critical
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Examples for the convergence criterion

Max-plus matrices over `ℝ` that test the convergence criterion
`Matrix.eventually_eq_spectralProjector_iff`: the powers of an irreducible matrix with maximum
cycle mean `0` are eventually equal to its spectral projector if and only if its critical
cyclicity is `1`.

* `slowConvergence = [[-1/4, -1], [0, 0]]` is the matrix of Baccelli, Cohen, Olsder and Quadrat,
  Example 3.110, third item, with `η = 1/4`. It is irreducible, its only critical node is `1`, its
  critical cyclicity is `1`, and its spectral projector is `[[-1, -1], [0, 0]]`. The entry
  `(0, 0)` of its power `A ^ (k + 1)` is `max (-(k + 1) / 4) (-1)`, so the powers are the
  spectral projector exactly from `k = 4` on.
* `normalizedThree = [[0, -3, ε], [ε, ε, 2], [-1, ε, -2]]` is the irreducible matrix
  `irreducibleThree` with its maximum cycle mean `1` subtracted from every finite entry. Its only
  critical node is `0`, its powers are its spectral projector from `k = 4` on, and its third
  power differs from the spectral projector in the entry `(1, 2)` only. The criterion then gives
  the critical cyclicity `1`. The node `1` lies on no critical closed walk, so its period in the
  critical pattern is `0`, and the lcm of the periods over all nodes, rather than over the
  critical nodes, would be `0`.
* The spectral projector of the swap `[[ε, 0], [0, ε]]` has every entry `0`, while its powers
  alternate between `mpOne` and the swap: they are never the spectral projector, in accordance
  with its critical cyclicity `2`.
* `diag(-1, 0)` (Baccelli, Cohen, Olsder and Quadrat, Example 3.110, second item) has maximum
  cycle mean `0`, critical cyclicity `1` and spectral projector `diag(ε, 0)`, but its powers
  `diag(-k, 0)` are never the spectral projector: the irreducibility hypothesis of the criterion
  cannot be dropped.
* The matrix `bcoqExample` of Baccelli, Cohen, Olsder and Quadrat, Example 3.95, has eventually
  constant powers, so its critical cyclicity is `1` (`Matrix.criticalCyclicity_dvd`), as the gcds
  `1` of its two critical components predict.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Theorem 3.109, p. 149, and Example 3.110,
  p. 150.
* J. van der Woude and G. J. Olsder, On a proof of the general version of the spectral theorem in
  max-plus algebra, *Proceedings of the 44th IEEE Conference on Decision and Control*, 2005,
  Special case 5.3, p. 7807.
-/

public section

namespace TauCeti.MaxPlus.Examples

open Matrix Finset Filter

/-! ### Slow convergence -/

/-- The matrix `[[-1/4, -1], [0, 0]]` of Baccelli, Cohen, Olsder and Quadrat, Example 3.110,
third item, with `η = 1/4`. -/
noncomputable def slowConvergence : Matrix (Fin 2) (Fin 2) (WithBot ℝ) :=
  !![((-1 / 4 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ); 0, 0]

/-- Unfolds `slowConvergence`. -/
theorem slowConvergence_def : slowConvergence =
    !![((-1 / 4 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ); 0, 0] :=
  (rfl)

/-- The pattern of finite entries of `slowConvergence` is irreducible: every entry is finite. -/
theorem isIrreducible_mpPattern_slowConvergence : slowConvergence.mpPattern.IsIrreducible :=
  (isIrreducible_mpPattern_iff _).mpr fun i j ↦ ⟨1, one_pos, by
    fin_cases i <;> fin_cases j <;> simp [slowConvergence_def]⟩

/-- The vector `(-1, 0)` is an eigenvector of `slowConvergence` for the eigenvalue `0`. -/
theorem isEigenpair_slowConvergence :
    slowConvergence.IsEigenpair 0 ![((-1 : ℝ) : WithBot ℝ), 0] := by
  refine ⟨⟨1, by simp⟩, fun i ↦ ?_⟩
  fin_cases i <;>
    norm_num [mpMulVec_apply, slowConvergence_def, Finset.univ_fin2, ← WithBot.coe_zero,
      ← WithBot.coe_add]

/-- The maximum cycle mean of `slowConvergence` is `0`. -/
theorem isGreatest_cycleMeans_slowConvergence : IsGreatest slowConvergence.cycleMeans 0 :=
  isEigenpair_slowConvergence.isGreatest_cycleMeans fun i ↦ by fin_cases i <;> simp

/-- The powers of `slowConvergence`: the entry `(0, 0)` of `A ^ (k + 1)` is
`max (-(k + 1) / 4) (-1)`, and the other entries are those of `A`. -/
theorem mpPow_slowConvergence_succ (k : ℕ) : mpPow slowConvergence (k + 1) =
    !![((max (-(k + 1) / 4) (-1) : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ); 0, 0] := by
  induction k with
  | zero =>
    rw [zero_add, mpPow_one, slowConvergence_def]
    norm_num
  | succ k ih =>
    rw [mpPow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mpMul_apply, slowConvergence_def, Finset.univ_fin2, ← WithBot.coe_zero,
        ← WithBot.coe_add, -WithBot.coe_sup, ← WithBot.coe_max] <;>
      grind

/-- The Kleene plus of `slowConvergence` is the matrix itself: its square `[[-1/2, -1], [0, 0]]`
is smaller entrywise. -/
theorem kleenePlus_slowConvergence : kleenePlus slowConvergence = slowConvergence := by
  have hI : Icc 1 (Fintype.card (Fin 2)) = {1, 2} := by decide
  ext i j
  have h2 : mpPow slowConvergence 2 = _ := mpPow_slowConvergence_succ 1
  rw [kleenePlus_apply, hI, sup_insert, sup_singleton, h2, mpPow_one]
  fin_cases i <;> fin_cases j <;> norm_num [slowConvergence_def]

/-- The only critical node of `slowConvergence` is `1`: the diagonal of its Kleene plus is
`(-1/4, 0)`. -/
theorem isCriticalNode_slowConvergence_iff {i : Fin 2} :
    slowConvergence.IsCriticalNode i ↔ i = 1 := by
  rw [← kleenePlus_apply_self_eq_zero_iff isGreatest_cycleMeans_slowConvergence,
    kleenePlus_slowConvergence]
  fin_cases i <;> norm_num [slowConvergence_def, ← WithBot.coe_zero]

/-- The critical cyclicity of `slowConvergence` is `1`: the critical graph is the loop at `1`. -/
theorem criticalCyclicity_slowConvergence : slowConvergence.criticalCyclicity = 1 := by
  refine Nat.dvd_one.mp (criticalCyclicity_dvd_iff.mpr fun i hi ↦ ?_)
  obtain rfl := isCriticalNode_slowConvergence_iff.mp hi
  exact dvd_of_eq <| period_eq_one_of_pos <| criticalPattern_apply_pos_iff.mpr <|
    isCriticalArc_of_apply_add_mpPow_nonneg isGreatest_cycleMeans_slowConvergence.2 (l := 0)
      (by simp [slowConvergence_def])

/-- The spectral projector of `slowConvergence` is `[[-1, -1], [0, 0]]`. -/
theorem spectralProjector_slowConvergence : spectralProjector slowConvergence =
    !![((-1 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ); 0, 0] := by
  classical
  have hfilter : univ.filter slowConvergence.IsCriticalNode = {1} := by
    ext i
    simp [isCriticalNode_slowConvergence_iff]
  ext j l
  rw [spectralProjector_apply, hfilter, sup_singleton, kleenePlus_slowConvergence]
  fin_cases j <;> fin_cases l <;> simp [slowConvergence_def]

/-- The powers of `slowConvergence` are its spectral projector exactly from the exponent `4` on:
for `1 ≤ k ≤ 3` the entry `(0, 0)` of `A ^ k` is `-k / 4`, not `-1`, and `A ^ 0 = mpOne` has the
entry `⊥` at `(0, 1)`. -/
theorem mpPow_slowConvergence_eq_spectralProjector_iff {k : ℕ} :
    mpPow slowConvergence k = spectralProjector slowConvergence ↔ 4 ≤ k := by
  rw [spectralProjector_slowConvergence]
  rcases k with _ | k
  · exact iff_of_false (fun h ↦ by simpa using congrFun₂ h 0 1) (by omega)
  rw [mpPow_slowConvergence_succ]
  constructor
  · intro h
    have h00 := congrFun₂ h 0 0
    simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one, WithBot.coe_inj] at h00
    by_contra hk
    have : (k : ℝ) + 1 < 4 := by exact_mod_cast (by omega : k + 1 < 4)
    rw [max_eq_left (by linarith)] at h00
    linarith
  · intro hk
    have : (4 : ℝ) ≤ k + 1 := by exact_mod_cast hk
    rw [max_eq_right (by linarith)]

/-- The convergence criterion `Matrix.eventually_eq_spectralProjector_iff` predicts, from the
critical cyclicity `1`, the eventual equality of the powers of `slowConvergence` with its
spectral projector. -/
example : ∀ᶠ k in atTop, mpPow slowConvergence k = spectralProjector slowConvergence :=
  (eventually_eq_spectralProjector_iff isGreatest_cycleMeans_slowConvergence
    isIrreducible_mpPattern_slowConvergence).mpr criticalCyclicity_slowConvergence

/-! ### A normalized irreducible three-index matrix -/

/-- The matrix `irreducibleThree` with its maximum cycle mean `1` subtracted from every finite
entry. -/
def normalizedThree : Matrix (Fin 3) (Fin 3) (WithBot ℝ) :=
  irreducibleThree.map (· + ((-1 : ℝ) : WithBot ℝ))

/-- Unfolds `normalizedThree`. -/
theorem normalizedThree_def :
    normalizedThree = irreducibleThree.map (· + ((-1 : ℝ) : WithBot ℝ)) :=
  (rfl)

/-- The entries of `normalizedThree`: `[[0, -3, ε], [ε, ε, 2], [-1, ε, -2]]`. -/
theorem normalizedThree_eq : normalizedThree =
    !![0, ((-3 : ℝ) : WithBot ℝ), ⊥;
      ⊥, ⊥, 2;
      ((-1 : ℝ) : WithBot ℝ), ⊥, ((-2 : ℝ) : WithBot ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizedThree_def, irreducibleThree_def, ← WithBot.coe_one, ← WithBot.coe_ofNat,
      ← WithBot.coe_zero, ← WithBot.coe_add] <;>
    first
    | (rw [← WithBot.coe_one, ← WithBot.coe_add]; norm_num)
    | (rw [← WithBot.coe_ofNat, ← WithBot.coe_add]; norm_num)

/-- The pattern of finite entries of `normalizedThree` is irreducible. -/
theorem isIrreducible_mpPattern_normalizedThree : normalizedThree.mpPattern.IsIrreducible := by
  rw [normalizedThree_def, mpPattern_map_add]
  exact isIrreducible_mpPattern_irreducibleThree

/-- The maximum cycle mean of `normalizedThree` is `0`. -/
theorem isGreatest_cycleMeans_normalizedThree : IsGreatest normalizedThree.cycleMeans 0 :=
  isGreatest_cycleMeans_map_add_neg isGreatest_cycleMeans_irreducibleThree

/-- The second power of `normalizedThree`. -/
theorem mpPow_normalizedThree_two : mpPow normalizedThree 2 =
    !![0, ((-3 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ);
      1, ⊥, 0;
      ((-1 : ℝ) : WithBot ℝ), ((-4 : ℝ) : WithBot ℝ), ((-4 : ℝ) : WithBot ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpPow_succ, mpMul_apply, normalizedThree_eq, Fin.univ_succ, ← WithBot.coe_one,
      ← WithBot.coe_ofNat, ← WithBot.coe_zero, ← WithBot.coe_add] <;> norm_num

/-- The third power of `normalizedThree`. -/
theorem mpPow_normalizedThree_three : mpPow normalizedThree 3 =
    !![0, ((-3 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ);
      1, ((-2 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ);
      ((-1 : ℝ) : WithBot ℝ), ((-4 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ)] := by
  rw [mpPow_succ, mpPow_normalizedThree_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpMul_apply, normalizedThree_eq, Fin.univ_succ, ← WithBot.coe_one,
      ← WithBot.coe_ofNat, ← WithBot.coe_zero, ← WithBot.coe_add] <;> norm_num

/-- The Kleene plus of `normalizedThree`. -/
theorem kleenePlus_normalizedThree : kleenePlus normalizedThree =
    !![0, ((-3 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ);
      1, ((-2 : ℝ) : WithBot ℝ), 2;
      ((-1 : ℝ) : WithBot ℝ), ((-4 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ)] := by
  have hI : Icc 1 (Fintype.card (Fin 3)) = {1, 2, 3} := by decide
  ext i j
  rw [kleenePlus_apply, hI]
  simp only [sup_insert, sup_singleton, mpPow_one, mpPow_normalizedThree_three,
    mpPow_normalizedThree_two]
  fin_cases i <;> fin_cases j <;> norm_num [normalizedThree_eq]

/-- The only critical node of `normalizedThree` is `0`, the node of the loop of weight `0`: the
diagonal of its Kleene plus is `(0, -2, -2)`. -/
theorem isCriticalNode_normalizedThree_iff {i : Fin 3} :
    normalizedThree.IsCriticalNode i ↔ i = 0 := by
  rw [← kleenePlus_apply_self_eq_zero_iff isGreatest_cycleMeans_normalizedThree,
    kleenePlus_normalizedThree]
  fin_cases i <;> norm_num [← WithBot.coe_zero]

/-- The spectral projector of `normalizedThree`: the sum of its Kleene-plus column and row at the
critical node `0`. -/
theorem spectralProjector_normalizedThree : spectralProjector normalizedThree =
    !![0, ((-3 : ℝ) : WithBot ℝ), ((-1 : ℝ) : WithBot ℝ);
      1, ((-2 : ℝ) : WithBot ℝ), 0;
      ((-1 : ℝ) : WithBot ℝ), ((-4 : ℝ) : WithBot ℝ), ((-2 : ℝ) : WithBot ℝ)] := by
  classical
  have hfilter : univ.filter normalizedThree.IsCriticalNode = {0} := by
    ext i
    simp [isCriticalNode_normalizedThree_iff]
  ext j l
  rw [spectralProjector_apply, hfilter, sup_singleton, kleenePlus_normalizedThree]
  fin_cases j <;> fin_cases l <;>
    norm_num [← WithBot.coe_one, ← WithBot.coe_ofNat, ← WithBot.coe_zero,
      ← WithBot.coe_add] <;>
    norm_cast

/-- The third power of `normalizedThree` agrees with its spectral projector except in the entry
`(1, 2)`, where it is `-2` instead of `0`. -/
theorem mpPow_normalizedThree_three_apply_eq_spectralProjector_iff {i j : Fin 3} :
    mpPow normalizedThree 3 i j = spectralProjector normalizedThree i j ↔
      ¬(i = 1 ∧ j = 2) := by
  rw [mpPow_normalizedThree_three, spectralProjector_normalizedThree]
  fin_cases i <;> fin_cases j <;> norm_num [← WithBot.coe_zero]

/-- Right multiplication by `normalizedThree` fixes its spectral projector. -/
theorem mpMul_spectralProjector_normalizedThree :
    mpMul (spectralProjector normalizedThree) normalizedThree =
      spectralProjector normalizedThree := by
  rw [spectralProjector_normalizedThree]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpMul_apply, normalizedThree_eq, Fin.univ_succ, ← WithBot.coe_one,
      ← WithBot.coe_ofNat, ← WithBot.coe_zero, ← WithBot.coe_add] <;> norm_num

/-- The fourth power of `normalizedThree` is its spectral projector. -/
theorem mpPow_normalizedThree_four :
    mpPow normalizedThree 4 = spectralProjector normalizedThree := by
  rw [mpPow_succ, mpPow_normalizedThree_three, spectralProjector_normalizedThree]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mpMul_apply, normalizedThree_eq, Fin.univ_succ, ← WithBot.coe_one,
      ← WithBot.coe_ofNat, ← WithBot.coe_zero, ← WithBot.coe_add] <;> norm_num

/-- The powers of `normalizedThree` are its spectral projector exactly from the exponent `4` on.
Below `4`, the powers have the entry `⊥` at `(0, 1)`, `(0, 2)` and `(1, 1)`, and the entry `-2`
instead of `0` at `(1, 2)`. -/
theorem mpPow_normalizedThree_eq_spectralProjector_iff {k : ℕ} :
    mpPow normalizedThree k = spectralProjector normalizedThree ↔ 4 ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hk
    interval_cases k
    · simpa [spectralProjector_normalizedThree] using congrFun₂ h 0 1
    · have h02 := congrFun₂ h 0 2
      rw [mpPow_one, spectralProjector_normalizedThree, normalizedThree_eq] at h02
      simp at h02
    · simpa [mpPow_normalizedThree_two, spectralProjector_normalizedThree] using congrFun₂ h 1 1
    · exact mpPow_normalizedThree_three_apply_eq_spectralProjector_iff.mp (congrFun₂ h 1 2)
        ⟨rfl, rfl⟩
  · induction k, hk using Nat.le_induction with
    | base => exact mpPow_normalizedThree_four
    | succ k _ ih => rw [mpPow_succ, ih, mpMul_spectralProjector_normalizedThree]

/-- The critical cyclicity of `normalizedThree` is `1`, by the convergence criterion
`Matrix.eventually_eq_spectralProjector_iff`: its powers are eventually its spectral
projector. -/
theorem criticalCyclicity_normalizedThree : normalizedThree.criticalCyclicity = 1 :=
  (eventually_eq_spectralProjector_iff isGreatest_cycleMeans_normalizedThree
    isIrreducible_mpPattern_normalizedThree).mp
      (eventually_atTop.mpr ⟨4, fun _ ↦ mpPow_normalizedThree_eq_spectralProjector_iff.mpr⟩)

/-- The critical cyclicity of `irreducibleThree` is `1`. -/
theorem criticalCyclicity_irreducibleThree : irreducibleThree.criticalCyclicity = 1 :=
  (criticalCyclicity_map_add (-1)).symm.trans criticalCyclicity_normalizedThree

/-- The only critical node of `irreducibleThree` is `0`, the node of its loop of weight `1`. -/
theorem isCriticalNode_irreducibleThree_iff {i : Fin 3} :
    irreducibleThree.IsCriticalNode i ↔ i = 0 :=
  (isCriticalNode_map_add_iff (-1)).symm.trans isCriticalNode_normalizedThree_iff

/-- The node `1` of `irreducibleThree` lies on no critical closed walk, so its period in the
critical pattern is the gcd `0` of the empty set. -/
theorem period_criticalPattern_irreducibleThree_one :
    irreducibleThree.criticalPattern.period 1 = 0 := by
  refine period_eq_zero_iff.mpr (Set.eq_empty_of_forall_notMem fun k hk ↦ ?_)
  obtain ⟨hk0, hpos⟩ := mem_returnLengths.mp hk
  exact absurd (isCriticalNode_irreducibleThree_iff.mp
    (isCriticalNode_of_pow_criticalPattern_apply_pos hk0.ne' hpos)) (by decide)

/-- The lcm of the periods in the critical pattern of `irreducibleThree` over all nodes, rather
than over the critical nodes as in `Matrix.criticalCyclicity`, is `0`. -/
example : (univ : Finset (Fin 3)).lcm irreducibleThree.criticalPattern.period = 0 :=
  Finset.lcm_eq_zero_iff.mpr ⟨1, mem_univ _, period_criticalPattern_irreducibleThree_one⟩

/-! ### The swap -/

/-- Every entry of the spectral projector of the swap is `0`. -/
theorem spectralProjector_swap_apply (j l : Fin 2) : spectralProjector swap j l = 0 := by
  classical
  have hfilter : univ.filter swap.IsCriticalNode = univ := by
    ext i
    simpa using isCriticalNode_iff.mpr ⟨i + 1, isCriticalArc_swap_iff.mpr (by
      fin_cases i <;> decide)⟩
  rw [spectralProjector_apply, hfilter]
  simpa using sup_const univ_nonempty (0 : WithBot ℝ)

/-- No power of the swap is its spectral projector: the even powers are `mpOne`, with the entry
`⊥` at `(0, 1)`, and the odd powers are the swap, with the entry `⊥` at `(0, 0)`. -/
theorem mpPow_swap_ne_spectralProjector (k : ℕ) : mpPow swap k ≠ spectralProjector swap := by
  intro h
  have h01 := congrFun₂ h 0 1
  have h00 := congrFun₂ h 0 0
  rw [mpPow_swap, spectralProjector_swap_apply] at h01 h00
  split_ifs at h01 h00 <;> simp_all

/-- The convergence criterion `Matrix.eventually_eq_spectralProjector_iff` predicts, from the
critical cyclicity `2`, that the powers of the swap are not eventually its spectral projector. -/
example : ¬∀ᶠ k in atTop, mpPow swap k = spectralProjector swap := by
  rw [eventually_eq_spectralProjector_iff isGreatest_cycleMeans_swap isIrreducible_mpPattern_swap,
    criticalCyclicity_swap]
  decide

/-! ### The irreducibility hypothesis -/

/-- If `a ≤ 0` and `b ≤ 0`, the Kleene plus of `diagTwo a b` is the matrix itself: its square
`diag(2 * a, 2 * b)` is smaller entrywise. -/
theorem kleenePlus_diagTwo {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    kleenePlus (diagTwo a b) = diagTwo a b := by
  have hI : Icc 1 (Fintype.card (Fin 2)) = {1, 2} := by decide
  ext i j
  rw [kleenePlus_apply, hI, sup_insert, sup_singleton, mpPow_diagTwo, mpPow_diagTwo]
  fin_cases i <;> fin_cases j <;> simp [diagTwo_def, -WithBot.coe_mul] <;> linarith

/-- The spectral projector of `diag(-1, 0)` is `diag(ε, 0)`. -/
theorem spectralProjector_diagTwo_neg_one_zero :
    spectralProjector (diagTwo (-1) 0) = !![⊥, ⊥; ⊥, 0] := by
  classical
  have hfilter : univ.filter (diagTwo (-1) 0).IsCriticalNode = {1} := by
    ext i
    simp [isCriticalNode_diagTwo_iff (by norm_num : (-1 : ℝ) < 0)]
  ext j l
  rw [spectralProjector_apply, hfilter, sup_singleton, kleenePlus_diagTwo (by norm_num) le_rfl]
  fin_cases j <;> fin_cases l <;> simp [diagTwo_def]

/-- No power `diag(-k, 0)` of `diag(-1, 0)` is its spectral projector `diag(ε, 0)`. -/
theorem mpPow_diagTwo_neg_one_zero_ne_spectralProjector (k : ℕ) :
    mpPow (diagTwo (-1) 0) k ≠ spectralProjector (diagTwo (-1) 0) := by
  intro h
  have h00 := congrFun₂ h 0 0
  rw [mpPow_diagTwo, spectralProjector_diagTwo_neg_one_zero] at h00
  simp [diagTwo_def] at h00

/-- The matrix `diag(-1, 0)` has maximum cycle mean `0` and critical cyclicity `1`, but its powers
are not eventually its spectral projector: the irreducibility hypothesis of
`Matrix.eventually_eq_spectralProjector_iff` cannot be dropped. -/
example : IsGreatest (diagTwo (-1) 0).cycleMeans 0 ∧ (diagTwo (-1) 0).criticalCyclicity = 1 ∧
    ¬∀ᶠ k in atTop, mpPow (diagTwo (-1) 0) k = spectralProjector (diagTwo (-1) 0) :=
  ⟨isGreatest_cycleMeans_diagTwo (by norm_num), criticalCyclicity_diagTwo _ _,
    fun h ↦ h.exists.elim mpPow_diagTwo_neg_one_zero_ne_spectralProjector⟩

/-- The finite entry `(1, 1)` of the spectral projector of `diag(-1, 0)` is eventually the
corresponding entry of its powers, as `Matrix.eventually_mpPow_apply_eq_spectralProjector`
predicts without irreducibility. -/
example :
    ∀ᶠ k in atTop, mpPow (diagTwo (-1) 0) k 1 1 = spectralProjector (diagTwo (-1) 0) 1 1 :=
  eventually_mpPow_apply_eq_spectralProjector (isGreatest_cycleMeans_diagTwo (by norm_num))
    (criticalCyclicity_diagTwo _ _) (by simp [spectralProjector_diagTwo_neg_one_zero])

/-! ### The critical cyclicity of the matrix of Baccelli, Cohen, Olsder and Quadrat -/

/-- The critical cyclicity of `bcoqExample` is `1`: its powers are constant from the exponent `3`
on, so `1` is an eventual period (`Matrix.criticalCyclicity_dvd`). -/
theorem criticalCyclicity_bcoqExample : bcoqExample.criticalCyclicity = 1 :=
  Nat.dvd_one.mp <| criticalCyclicity_dvd (p := 1) (μ := 0) <|
    eventually_atTop.mpr ⟨3, fun k hk ↦ by
      rw [bcoqExample.mpPow_add_eq_of_le mpPow_bcoqExample_four hk]
      ext
      simp⟩

end TauCeti.MaxPlus.Examples
