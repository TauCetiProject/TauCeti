/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction
public import TauCeti.Analysis.Fourier.Multiplier.TorusRestriction
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Displacement
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Transferring sharp dyadic step multipliers to the torus

Finite operator-valued linear combinations of sharp dyadic shell projections, with an optional
zero block, transfer from Euclidean space to torus polynomials with the same multiplier bound.
The periodic shells use symmetric absolute-value inequalities. A common dilation slightly
greater than one samples these values from the half-open Euclidean symbols, moving both signs
of boundary frequencies outside the smaller cube. Zero remains in the low cube. At every
sampled point the symbols are locally constant. The existing theorem
`TauCeti.FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le`
then transfers the bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.7, Theorems 5.7.10 and 5.7.12.
-/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal NNReal Topology

public section

namespace TauCeti

variable {d X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- The symmetric dyadic shells of the integer lattice, with the constant mode as block zero.
For a positive block index `k`, all coordinates have absolute value below `2^k`, and at least
one has absolute value at least `2^(k-1)`. -/
def dyadicTorusShell (k : ℕ) : Set (d → ℤ) :=
  if k = 0 then {0} else
    {n | (∀ i, |n i| < (2 : ℤ) ^ k) ∧ ∃ i, (2 : ℤ) ^ (k - 1) ≤ |n i|}

/-- Block zero consists precisely of the constant frequency. -/
@[simp]
theorem dyadicTorusShell_zero : dyadicTorusShell (d := d) 0 = {0} := by
  simp [dyadicTorusShell]

/-- Membership in a positive block is bounded above in every coordinate and below in at
least one coordinate. -/
@[simp]
theorem mem_dyadicTorusShell_succ {j : ℕ} {n : d → ℤ} :
    n ∈ dyadicTorusShell (j + 1) ↔
      (∀ i, |n i| < (2 : ℤ) ^ (j + 1)) ∧ ∃ i, (2 : ℤ) ^ j ≤ |n i| := by
  simp [dyadicTorusShell]

/-- Each positive block is the difference of two symmetric integer cubes. -/
theorem dyadicTorusShell_succ_eq_sdiff (j : ℕ) :
    dyadicTorusShell (d := d) (j + 1) =
      {n | ∀ i, |n i| < (2 : ℤ) ^ (j + 1)} \ {n | ∀ i, |n i| < (2 : ℤ) ^ j} := by
  ext n
  simp [dyadicTorusShell]

/-- The symmetric integer shells, including the zero block, are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicTorusShell :
    Pairwise (fun j k : ℕ ↦ Disjoint
      (dyadicTorusShell (d := d) j) (dyadicTorusShell k)) := by
  intro j k hjk
  wlog h : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (le_of_not_gt h) hjk.symm)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  apply Set.disjoint_left.mpr
  intro n hj hk
  obtain ⟨-, i, hi⟩ := mem_dyadicTorusShell_succ.mp hk
  cases j with
  | zero =>
    have hn : n = 0 := by simpa using hj
    subst n
    simpa using (pow_pos (by norm_num : (0 : ℤ) < 2) k).not_ge hi
  | succ j =>
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : j + 1 ≤ k)
    exact (not_lt_of_ge (hpow.trans hi)) ((mem_dyadicTorusShell_succ.mp hj).1 i)

/-- Every integer frequency lies in exactly one symmetric shell, including the zero block. -/
theorem existsUnique_mem_dyadicTorusShell [Finite d] (n : d → ℤ) :
    ∃! k, n ∈ dyadicTorusShell k := by
  classical
  have hex : ∃ k : ℕ, ∀ i, |n i| < (2 : ℤ) ^ k :=
    (eventually_all.mpr fun i ↦
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℤ) < 2)).eventually_gt_atTop
        |n i|).exists
  have hk : n ∈ dyadicTorusShell (Nat.find hex) := by
    cases heq : Nat.find hex with
    | zero =>
      have hn := Nat.find_spec hex
      rw [heq] at hn
      simpa [Int.abs_lt_one_iff, funext_iff] using hn
    | succ j =>
      apply mem_dyadicTorusShell_succ.mpr
      refine ⟨by simpa [heq] using Nat.find_spec hex, ?_⟩
      have hmin := Nat.find_min hex (by omega : j < Nat.find hex)
      simpa only [not_forall, not_lt] using hmin
  refine ⟨Nat.find hex, hk, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_dyadicTorusShell hne) hj hk

omit [CompleteSpace X] in
private theorem exists_one_lt_forall_eventuallyEq_dyadicFrequencyCubeProjectionSymbol [Finite d]
    (s : Finset (d → ℤ)) (K : Finset ℕ) :
    ∃ t : ℝ, 1 < t ∧ ∀ n ∈ s, ∀ k ∈ K,
      (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ) =ᶠ[𝓝 (t • latticePoint n)]
        fun _ ↦ {m : d → ℤ | ∀ i, |m i| < (2 : ℤ) ^ k}.indicator
          (fun _ ↦ ContinuousLinearMap.id ℂ X) n := by
  classical
  obtain ⟨t, ht, -, h⟩ := exists_one_lt_forall_eventually_mem_dyadicFrequencyCube_iff_abs_lt
    (s.image latticePoint) (K.image (fun k : ℕ ↦ (k : ℤ))) zero_lt_one
  refine ⟨t, ht, fun n hn k hk ↦ ?_⟩
  filter_upwards [h _ (Finset.mem_image_of_mem _ hn) _ (Finset.mem_image_of_mem _ hk)] with ξ hξ
  have hcast : (∀ i, |latticePoint n i| < (2 : ℝ) ^ (k : ℤ)) ↔
      ∀ i, |n i| < (2 : ℤ) ^ k := by
    simp only [latticePoint_apply, zpow_natCast]
    exact forall_congr' fun i ↦ by exact_mod_cast (Iff.rfl : |n i| < (2 : ℤ) ^ k ↔ _)
  simp only [dyadicFrequencyCubeProjectionSymbol_apply, hξ, hcast,
    Set.indicator_apply, Set.mem_ofPred_eq]

omit [CompleteSpace X] in
/-- One dilation makes the unit cube and each of finitely many shell symbols locally constant
at every occupied lattice frequency, with the symmetric torus block values. -/
theorem exists_one_lt_forall_eventuallyEq_dyadicFrequencyShellProjectionSymbol [Finite d]
    (s : Finset (d → ℤ)) (K : Finset ℕ) :
    ∃ t : ℝ, 1 < t ∧ ∀ n ∈ s,
      ((fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X 0 ξ) =ᶠ[𝓝 (t • latticePoint n)]
        fun _ ↦ (dyadicTorusShell 0).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) n) ∧
      ∀ j ∈ K,
        (fun ξ ↦ dyadicFrequencyShellProjectionSymbol X j ξ) =ᶠ[𝓝 (t • latticePoint n)]
          fun _ ↦ (dyadicTorusShell (j + 1)).indicator
            (fun _ ↦ ContinuousLinearMap.id ℂ X) n := by
  classical
  obtain ⟨t, ht, h⟩ :=
    exists_one_lt_forall_eventuallyEq_dyadicFrequencyCubeProjectionSymbol (X := X) s
      (insert 0 (K ∪ K.image (· + 1)))
  have hzero : {n : d → ℤ | ∀ i, |n i| < (2 : ℤ) ^ (0 : ℕ)} =
      dyadicTorusShell 0 := by
    ext n
    simp [Int.abs_lt_one_iff, funext_iff]
  refine ⟨t, ht, fun n hn ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
  · simpa only [Nat.cast_zero, hzero] using h n hn 0 (Finset.mem_insert_self _ _)
  · have houter := h n hn (j + 1) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))
    have hinner := h n hn j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj))
    filter_upwards [houter, hinner] with ξ houter hinner
    simp only [Nat.cast_add, Nat.cast_one] at houter
    rw [dyadicFrequencyShellProjectionSymbol_eq_sub]
    simp only [Pi.sub_apply, houter, hinner, dyadicTorusShell_succ_eq_sdiff]
    have hsub : {m : d → ℤ | ∀ i, |m i| < (2 : ℤ) ^ j} ⊆
        {m | ∀ i, |m i| < (2 : ℤ) ^ (j + 1)} := fun m hm i ↦
      (hm i).trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
    simp only [Set.indicator_sdiff hsub, Pi.sub_apply]

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem exists_one_lt_forall_eventuallyEq_dyadicTorusShell_sum [Finite d]
    (K : Finset ℕ) (a : ℕ → X →L[ℂ] Y) (a₀ : X →L[ℂ] Y) (s : Finset (d → ℤ)) :
    ∃ t : ℝ, 1 < t ∧ ∀ n ∈ s,
      (fun ξ ↦ a₀ ∘L dyadicFrequencyCubeProjectionSymbol X 0 ξ +
        ∑ j ∈ K, a j ∘L dyadicFrequencyShellProjectionSymbol X j ξ)
        =ᶠ[𝓝 (t • latticePoint n)] fun _ ↦
          a₀ ∘L (dyadicTorusShell 0).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) n +
            ∑ j ∈ K, a j ∘L (dyadicTorusShell (j + 1)).indicator
              (fun _ ↦ ContinuousLinearMap.id ℂ X) n := by
  classical
  obtain ⟨t, ht, h⟩ :=
    exists_one_lt_forall_eventuallyEq_dyadicFrequencyShellProjectionSymbol (X := X) s K
  refine ⟨t, ht, fun n hn ↦ ?_⟩
  filter_upwards [(h n hn).1, K.eventually_all.mpr (h n hn).2] with ξ h₀ hξ
  rw [h₀]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hξ j hj]

/-- A Euclidean multiplier bound for a finite combination of sharp dyadic shells and the
unit low-frequency cube holds with the same constant on torus polynomials, with symmetric
integer shells and a separate zero block. The coefficient `a j` acts on block `j + 1`.
The coefficients are continuous linear maps between complex Banach fibres.
Taking the low coefficient to be zero gives the homogeneous finite-shell statement. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_dyadicTorusShell_le [Fintype d]
    {K : Finset ℕ} {a : ℕ → X →L[ℂ] Y} {a₀ : X →L[ℂ] Y}
    (h : FourierMultiplierBound p (fun ξ : EuclideanSpace ℝ d ↦
      a₀ ∘L dyadicFrequencyCubeProjectionSymbol X 0 ξ +
        ∑ j ∈ K, a j ∘L dyadicFrequencyShellProjectionSymbol X j ξ) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (s : Finset (d → ℤ)) (c : (d → ℤ) → X) :
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t •
      (a₀ ((dyadicTorusShell 0).indicator c n) +
        ∑ j ∈ K, a j ((dyadicTorusShell (j + 1)).indicator c n)))
      p volume ≤ C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  classical
  obtain ⟨r, hr, hstep⟩ := exists_one_lt_forall_eventuallyEq_dyadicTorusShell_sum (X := X) K a a₀ s
  let A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r (zero_lt_one.trans hr).ne')
  have hcont (n : d → ℤ) (hn : n ∈ s) : ContinuousAt (fun ξ ↦
      (a₀ ∘L dyadicFrequencyCubeProjectionSymbol X 0 ξ +
        ∑ j ∈ K, a j ∘L dyadicFrequencyShellProjectionSymbol X j ξ) (c n))
      (r • latticePoint n) :=
    continuousAt_const.congr
      ((hstep n hn).fun_comp (fun T : X →L[ℂ] Y ↦ T (c n))).symm
  have hbound := h.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le hp hp_top
    A 0 s c (fun n hn ↦ by
      simpa [A] using (hcont n hn).tendsto_setAverage_ball_norm_sub volume)
  refine le_of_eq_of_le ?_ hbound
  congr 1
  funext t
  apply Finset.sum_congr rfl
  intro n hn
  simp only [A, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, add_zero,
    (hstep n hn).eq_of_nhds, add_apply, sum_apply, ContinuousLinearMap.comp_apply]
  congr 2
  · simp only [Set.indicator_apply]
    split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Set.indicator_apply]
    split_ifs <;> simp

end TauCeti
