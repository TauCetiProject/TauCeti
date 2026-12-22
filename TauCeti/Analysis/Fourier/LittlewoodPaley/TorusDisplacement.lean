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

Finite linear combinations of sharp dyadic shell projections, with an optional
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

variable {d X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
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

/-- Each positive block is the difference of two symmetric integer cubes. -/
@[simp]
theorem dyadicTorusShell_succ_eq_sdiff (j : ℕ) :
    dyadicTorusShell (d := d) (j + 1) =
      {n | ∀ i, |n i| < (2 : ℤ) ^ (j + 1)} \ {n | ∀ i, |n i| < (2 : ℤ) ^ j} := by
  ext n
  simp [dyadicTorusShell]

omit [CompleteSpace X] in
private theorem exists_dyadic_cube_dilation [Finite d]
    (s : Finset (d → ℤ)) (K : Finset ℕ) :
    ∃ t : ℝ, 1 < t ∧ ∀ n ∈ s, ∀ k ∈ K,
      (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X k ξ) =ᶠ[𝓝 (t • latticePoint n)]
        fun _ ↦ {m : d → ℤ | ∀ i, |m i| < (2 : ℤ) ^ k}.indicator
          (fun _ ↦ ContinuousLinearMap.id ℂ X) n := by
  classical
  obtain ⟨t, ht, -, h⟩ := exists_dyadicFrequencyCube_boundary_dilation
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
private theorem exists_dyadic_step_dilation [Finite d]
    (K : Finset ℕ) (a : ℕ → ℂ) (a₀ : ℂ) (s : Finset (d → ℤ)) :
    ∃ t : ℝ, 1 < t ∧ ∀ n ∈ s,
      (fun ξ ↦ a₀ • dyadicFrequencyCubeProjectionSymbol X 0 ξ +
        ∑ j ∈ K, a j • dyadicFrequencyShellProjectionSymbol X j ξ)
        =ᶠ[𝓝 (t • latticePoint n)] fun _ ↦
          a₀ • (dyadicTorusShell 0).indicator (fun _ ↦ ContinuousLinearMap.id ℂ X) n +
            ∑ j ∈ K, a j • (dyadicTorusShell (j + 1)).indicator
              (fun _ ↦ ContinuousLinearMap.id ℂ X) n := by
  classical
  obtain ⟨t, ht, h⟩ := exists_dyadic_cube_dilation (X := X) s
    (insert 0 (K ∪ K.image (· + 1)))
  have hzero : {n : d → ℤ | ∀ i, |n i| < (2 : ℤ) ^ (0 : ℕ)} =
      dyadicTorusShell 0 := by
    ext n
    simp [dyadicTorusShell, Int.abs_lt_one_iff, funext_iff]
  refine ⟨t, ht, fun n hn ↦ ?_⟩
  have hj := K.eventually_all.mpr fun j hj ↦
    (h n hn (j + 1) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))).and
    (h n hn j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj)))
  filter_upwards [h n hn 0 (Finset.mem_insert_self _ _), hj] with ξ h₀ hξ
  simp only [Nat.cast_zero] at h₀
  rw [h₀, hzero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have houter := (hξ j hj).1
  simp only [Nat.cast_add, Nat.cast_one] at houter
  rw [dyadicFrequencyShellProjectionSymbol_eq_sub]
  simp only [Pi.sub_apply, houter, (hξ j hj).2,
    dyadicTorusShell_succ_eq_sdiff]
  have hsub : {m : d → ℤ | ∀ i, |m i| < (2 : ℤ) ^ j} ⊆
      {m | ∀ i, |m i| < (2 : ℤ) ^ (j + 1)} := fun m hm i ↦
    (hm i).trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  simp only [Set.indicator_sdiff hsub, Pi.sub_apply]

/-- A Euclidean multiplier bound for a finite combination of sharp dyadic shells and the
unit low-frequency cube holds with the same constant on torus polynomials, with symmetric
integer shells and a separate zero block. The coefficient `a j` acts on block `j + 1`.
Taking the low coefficient to be zero gives the homogeneous finite-shell statement. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_dyadicTorusShell_le [Fintype d]
    {K : Finset ℕ} {a : ℕ → ℂ} {a₀ : ℂ}
    (h : FourierMultiplierBound p (fun ξ : EuclideanSpace ℝ d ↦
      a₀ • dyadicFrequencyCubeProjectionSymbol X 0 ξ +
        ∑ j ∈ K, a j • dyadicFrequencyShellProjectionSymbol X j ξ) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (s : Finset (d → ℤ)) (c : (d → ℤ) → X) :
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t •
      (a₀ • (dyadicTorusShell 0).indicator c n +
        ∑ j ∈ K, a j • (dyadicTorusShell (j + 1)).indicator c n))
      p volume ≤ C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  classical
  obtain ⟨r, hr, hstep⟩ := exists_dyadic_step_dilation (X := X) K a a₀ s
  let A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r (zero_lt_one.trans hr).ne')
  have hcont (n : d → ℤ) (hn : n ∈ s) : ContinuousAt (fun ξ ↦
      (a₀ • dyadicFrequencyCubeProjectionSymbol X 0 ξ +
        ∑ j ∈ K, a j • dyadicFrequencyShellProjectionSymbol X j ξ) (c n))
      (r • latticePoint n) :=
    continuousAt_const.congr
      ((hstep n hn).fun_comp (fun T : X →L[ℂ] X ↦ T (c n))).symm
  have hbound := h.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le hp hp_top
    A 0 s c (fun n hn ↦ by
      simpa [A] using (hcont n hn).tendsto_setAverage_ball_norm_sub volume)
  refine le_of_eq_of_le ?_ hbound
  congr 1
  funext t
  apply Finset.sum_congr rfl
  intro n hn
  simp only [A, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, add_zero,
    (hstep n hn).eq_of_nhds, add_apply, sum_apply, smul_apply]
  congr 2
  · simp only [Set.indicator_apply]
    split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Set.indicator_apply]
    split_ifs <;> simp

end TauCeti
