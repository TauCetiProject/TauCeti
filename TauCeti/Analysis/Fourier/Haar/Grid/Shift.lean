/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Average
public import TauCeti.Analysis.Fourier.Haar.BlockShift
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Nat.Log
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Lebesgue.AffineLine

/-!
# Haar shifts on dyadic grids of the line

A dyadic grid of the line with top cells `[a + L q, a + L (q + 1))`, `q : ℤ`, refines each top
cell into its dyadic subcells of lengths `L / 2 ^ ℓ`. On the generation of length `L / 2 ^ ℓ`,
a Haar shift replaces the Haar coefficient of each cell by a fixed bounded combination of the
Haar steps `t ↦ haarStep (2 ^ d * t - i)` of depth `d`. After the affine change of variables
taking a top cell to the unit interval, the first `N` generations of such a shift are a Haar
block shift of depth `d` in Bochner `Lᵖ([0, 1])`, which is bounded by the product of the lower
and upper real-sign randomized martingale constants. Since the top cells partition the line,
the same bound holds on the line, uniformly in the offset, the scale and the number of
generations.

The translated dyadic grids `randomDyadicOffset ω` are nested, so every finite set of their
generations lies on such a fixed grid. Hence finite sums of random-grid Haar shifts are bounded
by the same constant for every grid, which is the martingale input for averaging these shifts
into dyadic convolutions.

## Main results

* `TauCeti.unitInterval.haarFun_two_pow_add_eq_haarStep`: away from `1`, the unit-interval
  Haar function numbered `2 ^ ℓ + i` is a translated dilate of the Haar step.
* `TauCeti.eLpNorm_sum_haarShiftGeneration_le`: the bound for finitely many generations of a
  fixed dyadic grid of the line.
* `TauCeti.eLpNorm_sum_randomHaarShiftGeneration_le`: the bound for consecutive generations of
  a random dyadic grid, for every realization of the grid digits.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (dyadic shifts on translated grids of the line).
-/

public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal unitInterval

namespace TauCeti

namespace unitInterval

/-- Away from the right endpoint, the unit-interval Haar function numbered `2 ^ ℓ + i`,
`i < 2 ^ ℓ`, is the Haar step translated and dilated to the cell
`[i / 2 ^ ℓ, (i + 1) / 2 ^ ℓ)`. -/
theorem haarFun_two_pow_add_eq_haarStep {ℓ i : ℕ} (hi : i < 2 ^ ℓ) {t : I}
    (ht : (t : ℝ) < 1) : haarFun (2 ^ ℓ + i) t = haarStep (2 ^ ℓ * t - i) := by
  have e0 : 2 * (2 ^ ℓ + i) = 2 ^ (ℓ + 1) + 2 * i := by ring
  have h0 := mem_dyadicCell_two_pow_add_iff (k := ℓ + 1) (i := 2 * i)
    (by rw [pow_succ]; omega) ht
  have h1 := mem_dyadicCell_two_pow_add_iff (k := ℓ + 1) (i := 2 * i + 1)
    (by rw [pow_succ]; omega) ht
  rw [haarFun_of_ne_zero (by positivity), Pi.sub_apply, e0, add_assoc]
  simp only [Set.indicator, Pi.one_apply]
  have hpow : (2 : ℝ) ^ (ℓ + 1) = 2 * 2 ^ ℓ := pow_succ' 2 ℓ
  simp only [h0, h1, haarStep_apply, hpow]
  push_cast
  split_ifs <;> grind

end unitInterval

open _root_.TauCeti.unitInterval

section Generator

variable {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ}

/-- On the cell numbered `2 ^ ℓ + i` of the unit interval, a combination of the Haar steps of
depth `d` rescaled to that cell is the corresponding Haar block generator, with the
combination repeated periodically along the descendants. -/
private theorem eq_haarBlockGenerator
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    {ℓ i : ℕ} (hi : i < 2 ^ ℓ) {t : I} (ht : (t : ℝ) < 1) :
    k (2 ^ ℓ * t - i) = haarBlockGenerator d (fun j ↦ c (j % 2 ^ d)) (2 ^ ℓ + i - 1) t := by
  have hpos := Nat.one_le_two_pow (n := ℓ)
  have h1 : 2 ^ ℓ + i - 1 + 1 = 2 ^ ℓ + i := by omega
  have h2 : 2 ^ ℓ + i - 1 + 2 = 2 ^ ℓ + i + 1 := by omega
  rw [haarBlockGenerator_def, h1, h2, mul_add_one, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left, hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  have hlt : 2 ^ d * i + j < 2 ^ (d + ℓ) := by
    rw [pow_add]
    nlinarith
  have hmod : (2 ^ d * (2 ^ ℓ + i) + j) % 2 ^ d = j := by
    rw [mul_comm]
    exact Nat.mul_add_mod_of_lt hj
  have hidx : 2 ^ d * (2 ^ ℓ + i) + j = 2 ^ (d + ℓ) + (2 ^ d * i + j) := by
    rw [pow_add]
    ring
  rw [hmod, hidx, haarFun_two_pow_add_eq_haarStep hlt ht]
  congr 2
  push_cast
  ring

end Generator

section Line

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The integral of a translated dilate of the Haar step against a function on the line is the
integral of the corresponding unit-interval Haar function against its restriction. -/
private theorem integral_haarStep_smul_eq_integral_haarFun_smul {ℓ i : ℕ} (hi : i < 2 ^ ℓ)
    (G : ℝ → X) :
    ∫ u, haarStep (2 ^ ℓ * u - i) • G u = ∫ s : I, haarFun (2 ^ ℓ + i) s • G s := by
  have hzero (u : ℝ) (hu : u ∉ Icc (0 : ℝ) 1) : haarStep (2 ^ ℓ * u - i) • G u = 0 := by
    rw [haarStep_two_pow_mul_sub_eq_zero_of_notMem_Ico hi fun h ↦ hu (Ico_subset_Icc_self h),
      zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← integral_subtype measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [unitInterval.ae_coe_lt_one] with s hs
  rw [haarFun_two_pow_add_eq_haarStep hi hs]

variable {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ}

/-- On a top cell `[b, b + L)` of the grid, the generation of length `L / 2 ^ ℓ` of a Haar shift
of depth `d` is, after the affine change of variables to the unit interval, the generation of
level `ℓ` of the corresponding Haar block shift in the Haar coefficients of the rescaled input. -/
theorem haarShiftGeneration_eq_sum_haarBlockGenerator_smul_haarCoeff
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    {f : ℝ → X} {b L : ℝ} (hL : 0 < L) (ℓ : ℕ) {t : I} (ht : (t : ℝ) < 1)
    (hg : Integrable (fun s : I ↦ f (b + L * s))) :
    haarShiftGeneration k (fun y ↦ f (L / 2 ^ ℓ * y)) (b / (L / 2 ^ ℓ))
        ((b + L * t) / (L / 2 ^ ℓ)) =
      ∑ J ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)), haarBlockGenerator d (fun j ↦ c (j % 2 ^ d))
        (J - 1) t • haarCoeff (fun s : I ↦ f (b + L * s)) J := by
  have hpow : (0 : ℝ) < 2 ^ ℓ := by positivity
  have ht0 : (0 : ℝ) ≤ 2 ^ ℓ * t := mul_nonneg hpow.le t.property.1
  -- The cell of level `ℓ` containing `t`.
  set i₀ : ℕ := ⌊(2 : ℝ) ^ ℓ * t⌋₊ with hi₀_def
  have hi₀ : i₀ < 2 ^ ℓ := by
    rw [hi₀_def, Nat.floor_lt ht0]
    push_cast
    nlinarith [t.property.1]
  have hmem : t ∈ dyadicCell (2 ^ ℓ + i₀) :=
    (mem_dyadicCell_two_pow_add_iff hi₀ ht).2 ⟨Nat.floor_le ht0, Nat.lt_floor_add_one _⟩
  -- Only the term of that cell survives on the right.
  have hJ : 2 ^ ℓ + i₀ ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)) :=
    Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, by rw [pow_succ]; omega⟩
  rw [Finset.sum_eq_single_of_mem _ hJ fun J hJ' hne ↦ ?_]
  swap
  · have hlog (n : ℕ) (hn : n ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1))) : Nat.log 2 n = ℓ :=
      Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2
    have hnot : t ∉ dyadicCell (J - 1 + 1) := by
      rw [Nat.sub_add_cancel (Nat.one_le_two_pow.trans (Finset.mem_Ico.1 hJ').1)]
      exact Set.disjoint_left.1 (disjoint_dyadicCell ((hlog _ hJ).trans (hlog _ hJ').symm)
        (Ne.symm hne)) hmem
    rw [haarBlockGenerator_eq_zero_of_notMem _ _ _ hnot, zero_smul]
  -- The left side is the single term on that cell.
  rw [haarShiftGeneration_eq_haarShiftTerm_floor (support_subset_Ico_of_eq_sum_haarStep hk),
    haarShiftTerm_def, ← eq_haarBlockGenerator hk hi₀ ht]
  have harg : (b + L * t) / (L / 2 ^ ℓ) - b / (L / 2 ^ ℓ) = 2 ^ ℓ * t := by
    field_simp
    ring
  have hfloor : ⌊(b + L * t) / (L / 2 ^ ℓ) - b / (L / 2 ^ ℓ)⌋ = (i₀ : ℤ) := by
    rw [harg, hi₀_def, Int.natCast_floor_eq_floor ht0]
  rw [hfloor]
  congr 1
  · congr 1
    rw [← harg]
    push_cast
    ring
  -- The Haar coefficient, after the affine change of variables.
  have hint : ∫ s : I, haarFun (2 ^ ℓ + i₀) s • f (b + L * s) =
      ∫ u, haarStep (2 ^ ℓ * u - i₀) • f (b + L * u) :=
    (integral_haarStep_smul_eq_integral_haarFun_smul hi₀ (fun u ↦ f (b + L * u))).symm
  rw [haarCoeff_eq_integral hg.integrableOn (by positivity), volume_real_dyadicCell (by positivity),
    Nat.log_pow_add (by omega), inv_inv, hint,
    integral_eq_smul_integral_add_mul _ hpow (b / (L / 2 ^ ℓ))]
  congr 1
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [add_sub_add_left_eq_sub, Int.cast_natCast]
  congr 2
  field_simp

/-- On cell `q` of the grid with offset `a` and top length `L`, a single generation
of the shift is the corresponding Haar block sum on the rescaled unit interval. -/
theorem haarShiftGeneration_eq_sum_haarBlockGenerator_smul_haarCoeff_on_cell
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    {f : ℝ → X} {L : ℝ} (hL : 0 < L) (a : ℝ) (q : ℤ) (ℓ : ℕ)
    {t : I} (ht : (t : ℝ) < 1)
    (hg : Integrable (fun s : I ↦ f (a + q • L + L * s))) :
    haarShiftGeneration k (fun y ↦ f (L / 2 ^ ℓ * y))
      (a / (L / 2 ^ ℓ)) ((a + q • L + L * t) / (L / 2 ^ ℓ)) =
      ∑ J ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)), haarBlockGenerator d (fun j ↦ c (j % 2 ^ d))
        (J - 1) t • haarCoeff (fun s : I ↦ f (a + q • L + L * s)) J := by
  have hoff : a / (L / 2 ^ ℓ) =
      (a + q • L) / (L / 2 ^ ℓ) + ((-(2 ^ ℓ * q) : ℤ) : ℝ) := by
    simp only [zsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [hoff, haarShiftGeneration_add_intCast]
  exact haarShiftGeneration_eq_sum_haarBlockGenerator_smul_haarCoeff hk hL ℓ ht hg

/-- On a translated top cell, the shift generated by the Haar step at depth `ℓ`
is the ordinary level-`ℓ` Haar sum of the rescaled input on the unit interval. -/
theorem haarShiftGeneration_haarStep_eq_sum_haarFun_smul_haarCoeff_on_cell
    {f : ℝ → X} {L : ℝ} (hL : 0 < L) (a : ℝ) (q : ℤ) (ℓ : ℕ)
    {t : I} (ht : (t : ℝ) < 1)
    (hg : Integrable (fun s : I ↦ f (a + q • L + L * s))) :
    haarShiftGeneration haarStep (fun y ↦ f (L / 2 ^ ℓ * y))
      (a / (L / 2 ^ ℓ)) ((a + q • L + L * t) / (L / 2 ^ ℓ)) =
      ∑ J ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)), haarFun J t •
        haarCoeff (fun s : I ↦ f (a + q • L + L * s)) J := by
  rw [haarShiftGeneration_eq_sum_haarBlockGenerator_smul_haarCoeff_on_cell
    (d := 0) (c := fun _ ↦ 1) (k := haarStep) (by simp) hL a q ℓ ht hg]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [haarBlockGenerator_zero_depth, one_mul,
    Nat.sub_add_cancel (Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hJ).1)]

/-- On any top cell of a translated dyadic grid, the sum of the first `N` generations
is the corresponding unit-interval Haar block sum after rescaling the input to that cell. -/
theorem sum_haarShiftGeneration_eq_sum_sum_haarBlockGenerator_smul_haarCoeff
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    {f : ℝ → X} {L : ℝ} (hL : 0 < L) (a : ℝ) (q : ℤ) (N : ℕ)
    {t : I} (ht : (t : ℝ) < 1)
    (hg : Integrable (fun s : I ↦ f (a + q • L + L * s))) :
    (∑ ℓ ∈ Finset.range N, haarShiftGeneration k (fun y ↦ f (L / 2 ^ ℓ * y))
      (a / (L / 2 ^ ℓ)) ((a + q • L + L * t) / (L / 2 ^ ℓ))) =
      ∑ ℓ ∈ Finset.range N, ∑ J ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)),
        haarBlockGenerator d (fun j ↦ c (j % 2 ^ d)) (J - 1) t •
          haarCoeff (fun s : I ↦ f (a + q • L + L * s)) J := by
  exact Finset.sum_congr rfl fun ℓ _ ↦
    haarShiftGeneration_eq_sum_haarBlockGenerator_smul_haarCoeff_on_cell hk hL a q ℓ ht hg

/-- On a top cell, the first `N` generations of a line shift are the first `2 ^ N - 1`
terms of the ordered block martingale on the unit interval. -/
theorem sum_haarShiftGeneration_eq_sum_range_haarBlockGenerator_smul_haarCoeff
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    {f : ℝ → X} {L : ℝ} (hL : 0 < L) (a : ℝ) (q : ℤ) (N : ℕ)
    {t : I} (ht : (t : ℝ) < 1)
    (hg : Integrable (fun s : I ↦ f (a + q • L + L * s))) :
    (∑ ℓ ∈ Finset.range N, haarShiftGeneration k (fun y ↦ f (L / 2 ^ ℓ * y))
      (a / (L / 2 ^ ℓ)) ((a + q • L + L * t) / (L / 2 ^ ℓ))) =
      ∑ n ∈ Finset.range (2 ^ N - 1), haarBlockGenerator d (fun j ↦ c (j % 2 ^ d)) n t •
        haarCoeff (fun s : I ↦ f (a + q • L + L * s)) (n + 1) := by
  rw [sum_haarShiftGeneration_eq_sum_sum_haarBlockGenerator_smul_haarCoeff hk hL a q N ht hg]
  let F := fun J : ℕ ↦ haarBlockGenerator d (fun j ↦ c (j % 2 ^ d)) (J - 1) t •
    haarCoeff (fun s : I ↦ f (a + q • L + L * s)) J
  have hsum : (∑ ℓ ∈ Finset.range N, ∑ J ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)), F J) =
      ∑ J ∈ Finset.Ico 1 (2 ^ N), F J := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by omega) (by omega))]
  refine hsum.trans ?_
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [F, add_comm 1 n, Nat.add_sub_cancel]

variable [CompleteSpace X] {p : ℝ≥0∞}

/-- **Haar shifts on a fixed dyadic grid of the line.** Let the top cells of the grid be
`[a + q L, a + (q + 1) L)`, `q : ℤ`. The sum of the first `N` generations, of lengths
`L / 2 ^ ℓ`, of a Haar shift whose generator is a combination with coefficients of modulus
at most one of the Haar steps of depth `d` is bounded on Bochner `Lᵖ(ℝ; X)` by the product
of the lower and upper real-sign randomized martingale constants. The bound is uniform in the
offset, the scale, the depth and the number of generations. -/
theorem eLpNorm_sum_haarShiftGeneration_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) {A B : ℝ≥0} (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X}
    (hf : MemLp f p volume) {L : ℝ} (hL : 0 < L) (a : ℝ) (N : ℕ) :
    eLpNorm (fun x ↦ ∑ ℓ ∈ Finset.range N,
      haarShiftGeneration k (fun y ↦ f (L / 2 ^ ℓ * y)) (a / (L / 2 ^ ℓ)) (x / (L / 2 ^ ℓ)))
        p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume := by
  set S : ℝ → X := fun x ↦ ∑ ℓ ∈ Finset.range N,
    haarShiftGeneration k (fun y ↦ f (L / 2 ^ ℓ * y)) (a / (L / 2 ^ ℓ)) (x / (L / 2 ^ ℓ))
  -- The top cells partition the line.
  rw [volume_eq_sum_restrict_Ico_add_zsmul a hL]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun q ↦ ?_
  -- On one top cell, transfer the unit-interval block shift bound.
  let φ : I → ℝ := fun s ↦ a + q • L + L * (s : ℝ)
  have hg : MemLp (f ∘ φ) p volume := (memLp_comp_unitInterval_add_mul_iff hL).2 (hf.restrict _)
  -- The shift sum on the cell is the unit-interval block shift.
  have hshift : ∀ᵐ s : I ∂volume, (S ∘ φ) s = ∑ i : Fin N,
      ∑ J ∈ Finset.Ico (2 ^ i.val) (2 ^ (i.val + 1)), haarBlockGenerator d
        (fun j ↦ c (j % 2 ^ d)) (J - 1) s • haarCoeff (f ∘ φ) J := by
    filter_upwards [unitInterval.ae_coe_lt_one] with s hs
    rw [Fin.sum_univ_eq_sum_range (fun ℓ ↦ ∑ J ∈ Finset.Ico (2 ^ ℓ) (2 ^ (ℓ + 1)),
      haarBlockGenerator d (fun j ↦ c (j % 2 ^ d)) (J - 1) s • haarCoeff (f ∘ φ) J) N]
    exact sum_haarShiftGeneration_eq_sum_sum_haarBlockGenerator_smul_haarCoeff
      hk hL a q N hs (hg.integrable hp)
  rw [← eLpNorm_comp_unitInterval_add_mul_le_mul_iff hL, eLpNorm_congr_ae hshift]
  exact unitInterval.eLpNorm_sum_sum_Ico_haarBlockGenerator_smul_haarCoeff_le N
    (τ := fun i ↦ 2 ^ i) (pow_right_monotone one_le_two) (by positivity)
    (r := d) (a := fun j ↦ c (j % 2 ^ d)) (fun j _ ↦ hc _ (Nat.mod_lt _ (by positivity)))
    hA hB hp hp_top hg

omit [CompleteSpace X] in
/-- A generation of a random dyadic grid lies on the grid whose top cells are the cells of any
coarser generation of the same grid. -/
theorem randomHaarShiftGeneration_eq_haarShiftGeneration (k : ℝ → ℝ) (f : ℝ → X)
    {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) (T : ℤ) (ℓ : ℕ) (x : ℝ) :
    randomHaarShiftGeneration k f r (T - ℓ) ω x =
      haarShiftGeneration k (fun y ↦ f ((2 : ℝ) ^ T * r / 2 ^ ℓ * y))
        (r * randomDyadicOffset ω T / ((2 : ℝ) ^ T * r / 2 ^ ℓ))
        (x / ((2 : ℝ) ^ T * r / 2 ^ ℓ)) := by
  have hlen : (2 : ℝ) ^ (T - ℓ) * r = (2 : ℝ) ^ T * r / 2 ^ ℓ := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
    ring
  obtain ⟨M, hM⟩ := exists_randomDyadicOffset_add_natCast ω (T - ℓ) ℓ
  rw [sub_add_cancel] at hM
  have hoff : r * randomDyadicOffset ω T / ((2 : ℝ) ^ T * r / 2 ^ ℓ) =
      randomDyadicOffset ω (T - ℓ) / (2 : ℝ) ^ (T - ℓ) + ((M : ℤ) : ℝ) := by
    rw [← hlen, hM, Int.cast_natCast]
    field_simp
  rw [randomHaarShiftGeneration_def, hlen, hoff, haarShiftGeneration_add_intCast]

omit [CompleteSpace X] in
/-- Read a scale window from coarse to fine on the fixed grid of its top generation.
With the upper cutoff fixed, the lower cutoff changes only the length of the partial sum. -/
theorem sum_randomHaarShiftGeneration_eq_sum_haarShiftGeneration (k : ℝ → ℝ) (f : ℝ → X)
    {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) (m n : ℤ) (x : ℝ) :
    (∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f r j ω x) =
      ∑ ℓ ∈ Finset.range (n - m).toNat,
        haarShiftGeneration k (fun y ↦ f ((2 : ℝ) ^ (n - 1) * r / 2 ^ ℓ * y))
          (r * randomDyadicOffset ω (n - 1) / ((2 : ℝ) ^ (n - 1) * r / 2 ^ ℓ))
          (x / ((2 : ℝ) ^ (n - 1) * r / 2 ^ ℓ)) := by
  have hw : Finset.Ico m n = Finset.Ioc (n - 1 - ↑(n - m).toNat) (n - 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hw, Finset.sum_Ioc_sub_eq_sum_range]
  exact Finset.sum_congr rfl fun ℓ _ ↦
    randomHaarShiftGeneration_eq_haarShiftGeneration k f hr ω (n - 1) ℓ x

/-- **Haar shifts on random dyadic grids of the line.** For every realization of the grid
digits and every scale `r > 0`, a finite sum of consecutive generations of a Haar shift whose
generator is a combination with coefficients of modulus at most one of the Haar steps of
depth `d` is bounded on Bochner `Lᵖ(ℝ; X)` by the product of the lower and upper real-sign
randomized martingale constants. -/
theorem eLpNorm_sum_randomHaarShiftGeneration_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) {A B : ℝ≥0} (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : ℝ → X}
    (hf : MemLp f p volume) {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) (m n : ℤ) :
    eLpNorm (fun x ↦ ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f r j ω x) p volume ≤
      (A * B : ℝ≥0) * eLpNorm f p volume := by
  simp_rw [sum_randomHaarShiftGeneration_eq_sum_haarShiftGeneration k f hr ω m n]
  exact eLpNorm_sum_haarShiftGeneration_le hk hc hA hB hp hp_top hf (by positivity) _ _

end Line

end TauCeti
