/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.BlockShift
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Convergence
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison

/-!
# Unconditional convergence of Haar block shifts

Replace every cancellative Haar function by a bounded real combination of its descendants at
one fixed depth. On a Banach space with finite upper and lower real-sign randomized
martingale bounds, this series converges unconditionally in Bochner `Lᵖ` for finite `p ≥ 1`.
Its sum on a mean-zero input has norm at most the product of those bounds times the input
norm, independently of the depth. The coefficients can vary between parent cells.

Depth zero includes the even Haar generator and depth one includes Petermichl's odd
generator. No reflexivity assumption or almost-everywhere convergence is used.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- The `Lᵖ` term obtained by replacing the Haar function at index `n + 1` by its
real descendant block generator and retaining its vector coefficient. -/
def haarBlockShiftTermLp (p : ℝ≥0∞) (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (z : E) :
    Lp E p (volume : Measure I) :=
  ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) z).comp_memLp'
    (memLp_haarBlockGenerator r a n p)).toLp (fun x ↦ haarBlockGenerator r a n x • z)

/-- The classical representative of a Haar block shift term. -/
theorem haarBlockShiftTermLp_ae_eq (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (z : E) :
    haarBlockShiftTermLp p r a n z =ᵐ[volume] fun x ↦ haarBlockGenerator r a n x • z :=
  MemLp.coeFn_toLp _

/-- A finite sum of block shift terms is represented by the finite sum of their
classical representatives. -/
theorem sum_haarBlockShiftTermLp_ae_eq (r : ℕ) (a : ℕ → ℝ) (s : Finset ℕ) (z : ℕ → E) :
    (∑ n ∈ s, haarBlockShiftTermLp p r a n (z n)) =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, haarBlockGenerator r a n x • z n := by
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun n ↦ haarBlockShiftTermLp p r a n (z n)),
    ae_all_iff.mpr (fun n ↦ haarBlockShiftTermLp_ae_eq (p := p) r a n (z n))] with x hx h
  exact hx.trans (Finset.sum_congr rfl fun n _ ↦ h n)

/-- A zero vector coefficient gives a zero block shift term. -/
@[simp]
theorem haarBlockShiftTermLp_zero (r : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    haarBlockShiftTermLp p r a n (0 : E) = 0 := by
  apply Lp.ext
  filter_upwards [haarBlockShiftTermLp_ae_eq (p := p) r a n (0 : E),
    Lp.coeFn_zero E p volume] with x hx hz
  rw [hx, hz]; simp

/-- Block shift terms preserve addition of vector coefficients. -/
@[simp]
theorem haarBlockShiftTermLp_add (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (z w : E) :
    haarBlockShiftTermLp p r a n (z + w) =
      haarBlockShiftTermLp p r a n z + haarBlockShiftTermLp p r a n w := by
  apply Lp.ext
  filter_upwards [haarBlockShiftTermLp_ae_eq (p := p) r a n (z + w),
    haarBlockShiftTermLp_ae_eq (p := p) r a n z,
    haarBlockShiftTermLp_ae_eq (p := p) r a n w,
    Lp.coeFn_add (haarBlockShiftTermLp p r a n z) (haarBlockShiftTermLp p r a n w)]
    with x hzw hz hw hadd
  rw [hadd, Pi.add_apply, hzw, hz, hw, smul_add]

/-- Block shift terms preserve real scalar multiplication of vector coefficients. -/
@[simp]
theorem haarBlockShiftTermLp_smul (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (b : ℝ) (z : E) :
    haarBlockShiftTermLp p r a n (b • z) = b • haarBlockShiftTermLp p r a n z := by
  apply Lp.ext
  filter_upwards [haarBlockShiftTermLp_ae_eq (p := p) r a n (b • z),
    haarBlockShiftTermLp_ae_eq (p := p) r a n z,
    Lp.coeFn_smul b (haarBlockShiftTermLp p r a n z)] with x hbz hz hsmul
  rw [hsmul, Pi.smul_apply, hbz, hz, smul_comm]

/-- Negating a vector coefficient negates its block shift term. -/
@[simp]
theorem haarBlockShiftTermLp_neg (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (z : E) :
    haarBlockShiftTermLp p r a n (-z) = -haarBlockShiftTermLp p r a n z := by
  simpa using haarBlockShiftTermLp_smul (p := p) r a n (-1) z

/-- Block shift terms preserve subtraction of vector coefficients. -/
@[simp]
theorem haarBlockShiftTermLp_sub (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (z w : E) :
    haarBlockShiftTermLp p r a n (z - w) =
      haarBlockShiftTermLp p r a n z - haarBlockShiftTermLp p r a n w := by
  simp [sub_eq_add_neg]

/-- Block shift terms preserve addition of descendant coefficients. -/
@[simp]
theorem haarBlockShiftTermLp_add_coeff (r : ℕ) (a b : ℕ → ℝ) (n : ℕ) (z : E) :
    haarBlockShiftTermLp p r (a + b) n z =
      haarBlockShiftTermLp p r a n z + haarBlockShiftTermLp p r b n z := by
  apply Lp.ext
  filter_upwards [haarBlockShiftTermLp_ae_eq (p := p) r (a + b) n z,
    haarBlockShiftTermLp_ae_eq (p := p) r a n z,
    haarBlockShiftTermLp_ae_eq (p := p) r b n z,
    Lp.coeFn_add (haarBlockShiftTermLp p r a n z) (haarBlockShiftTermLp p r b n z)]
    with x hab ha hb hadd
  rw [hadd, Pi.add_apply, hab, ha, hb]
  simp [add_smul]

/-- Block shift terms preserve real scalar multiplication of descendant coefficients. -/
@[simp]
theorem haarBlockShiftTermLp_smul_coeff (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (b : ℝ) (z : E) :
    haarBlockShiftTermLp p r (b • a) n z = b • haarBlockShiftTermLp p r a n z := by
  apply Lp.ext
  filter_upwards [haarBlockShiftTermLp_ae_eq (p := p) r (b • a) n z,
    haarBlockShiftTermLp_ae_eq (p := p) r a n z,
    Lp.coeFn_smul b (haarBlockShiftTermLp p r a n z)] with x hba ha hsmul
  simp [hsmul, hba, ha, smul_smul]

variable [CompleteSpace E] [Fact (1 ≤ p)] {r : ℕ} {a : ℕ → ℝ} {A B : ℝ≥0}

private theorem norm_sum_haarBlockShiftTermLp_le (ha : ∀ j, 0 < j → |a j| ≤ 1)
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : p ≠ ∞) (s : Finset ℕ) (f : Lp E p (volume : Measure I)) :
    ‖∑ n ∈ s, haarBlockShiftTermLp p r a n (haarCoeff f (n + 1))‖ ≤
      (A * B : ℝ≥0) * ‖∑ n ∈ s, haarProjection ℝ E p (n + 1) f‖ := by
  classical
  let N := s.sup id + 1
  have hs : s ⊆ Finset.range N := Finset.subset_range_sup_succ s
  have hb := eLpNorm_sum_haarBlockGenerator_smul_le (r := r) ha hA hB
    Fact.out hp (fun i : Fin N ↦ if i.val ∈ s then haarCoeff f (i.val + 1) else 0)
  have hsum (u : ℕ → I → ℝ) (x : I) :
      (∑ i : Fin N, u i.val x • (if i.val ∈ s then haarCoeff f (i.val + 1) else 0)) =
        ∑ n ∈ s, u n x • haarCoeff f (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦
      u n x • (if n ∈ s then haarCoeff f (n + 1) else 0))]
    simp only [smul_ite, smul_zero, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]
  simp_rw [hsum (haarBlockGenerator r a), hsum (fun n x ↦ haarFun (n + 1) x)] at hb
  have hout := sum_haarBlockShiftTermLp_ae_eq (p := p) r a s (fun n ↦ haarCoeff f (n + 1))
  have hin : (∑ n ∈ s, haarProjection ℝ E p (n + 1) f) =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, haarFun (n + 1) x • haarCoeff f (n + 1) := by
    simpa only [ProjectionFamily.partialSum_apply, haarProjectionFamily_component,
      Finset.sum_map, addRightEmbedding_apply] using
      haarProjectionFamily_partialSum_ae_eq (𝕜 := ℝ) (s.map (addRightEmbedding 1)) f
  rw [← eLpNorm_congr_ae hout, ← eLpNorm_congr_ae hin] at hb
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness) hb

/-- For bounded real generators on any fixed descendant generation, the Haar shift of
every Bochner `Lᵖ` input converges unconditionally for finite `p ≥ 1`. Only finite upper
and lower real-sign randomized martingale bounds are required. The mean is ignored. -/
theorem summable_haarBlockShiftTermLp_haarCoeff (ha : ∀ j, 0 < j → |a j| ≤ 1)
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : p ≠ ∞) (f : Lp E p (volume : Measure I)) :
    Summable (fun n ↦ haarBlockShiftTermLp p r a n (haarCoeff f (n + 1))) := by
  have hf := ((hB.cubeBound hA).hasSum_haarProjection hp f).summable
    |>.comp_injective (fun a b h ↦ Nat.add_right_cancel h : Function.Injective
      (fun n : ℕ ↦ n + 1))
  rw [summable_iff_vanishing_norm] at hf ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hf (ε / ((A * B : ℝ≥0) + 1)) (by positivity)
  refine ⟨s, fun t ht ↦ (norm_sum_haarBlockShiftTermLp_le ha hA hB hp t f).trans_lt ?_⟩
  calc
    _ ≤ ((A * B : ℝ≥0) + 1) * ‖∑ n ∈ t, haarProjection ℝ E p (n + 1) f‖ := by
      gcongr; exact le_add_of_nonneg_right zero_le_one
    _ < ((A * B : ℝ≥0) + 1) * (ε / ((A * B : ℝ≥0) + 1)) := by gcongr; exact hs t ht
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- The unconditionally convergent block shift of a mean-zero input has norm bounded
by the product of the lower and upper real-sign randomized martingale bounds. -/
theorem norm_tsum_haarBlockShiftTermLp_haarCoeff_le (ha : ∀ j, 0 < j → |a j| ≤ 1)
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : p ≠ ∞) (f : Lp E p (volume : Measure I)) (hf : ∫ x, f x = 0) :
    ‖∑' n, haarBlockShiftTermLp p r a n (haarCoeff f (n + 1))‖ ≤
      (A * B : ℝ≥0) * ‖f‖ := by
  have ht := (summable_haarBlockShiftTermLp_haarCoeff (r := r) ha hA hB hp f)
    |>.hasSum.tendsto_sum_nat.norm
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro N
  have hb := eLpNorm_sum_haarBlockGenerator_smul_haarCoeff_le (r := r) ha
    hA hB Fact.out hp (Lp.memLp f) hf N
  have hsum (x : I) := Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
    haarBlockGenerator r a n x • haarCoeff f (n + 1)) N
  simp_rw [hsum] at hb
  have he := sum_haarBlockShiftTermLp_ae_eq (p := p) r a (Finset.range N)
    (fun n ↦ haarCoeff f (n + 1))
  rw [← eLpNorm_congr_ae he] at hb
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness) hb

end TauCeti.unitInterval
