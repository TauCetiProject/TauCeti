/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Shift
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Convergence
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison

/-!
# Unconditional convergence of the Petermichl shift

The cancellative Haar coefficient at index `n + 1` is placed on the difference of its two
children. On a Banach space with finite upper and lower real-sign randomized martingale
bounds, this series converges unconditionally in Bochner `Lᵖ` for finite `p ≥ 1`.
Its sum on a mean-zero input
has norm at most the product of those bounds times the input norm. No reflexivity assumption
or almost-everywhere convergence is used in this construction.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞}

/-- The `Lᵖ` Petermichl term associated with the cancellative Haar index `n + 1` and
vector coefficient `z`. The two children have coefficients `z` and `-z`. -/
def petermichlTermLp (p : ℝ≥0∞) (n : ℕ) (z : E) : Lp E p (volume : Measure I) :=
  ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) z).comp_memLp'
    ((memLp_haarFun p (2 * (n + 1))).sub
      (memLp_haarFun p (2 * (n + 1) + 1)))).toLp
    (fun x ↦ (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • z)

/-- A representative of a Petermichl term is the difference of the two child Haar functions
multiplied by its vector coefficient. -/
theorem petermichlTermLp_ae_eq (n : ℕ) (z : E) :
    petermichlTermLp p n z =ᵐ[volume]
      fun x ↦ (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • z :=
  MemLp.coeFn_toLp _

/-- A finite sum of Petermichl terms is represented by the corresponding sum of child Haar
differences multiplied by their vector coefficients. -/
theorem sum_petermichlTermLp_ae_eq (s : Finset ℕ) (z : ℕ → E) :
    (∑ n ∈ s, petermichlTermLp p n (z n)) =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • z n := by
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun n ↦ petermichlTermLp p n (z n)),
    ae_all_iff.mpr (fun n ↦ petermichlTermLp_ae_eq (p := p) n (z n))] with x hx h
  exact hx.trans (Finset.sum_congr rfl fun n _ ↦ h n)

/-- A zero coefficient gives a zero Petermichl term. -/
@[simp]
theorem petermichlTermLp_zero (n : ℕ) : petermichlTermLp p n (0 : E) = 0 := by
  apply Lp.ext
  filter_upwards [petermichlTermLp_ae_eq (p := p) n (0 : E), Lp.coeFn_zero E p volume]
    with x hx hz
  rw [hx, hz]
  simp

/-- Petermichl terms preserve addition of vector coefficients. -/
@[simp]
theorem petermichlTermLp_add (n : ℕ) (z w : E) :
    petermichlTermLp p n (z + w) = petermichlTermLp p n z + petermichlTermLp p n w := by
  apply Lp.ext
  filter_upwards [petermichlTermLp_ae_eq (p := p) n (z + w),
    petermichlTermLp_ae_eq (p := p) n z, petermichlTermLp_ae_eq (p := p) n w,
    Lp.coeFn_add (petermichlTermLp p n z) (petermichlTermLp p n w)] with x hzw hz hw hadd
  rw [hadd, Pi.add_apply, hzw, hz, hw, smul_add]

/-- Petermichl terms preserve real scalar multiplication of vector coefficients. -/
@[simp]
theorem petermichlTermLp_smul (n : ℕ) (c : ℝ) (z : E) :
    petermichlTermLp p n (c • z) = c • petermichlTermLp p n z := by
  apply Lp.ext
  filter_upwards [petermichlTermLp_ae_eq (p := p) n (c • z),
    petermichlTermLp_ae_eq (p := p) n z, Lp.coeFn_smul c (petermichlTermLp p n z)]
    with x hcz hz hsmul
  rw [hsmul, Pi.smul_apply, hcz, hz, smul_comm]

/-- Negating a vector coefficient negates its Petermichl term. -/
@[simp]
theorem petermichlTermLp_neg (n : ℕ) (z : E) :
    petermichlTermLp p n (-z) = -petermichlTermLp p n z := by
  simpa using petermichlTermLp_smul (p := p) n (-1) z

/-- Petermichl terms preserve subtraction of vector coefficients. -/
@[simp]
theorem petermichlTermLp_sub (n : ℕ) (z w : E) :
    petermichlTermLp p n (z - w) = petermichlTermLp p n z - petermichlTermLp p n w := by
  simp [sub_eq_add_neg]

variable [CompleteSpace E] [Fact (1 ≤ p)] {A B : ℝ≥0}

private theorem norm_sum_petermichlTermLp_le
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : p ≠ ∞) (s : Finset ℕ) (f : Lp E p (volume : Measure I)) :
    ‖∑ n ∈ s, petermichlTermLp p n (haarCoeff f (n + 1))‖ ≤
      (A * B : ℝ≥0) * ‖∑ n ∈ s, haarProjection ℝ E p (n + 1) f‖ := by
  classical
  let N := s.sup id + 1
  have hs : s ⊆ Finset.range N := Finset.subset_range_sup_succ s
  have hb := eLpNorm_sum_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_le hA hB
    Fact.out hp (fun i : Fin N ↦ if i.val ∈ s then haarCoeff f (i.val + 1) else 0)
  have hsum (u : ℕ → I → ℝ) (x : I) :
      (∑ i : Fin N, u i.val x • (if i.val ∈ s then haarCoeff f (i.val + 1) else 0)) =
        ∑ n ∈ s, u n x • haarCoeff f (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦
      u n x • (if n ∈ s then haarCoeff f (n + 1) else 0))]
    simp only [smul_ite, smul_zero, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs]
  simp_rw [hsum (fun n x ↦ haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x),
    hsum (fun n x ↦ haarFun (n + 1) x)] at hb
  have hout := sum_petermichlTermLp_ae_eq (p := p) s (fun n ↦ haarCoeff f (n + 1))
  have hin : (∑ n ∈ s, haarProjection ℝ E p (n + 1) f) =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, haarFun (n + 1) x • haarCoeff f (n + 1) := by
    filter_upwards [Lp.coeFn_fun_finsetSum s
      (fun n ↦ haarProjection ℝ E p (n + 1) f), ae_all_iff.mpr
      (fun n ↦ haarProjection_ae_eq (𝕜 := ℝ) (n + 1) f)] with x hx h
    exact hx.trans (Finset.sum_congr rfl fun n _ ↦ h n)
  rw [← eLpNorm_congr_ae hout, ← eLpNorm_congr_ae hin] at hb
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness) hb

/-- Finite upper and lower randomized martingale bounds imply unconditional convergence
of the Petermichl shift of every Bochner `Lᵖ` input on the unit interval for finite `p ≥ 1`.
The mean is ignored. -/
theorem summable_petermichlTermLp_haarCoeff
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : p ≠ ∞) (f : Lp E p (volume : Measure I)) :
    Summable (fun n ↦ petermichlTermLp p n (haarCoeff f (n + 1))) := by
  have hf := ((hB.cubeBound hA).hasSum_haarProjection hp f).summable
    |>.comp_injective (fun a b h ↦ Nat.add_right_cancel h : Function.Injective
      (fun n : ℕ ↦ n + 1))
  rw [summable_iff_vanishing_norm] at hf ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hf (ε / ((A * B : ℝ≥0) + 1)) (by positivity)
  refine ⟨s, fun t ht ↦ (norm_sum_petermichlTermLp_le hA hB hp t f).trans_lt ?_⟩
  calc
    _ ≤ ((A * B : ℝ≥0) + 1) * ‖∑ n ∈ t, haarProjection ℝ E p (n + 1) f‖ := by
      gcongr; exact le_add_of_nonneg_right zero_le_one
    _ < ((A * B : ℝ≥0) + 1) * (ε / ((A * B : ℝ≥0) + 1)) := by gcongr; exact hs t ht
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- The unconditionally convergent Petermichl shift of a mean-zero input satisfies the
product bound from the lower and upper real-sign randomized martingale constants. -/
theorem norm_tsum_petermichlTermLp_haarCoeff_le
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : p ≠ ∞) (f : Lp E p (volume : Measure I)) (hf : ∫ x, f x = 0) :
    ‖∑' n, petermichlTermLp p n (haarCoeff f (n + 1))‖ ≤ (A * B : ℝ≥0) * ‖f‖ := by
  have ht := (summable_petermichlTermLp_haarCoeff hA hB hp f).hasSum.tendsto_sum_nat.norm
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro N
  have hb := eLpNorm_sum_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_haarCoeff_le
    hA hB Fact.out hp (Lp.memLp f) hf N
  have hsum (x : I) := Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
    (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • haarCoeff f (n + 1)) N
  simp_rw [hsum] at hb
  have he := sum_petermichlTermLp_ae_eq (p := p) (Finset.range N)
    (fun n ↦ haarCoeff f (n + 1))
  rw [← eLpNorm_congr_ae he] at hb
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness) hb

end TauCeti.unitInterval
