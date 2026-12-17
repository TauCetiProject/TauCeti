/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Martingale
public import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Probability.Martingale.PaleyWalsh.Transform
import TauCeti.Probability.Independence.FairBits

/-!
# Independence of the exponent in the UMD property

A finite UMD cube bound at one exponent in `(1, ∞)` gives a finite bound at every
other exponent in that interval. More quantitatively, a bound `C` at exponent `q ≥ 1`
gives the bound `113 * p * (1 + p / q) * (p / (p - 1)) * C` at exponent `p > 1`.
The coefficient comes from general martingale transform extrapolation.

First the cube bound is applied to a finite integer-time window by shifting its
initial time to zero. This supplies the weak Hardy-space hypothesis of the transform
extrapolation theorem
`TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le`. Applying that theorem to
stopped Paley–Walsh paths then gives the new cube bound, uniformly in the depth and the
deterministic scalar phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 3.5.4 and §4.2, especially Theorem 4.2.7.
* The stopped-path extrapolation follows the construction in
  `TauCeti.Probability.Martingale.RademacherMaximalFunction.ChangeExponent`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {C : ℝ≥0}

/-- A cube bound controls the weak terminal norm of a deterministic phase transform
of a zero-initial martingale on a cover by its Hardy norm. Only the initial conditioning
level must be sigma-finite, and only phases within the finite window are constrained. -/
theorem CubeBound.eLorentzNorm_sum_Ioc_smul_le {F : Filtration ℤ m} {a b : ℤ}
    [SigmaFinite (μ.trim (F.le a))]
    {q : ℝ} (hC : CubeBound 𝕜 E (.ofReal q) C) (hq : 1 ≤ q)
    {u : ℤ → Ω → E} (hu : MartingaleOnCover u F μ) (hab : a ≤ b)
    (hua : u a = 0) (c : ℤ → 𝕜) (hc : ∀ j ∈ Ioc a b, ‖c j‖ = 1) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, c j • (u j ω - u (j - 1) ω)) (.ofReal q) ∞ μ ≤
      C * eLpNorm (runningMax u b) (.ofReal q) μ := by
  classical
  let d (j : ℤ) := if j ∈ Ioc a b then c j else 1
  have hd (j : ℤ) (_ : j ∈ Icc a b) : ‖d j‖ = 1 := by
    dsimp only [d]
    split_ifs with hj
    · exact hc j hj
    · exact norm_one
  have hsum (ω : Ω) :
      ∑ j ∈ Ioc a b, d j • (u j ω - u (j - 1) ω) =
        ∑ j ∈ Ioc a b, c j • (u j ω - u (j - 1) ω) :=
    sum_congr rfl fun j hj ↦ by simp only [d, ite_eq_left hj]
  have ht := hC.eLpNorm_add_sum_Ioc_smul_le hu (ENNReal.one_le_ofReal.mpr hq)
    ENNReal.ofReal_ne_top hab d hd
  simp only [hua, Pi.zero_apply, smul_zero, zero_add, hsum] at ht
  refine (eLorentzNorm_top_le_eLpNorm.trans ht).trans (mul_le_mul_right ?_ _)
  exact eLpNorm_mono_eNorm ((hu.stronglyAdapted b).mono (F.le b)).aestronglyMeasurable
    fun ω ↦ (eNorm_le_runningMax le_rfl).trans_eq (eNorm_eq_self _).symm

/-- A bound at exponent `q ≥ 1` controls finite deterministic phase transforms at every
exponent `p > 1`. The measure may be infinite; only the initial conditioning level must
be sigma-finite. The coefficient is the general transform extrapolation constant. -/
theorem CubeBound.eLpNorm_scalarTransform_le_of_exponent
    {F : Filtration ℕ m} [SigmaFinite (μ.trim (F.le 0))]
    {q : ℝ} (hC : CubeBound 𝕜 E (.ofReal q) C) (hq : 1 ≤ q)
    {f : ℕ → Ω → E} (hf : MartingaleOnCover f F μ)
    {p : ℝ} (hp : 1 < p) (c : ℕ → 𝕜) (n : ℕ) (hc : ∀ j ≤ n, ‖c j‖ = 1) :
    eLpNorm (scalarTransform (fun j _ ↦ c j) f n) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * p * (1 + p / q) * (p / (p - 1))) * C *
        eLpNorm (f n) (.ofReal p) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Subsingleton.elim (scalarTransform (fun j _ ↦ c j) f n) 0]
  have hC₁ : 1 ≤ C := hC.one_le (by simpa using (zero_lt_one.trans_le hq))
  let : SigmaFiniteFiltration μ F :=
    ⟨fun j ↦ sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))⟩
  let d (j : ℤ) := if j.toNat ≤ n then c j.toNat else 1
  have hd (j : ℤ) : ‖d j‖ = 1 := by
    dsimp only [d]
    split_ifs with hj
    · exact hc _ hj
    · exact norm_one
  let v (j : ℤ) (_ : Ω) : E →L[𝕜] E := d j • ContinuousLinearMap.id 𝕜 E
  let z (_ : Ω) : E →L[𝕜] E := c 0 • ContinuousLinearMap.id 𝕜 E
  have hg := hf.comp (monotone_id.min (monotone_const : Monotone (fun _ : ℕ ↦ n)))
  have hg' := hg.comp (fun _ _ h ↦ Int.toNat_le_toNat h)
  have ht := hg'.eLpNorm_martingaleTransform_le (z := z) (v := v) (L := 1) hq
    (le_trans (by exact_mod_cast hC₁)
      (le_mul_of_one_le_left C.coe_nonneg (Real.one_le_rpow one_le_two (by positivity))))
    (fun a b hab u hu hua _ _ ↦ by
      simpa [v] using
        hC.eLorentzNorm_sum_Ioc_smul_le hq hu hab (hua a le_rfl) d (fun j _ ↦ hd j))
    (fun _ ↦ aestronglyMeasurable_const)
    (fun x ↦ .of_forall fun _ ↦ by simp [z, norm_smul, hc 0 (Nat.zero_le n)])
    (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun j _ x ↦ .of_forall fun _ ↦ by simp [v, norm_smul, hd])
    (a := 0) (b := n) (Int.natCast_nonneg n)
    (fun j hj ↦ .of_eq (by simp [Int.toNat_eq_zero.mpr hj]))
    (fun j hj ↦ .of_eq (by simp [min_eq_right (by omega : n ≤ j.toNat)])) hp
  have heq : martingaleTransform z v 0 (fun j ↦ f (min j.toNat n)) n =
      scalarTransform (fun j _ ↦ c j) f n := by
    ext ω
    rw [martingaleTransform_apply, scalarTransform_apply, sum_Ioc_zero_eq_sum_range]
    simp only [z, v, d, smul_apply, ContinuousLinearMap.id_apply,
      Int.toNat_zero, Nat.zero_min]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hjn := mem_range.mp hj
    simp [hjn, min_eq_left hjn.le]
  simpa only [id_eq, heq, Int.toNat_natCast, min_self] using ht

/-- A finite cube bound at exponent `q ≥ 1` yields a finite cube bound at every
exponent `p > 1`, with the general transform extrapolation coefficient. -/
theorem CubeBound.change_exponent {q p : ℝ} (hC : CubeBound 𝕜 E (.ofReal q) C)
    (hq : 1 ≤ q) (hp : 1 < p) :
    CubeBound 𝕜 E (.ofReal p)
      (Real.toNNReal (113 * p * (1 + p / q) * (p / (p - 1))) * C) := by
  obtain ⟨Ω, m, μ, r, hr, hind, hfair, hμ⟩ := exists_independent_fair_bits ℕ
  apply (cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value_of_independent
    hr hind hfair).mpr
  intro n x v c hc
  have hf := (martingale_paleyWalshProcess hr hind hfair x v).comp Nat.mono_cast
  have ht := hC.eLpNorm_scalarTransform_le_of_exponent hq hf.martingaleOnCover hp
    c n (fun j _ ↦ hc j)
  rw [scalarTransform_paleyWalshProcess] at ht
  simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal, ENNReal.ofReal] using ht

/-- The optimal constants at two exponents satisfy the quantitative general-filtration
extrapolation estimate, including when the constant on the right is infinite. -/
theorem beta_le_mul_of_exponent {q p : ℝ} (hq : 1 ≤ q) (hp : 1 < p) :
    beta 𝕜 E (.ofReal p) ≤
      ENNReal.ofReal (113 * p * (1 + p / q) * (p / (p - 1))) * beta 𝕜 E (.ofReal q) := by
  by_cases h : beta 𝕜 E (.ofReal q) = ∞
  · simp [h, ne_of_gt (by positivity :
      0 < ENNReal.ofReal (113 * p * (1 + p / q) * (p / (p - 1))))]
  · have ht := ((cubeBound_beta_toNNReal h).change_exponent hq hp).beta_le
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal h] at ht
    simpa only [ENNReal.ofReal] using ht

/-- Finiteness of the UMD cube constant at one exponent in `(1, ∞)` implies
finiteness at every other exponent in that interval. The source exponent may equal one. -/
theorem beta_ne_top_of_exponent {q p : ℝ} (hq : 1 ≤ q) (hp : 1 < p)
    (h : beta 𝕜 E (.ofReal q) ≠ ∞) : beta 𝕜 E (.ofReal p) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
    (beta_le_mul_of_exponent hq hp)

/-- Having unconditional martingale differences is independent of the exponent in `(1, ∞)`. -/
theorem beta_ne_top_iff_exponent {q p : ℝ} (hq : 1 < q) (hp : 1 < p) :
    beta 𝕜 E (.ofReal p) ≠ ∞ ↔ beta 𝕜 E (.ofReal q) ≠ ∞ :=
  ⟨beta_ne_top_of_exponent hp.le hq, beta_ne_top_of_exponent hq.le hp⟩

end TauCeti.UMD
