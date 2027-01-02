/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.Process.QuadraticVariation
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.Martingale.FiniteVariation
import TauCeti.Probability.Martingale.Local.Bounded
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# The quadratic variation of an Itô integral

Let `W` be a pre-Brownian motion relative to a filtration, and let `I` be an Itô integral of `H`
against `W`. Along deterministic grids of `[0, t]` with vanishing mesh, the sums of squared
increments of `I` converge in probability to `∫₀ᵗ H s ^ 2 ds`. For two Itô integrals `I` of `H` and
`G` of `K` against `W`, the sums of products of increments converge to `∫₀ᵗ H s * K s ds`. No
moments and no regularity of the paths of `W` are assumed, and the filtration need not satisfy the
usual conditions.

The limits are identified by the formula `I t ^ 2 = 2 * J t + ∫₀ᵗ H s ^ 2 ds`, where `J` is an Itô
integral of `I H`, which is Itô's formula for the square of `I`. By summation by parts, the sum of
squared increments is `I t ^ 2` minus twice a left-point sum of `I` against itself, and the
left-point sums converge to `J t`. So `I ^ 2 - 2 J` is the limit of the square sums, and almost
surely its paths are nondecreasing. Replace `I` and `J` by indistinguishable predictable versions.
Then `I ^ 2 - ∫ H ^ 2` and `J` are local martingales, and `I ^ 2 - 2 J - ∫ H ^ 2` is a local
martingale whose paths are almost surely continuous and of finite variation, hence
indistinguishable from zero. Polarization gives the product formula for two integrals.

The squared increments may be weighted with the values of a continuous adapted process `K` at
the left ends of the cells, and the limit is then `∫₀ᵗ K s * H s ^ 2 ds`. By the formula for
`I ^ 2`, the squared increment of `I` over a cell is the increment of `2 J + ∫ H ^ 2` minus `2 I`
times the increment of `I`. The left-point sums of `K` against `J` and of `K I` against `I` have the
same limit, the Itô integral of `K I H`, so only the sums of `K` against `∫ H ^ 2` remain.

## Main results

* `TauCeti.Probability.IsItoIntegral.ae_sq_eq`: Itô's formula for the square of an Itô integral.
* `TauCeti.Probability.IsItoIntegral.ae_mul_eq`: the product formula for two Itô integrals.
* `TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub_sq`: the limit of the weighted
  sums of squared increments.
* `TauCeti.Probability.IsItoIntegral.tendstoInMeasure_quadraticSum`: the limit of the sums of
  squared increments;
  `TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_range_sub_sq` is the same statement for
  grids indexed by natural numbers.
* `TauCeti.Probability.IsItoIntegral.tendstoInMeasure_covariationSum`: the limit of the sums of
  products of increments of two Itô integrals.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.5, §3.2 and §3.3.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter IV, §1 to §3.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I J : ℝ≥0 → Ω → ℝ}

namespace IsItoIntegral

/-- For a predictable `I`, the limit of the square sums in terms of an Itô integral `J` of `I H`. -/
private theorem tendstoInMeasure_sum_range_sub_sq' (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hIp : IsStronglyPredictable ℱ I)
    (hJ : IsItoIntegral ℱ P W (fun t ω ↦ I t ω * H t ω) J) {t : ℝ≥0} {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t)
    {δ : ι → ℝ} (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k),
      (I (grid k (j + 1)) ω - I (grid k j) ω) ^ 2) l (fun ω ↦ I t ω ^ 2 - 2 * J t ω) := by
  have hsum := hI.tendstoInMeasure_sum_mul_sub_of_mul hW hIp hJ hgrid hzero hlast hmesh hδ
    (hI.ae_continuous.mono fun ω hω s _ ↦ hω.continuousWithinAt)
    (hI.ae_continuous.mono fun ω hω ↦
      isCompact_Icc.bddAbove_image hω.norm.continuousOn)
  have hconst := tendstoInMeasure_const (μ := P) (l := l) fun ω ↦ I t ω ^ 2
  refine (hconst.sub (hsum.const_smul (2 : ℝ))).congr_left fun k ↦ ?_
  filter_upwards [hI.eval_zero_ae_eq_zero] with ω h0
  have h := sum_range_sq_sub_eq (fun j ↦ I (grid k j) ω) (N k)
  simp only [hzero, hlast, h0, Pi.zero_apply] at h
  simp only [h, smul_eq_mul]
  ring

/-- The limit of the square sums is nondecreasing in time. -/
private theorem ae_sq_sub_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hIp : IsStronglyPredictable ℱ I)
    (hJ : IsItoIntegral ℱ P W (fun t ω ↦ I t ω * H t ω) J) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, I s ω ^ 2 - 2 * J s ω ≤ I t ω ^ 2 - 2 * J t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- Grids of `[0, t]` whose first `k + 1` cells are a grid of `[0, s]`.
  choose u hu hu0 hu1 hum using fun k : ℕ ↦
    NNReal.exists_monotone_grid 0 s zero_le (k + 1) k.succ_pos
  choose v hv hv0 hv1 hvm using fun k : ℕ ↦
    NNReal.exists_monotone_grid s t hst (k + 1) k.succ_pos
  let g (k j : ℕ) : ℝ≥0 := if j ≤ k + 1 then u k j else v k (j - (k + 1))
  have hgu (k j : ℕ) (hj : j ≤ k + 1) : g k j = u k j := ite_eq_left hj
  have hgv (k j : ℕ) (hj : k + 1 ≤ j) : g k j = v k (j - (k + 1)) := by
    rcases hj.eq_or_lt with rfl | hj
    · simp [g, hu1, hv0]
    · exact ite_eq_right hj.not_ge
  have hmesh (k j : ℕ) : g k j ≤ g k (j + 1) ∧
      (g k (j + 1) : ℝ) - g k j ≤ t * (1 / ((k : ℝ) + 1)) := by
    have hs' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
    rcases lt_or_ge j (k + 1) with hj | hj
    · rw [hgu k j hj.le, hgu k (j + 1) hj]
      refine ⟨hu k j.le_succ, (le_abs_self _).trans
        ((NNReal.dist_eq _ _).symm.trans_le ((hum k j).trans ?_))⟩
      rw [tsub_zero, Nat.cast_add_one, div_eq_mul_one_div]
      gcongr
    · rw [hgv k j hj, hgv k (j + 1) (hj.trans j.le_succ), Nat.sub_add_comm hj]
      refine ⟨hv k (Nat.le_succ _), (le_abs_self _).trans
        ((NNReal.dist_eq _ _).symm.trans_le ((hvm k _).trans ?_))⟩
      rw [Nat.cast_add_one, div_eq_mul_one_div, NNReal.coe_sub hst]
      gcongr
      exact sub_le_self _ s.coe_nonneg
  have hg (k : ℕ) : Monotone (g k) := monotone_nat_of_le_succ fun j ↦ (hmesh k j).1
  have hδ : Tendsto (fun k : ℕ ↦ (t : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
  have h0 (k : ℕ) : g k 0 = 0 := by rw [hgu k 0 (Nat.zero_le _), hu0]
  have hS := hI.tendstoInMeasure_sum_range_sub_sq' hW hIp hJ (t := s) (N := fun k ↦ k + 1)
    (fun k ↦ (hg k).monotoneOn _) h0 (fun k ↦ by rw [hgu k _ le_rfl, hu1])
    (fun k j _ ↦ (hmesh k j).2) hδ
  have hT := hI.tendstoInMeasure_sum_range_sub_sq' hW hIp hJ (t := t) (N := fun k ↦ k + 1 + (k + 1))
    (fun k ↦ (hg k).monotoneOn _) h0
    (fun k ↦ by rw [hgv k _ (Nat.le_add_right _ _), Nat.add_sub_cancel, hv1])
    (fun k j _ ↦ (hmesh k j).2) hδ
  obtain ⟨ns, -, hns⟩ := (hT.sub hS).exists_seq_tendsto_ae
  filter_upwards [hns] with ω hω
  refine sub_nonneg.1 (ge_of_tendsto' hω fun k ↦ ?_)
  rw [sum_range_add, add_sub_cancel_left]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The formula for the square of a predictable Itô integral `I` and a progressive Itô integral `J`
of `I H`. -/
private theorem ae_sq_eq_of_isStronglyPredictable (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hIp : IsStronglyPredictable ℱ I)
    (hJ : IsItoIntegral ℱ P W (fun t ω ↦ I t ω * H t ω) J) (hJp : IsStronglyProgressive ℱ J) :
    ∀ᵐ ω ∂P, ∀ t, I t ω ^ 2 = 2 * J t ω + ∫ s, H s ω ^ 2 ∂timeMeasure t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hloc := hI.locallyBrownianIntegrable
  have hIp' := hIp.isStronglyProgressive
  have hAp := hI.isStronglyPredictable.isStronglyPredictable_integral_sq_timeMeasure
  have hJ2 := hJ.smul (-2)
  have hJ2p : IsStronglyProgressive ℱ ((-2 : ℝ) • J) := fun t ↦ (hJp t).const_smul (-2 : ℝ)
  have hcov {p : Ω → ℝ≥0 → ℝ≥0 → Prop} : ∀ᵐ ω ∂P, ∀ s t, s ⋖ t → p ω s t :=
    .of_forall fun _ _ _ h ↦ (not_covBy_of_denselyOrdered h).elim
  have hc1 : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t := by
    filter_upwards [hI.ae_continuous, hloc.ae_continuous_integral_sq_timeMeasure] with ω h1 h2
    exact (h1.pow 2).sub h2
  have hN : Locally (fun Z ↦ Martingale Z ℱ P) ℱ
      (fun t ω ↦ I t ω ^ 2 - ∫ s, H s ω ^ 2 ∂timeMeasure t + ((-2 : ℝ) • J) t ω) P :=
    StronglyAdapted.locally_martingale_add
      (fun t ↦ ((hIp'.stronglyAdapted t).pow 2).sub (hAp.stronglyAdapted t)) hJ2p.stronglyAdapted
      hc1 hJ2.ae_continuous hcov hcov (hI.locally_martingale_sq_sub hW hIp')
      (hJ2.locally_martingale hW hJ2p)
  have hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ I t ω ^ 2 - 2 * J t ω :=
    ae_monotone_of_ae_le_of_isRightContinuous (fun s t hst ↦ hI.ae_sq_sub_le hW hIp hJ hst) (by
      filter_upwards [hI.ae_continuous, hJ.ae_continuous] with ω h1 h2
      exact ((h1.pow 2).sub (h2.const_mul 2)).isRightContinuous)
  have hind := hN.indist_initial_of_boundedVariationOn ?_ hcov fun t ↦ ?_
  · filter_upwards [hind, hI.eval_zero_ae_eq_zero, hJ.eval_zero_ae_eq_zero] with ω h h0 h1 t
    have ht := h t
    simp only [Pi.smul_apply, smul_eq_mul, bot_eq_zero, h0, h1, Pi.zero_apply,
      timeMeasure_zero, integral_zero_measure] at ht
    linarith
  · filter_upwards [hc1, hJ2.ae_continuous] with ω h1 h2
    exact h1.add h2
  · filter_upwards [hmono, hloc.ae_monotone_integral_sq_timeMeasure] with ω h1 h2
    have hv {f : ℝ≥0 → ℝ} (hf : Monotone f) : BoundedVariationOn f (Icc ⊥ t) := by
      simpa using (hf.monotoneOn univ).locallyBoundedVariationOn ⊥ t (mem_univ _) (mem_univ _)
    convert (hv h1).sub (hv h2) using 1
    simp only [Pi.sub_def, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg, sub_right_comm]

/-- **Itô's formula for the square of an Itô integral.** Let `I` be an Itô integral of `H` against a
pre-Brownian motion relative to the filtration, and let `J` be an Itô integral of `I H`. Almost
surely, `I t ^ 2 = 2 * J t + ∫₀ᵗ H s ^ 2 ds` for all `t`. -/
theorem ae_sq_eq (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I)
    (hJ : IsItoIntegral ℱ P W (fun t ω ↦ I t ω * H t ω) J) :
    ∀ᵐ ω ∂P, ∀ t, I t ω ^ 2 = 2 * J t ω + ∫ s, H s ω ^ 2 ∂timeMeasure t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨V, hVp, hV, hVI⟩ := hI.exists_isStronglyPredictable_indist hW.adapted
  obtain ⟨U, hUp, hU, hUJ⟩ := hJ.exists_isStronglyPredictable_indist hW.adapted
  have hU' : IsItoIntegral ℱ P W (fun t ω ↦ V t ω * H t ω) U :=
    hU.congr_integrand (hVp.mul hI.isStronglyPredictable) fun t ↦
      (hVI.symm.mul (.refl P H)).uncurry_ae_eq_prod (timeMeasure t)
  filter_upwards [hV.ae_sq_eq_of_isStronglyPredictable hW hVp hU' hUp.isStronglyProgressive,
    hVI, hUJ] with ω h h1 h2 t
  rw [← h1, ← h2, h]

/-- **The product formula for Itô integrals.** Let `I` and `G` be Itô integrals of `H` and `K`
against the same pre-Brownian motion relative to the filtration, and let `L` be an Itô integral of
`I K + G H`. Almost surely, `I t * G t = L t + ∫₀ᵗ H s * K s ds` for all `t`. -/
theorem ae_mul_eq {K G L : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hG : IsItoIntegral ℱ P W K G)
    (hL : IsItoIntegral ℱ P W (fun t ω ↦ I t ω * K t ω + G t ω * H t ω) L) :
    ∀ᵐ ω ∂P, ∀ t, I t ω * G t ω = L t ω + ∫ s, H s ω * K s ω ∂timeMeasure t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨U, hUp, hU, hUI⟩ := hI.exists_isStronglyPredictable_indist hW.adapted
  obtain ⟨V, hVp, hV, hVG⟩ := hG.exists_isStronglyPredictable_indist hW.adapted
  obtain ⟨A, hA, -⟩ :=
    (hU.locallyBrownianIntegrable.mul_of_ae_continuous hUp hU.ae_continuous).exists_isItoIntegral hW
  obtain ⟨C, hC, -⟩ :=
    (hV.locallyBrownianIntegrable.mul_of_ae_continuous hVp hV.ae_continuous).exists_isItoIntegral hW
  have hL' : IsItoIntegral ℱ P W (fun t ω ↦ U t ω * K t ω + V t ω * H t ω) L :=
    hL.congr_integrand ((hUp.mul hV.isStronglyPredictable).add (hVp.mul hU.isStronglyPredictable))
      fun t ↦ ((hUI.symm.mul (.refl P K)).add (hVG.symm.mul (.refl P H))).uncurry_ae_eq_prod
        (timeMeasure t)
  have h1 := hU.ae_sq_eq hW (J := A) (by simpa only [mul_comm] using hA)
  have h2 := hV.ae_sq_eq hW (J := C) (by simpa only [mul_comm] using hC)
  have h3 := (hU.add hV).ae_sq_eq hW (J := A + C + L) (by
    convert (hA.add hC).add hL' using 1
    ext t ω
    simp only [Pi.add_apply]
    ring)
  filter_upwards [h1, h2, h3, hUI, hVG, hU.locallyBrownianIntegrable.ae_memLp_timeMeasure,
    hV.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω h1 h2 h3 hUI hVG hH hK t
  have h3 := h3 t
  simp only [Pi.add_apply, (hH t).integral_add_sq (hK t)] at h3
  rw [← hUI, ← hVG]
  linarith [h1 t, h2 t]

/-- The left-point sums of a continuous predictable process against `∫₀ᵗ H s ^ 2 ds` converge in
probability, along a countably generated filter. -/
private theorem tendstoInMeasure_sum_mul_integral_sq_sub [IsFiniteMeasure P] {K : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral ℱ P W H I) (hK : IsStronglyPredictable ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (K · ω)) {t : ℝ≥0} {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t)
    {δ : ι → ℝ} (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k), K (grid k j) ω *
      (∫ s, H s ω ^ 2 ∂timeMeasure (grid k (j + 1)) - ∫ s, H s ω ^ 2 ∂timeMeasure (grid k j))) l
      fun ω ↦ ∫ s, K s ω * H s ω ^ 2 ∂timeMeasure t := by
  have hE (s : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ ∫ u, H u ω ^ 2 ∂timeMeasure s) P :=
    ((hI.isStronglyPredictable.isStronglyPredictable_integral_sq_timeMeasure.stronglyAdapted
      s).mono (ℱ.le s)).aestronglyMeasurable
  refine tendstoInMeasure_of_tendsto_ae_of_isCountablyGenerated (.of_forall fun k ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((hK.stronglyAdapted _).mono (ℱ.le _)).aestronglyMeasurable.mul ((hE _).sub (hE _))) ?_
  filter_upwards [hKc, hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hKω hHω
  have h := ContinuousOn.tendsto_sum_tagged_sub_smul_of_eq_add_integral (l := l)
    (f := fun u ↦ K u.toNNReal ω) (g := fun u ↦ ∫ r in (0 : ℝ)..u, H r.toNNReal ω ^ 2)
    (g' := fun u ↦ H u.toNNReal ω ^ 2) (a := 0) (b := t) (τ := fun k j ↦ (grid k j : ℝ)) (n := N)
    (ξ := fun k j ↦ (grid k j : ℝ)) (hKω.comp continuous_real_toNNReal).continuousOn
    (integrable_timeMeasure_iff.1 (hHω t).integrable_sq) (by simp) (by simpa using hzero)
    (by simpa using hlast) (fun k j hj ↦ ⟨le_rfl, NNReal.coe_le_coe.2
      (hgrid k (mem_Iic.2 hj.le) (mem_Iic.2 hj) j.le_succ)⟩) hmesh hδ
  simpa only [integral_timeMeasure, smul_eq_mul, mul_comm, Real.toNNReal_coe] using h

/-- **Weighted quadratic sums of an Itô integral.** Let `I` be an Itô integral of `H` against a
pre-Brownian motion relative to the filtration, and let `K` be an adapted process with almost
surely continuous paths. Along deterministic grids of `[0, t]` with vanishing mesh, the sums of the
squared increments of `I`, weighted with the values of `K` at the left ends of the cells, converge
in probability to `∫₀ᵗ K s * H s ^ 2 ds`. The grids need not be nested. -/
theorem tendstoInMeasure_sum_mul_sub_sq {K : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hK : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (K · ω)) {t : ℝ≥0} {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t)
    {δ : ι → ℝ} (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k),
      K (grid k j) ω * (I (grid k (j + 1)) ω - I (grid k j) ω) ^ 2) l
      fun ω ↦ ∫ s, K s ω * H s ω ^ 2 ∂timeMeasure t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- Both sides only depend on `K` up to indistinguishability, so `K` may be taken predictable.
  wlog hKp : IsStronglyPredictable ℱ K generalizing K
  · obtain ⟨K', hK'p, hK'c, hK'K⟩ := hK.exists_isStronglyPredictable_indist_of_ae_continuous hKc
    refine ((this hK'p.stronglyAdapted hK'c hK'p).congr_left fun k ↦ ?_).congr_right ?_
    · filter_upwards [hK'K] with ω h
      simp only [h]
    · filter_upwards [hK'K] with ω h
      simp only [h]
  obtain ⟨V, hVp, hV, hVI⟩ := hI.exists_isStronglyPredictable_indist hW.adapted
  have hKV : ∀ᵐ ω ∂P, Continuous fun t ↦ K t ω * V t ω := by
    filter_upwards [hKc, hV.ae_continuous] with ω h1 h2 using h1.mul h2
  obtain ⟨J, hJ, -⟩ :=
    (hV.locallyBrownianIntegrable.mul_of_ae_continuous hVp hV.ae_continuous).exists_isItoIntegral hW
  obtain ⟨L, hL, -⟩ :=
    (hV.locallyBrownianIntegrable.mul_of_ae_continuous (hKp.mul hVp) hKV).exists_isItoIntegral hW
  simp only [mul_comm (H _ _)] at hJ hL
  -- `(ΔV)² = 2 ΔJ + Δ(∫ H²) - 2 V ΔV`, and the left-point sums of `K` against `J` and of `K V`
  -- against `V` have the same limit.
  have h1 := hJ.tendstoInMeasure_sum_mul_sub_of_mul hW hKp (J := L) (by
    simpa only [mul_assoc] using hL) hgrid hzero hlast hmesh hδ
    (hKc.mono fun _ h _ _ ↦ h.continuousWithinAt)
    (hKc.mono fun _ h ↦ isCompact_Icc.bddAbove_image h.norm.continuousOn)
  have h2 := hV.tendstoInMeasure_sum_mul_sub_of_mul hW (hKp.mul hVp) hL hgrid hzero hlast hmesh hδ
    (hKV.mono fun _ h _ _ ↦ h.continuousWithinAt)
    (hKV.mono fun _ h ↦ isCompact_Icc.bddAbove_image h.norm.continuousOn)
  have h3 : TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k), K (grid k j) ω *
      (∫ s, H s ω ^ 2 ∂timeMeasure (grid k (j + 1)) - ∫ s, H s ω ^ 2 ∂timeMeasure (grid k j))) l
      fun ω ↦ ∫ s, K s ω * H s ω ^ 2 ∂timeMeasure t :=
    (hI.tendstoInMeasure_sum_mul_integral_sq_sub hKp hKc hgrid hzero hlast hmesh
      tendsto_comap).mono hδ.le_comap
  refine ((h3.add ((h1.sub h2).const_smul (2 : ℝ))).congr_left fun k ↦ ?_).congr_right ?_
  · filter_upwards [hV.ae_sq_eq hW hJ, hVI] with ω h h'
    simp only [smul_eq_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← h']
    refine sum_congr rfl fun j _ ↦ ?_
    linear_combination K (grid k j) ω * (h (grid k j) - h (grid k (j + 1)))
  · exact .of_forall fun ω ↦ by simp

/-- **The quadratic variation of an Itô integral**, for grids indexed by natural numbers. Let `I` be
an Itô integral of `H` against a pre-Brownian motion relative to the filtration. Along deterministic
grids of `[0, t]` with vanishing mesh, the sums of the squared increments of `I` converge in
probability to `∫₀ᵗ H s ^ 2 ds`. The grids need not be nested. -/
theorem tendstoInMeasure_sum_range_sub_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0} {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t)
    {δ : ι → ℝ} (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k),
      (I (grid k (j + 1)) ω - I (grid k j) ω) ^ 2) l fun ω ↦ ∫ s, H s ω ^ 2 ∂timeMeasure t := by
  simpa only [one_mul] using hI.tendstoInMeasure_sum_mul_sub_sq hW (K := fun _ _ ↦ 1)
    (fun _ ↦ stronglyMeasurable_const) (.of_forall fun _ ↦ continuous_const) hgrid hzero hlast
    hmesh hδ

/-- **The quadratic variation of an Itô integral.** Let `I` be an Itô integral of `H` against a
pre-Brownian motion relative to the filtration. Along deterministic grids of `[0, t]` with vanishing
mesh, the quadratic sums of `I` converge in probability to `∫₀ᵗ H s ^ 2 ds`. The grids need not be
nested. -/
theorem tendstoInMeasure_quadraticSum (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0} {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} (hgrid : ∀ k, Monotone (grid k))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (Fin.last (N k)) = t)
    {δ : ι → ℝ} (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ quadraticSum I (grid k)) l
      fun ω ↦ ∫ s, H s ω ^ 2 ∂timeMeasure t := by
  -- Extend the grids by their last point.
  let u (k : ι) (j : ℕ) := grid k (Fin.clamp j (N k))
  have hu (k : ι) (i : Fin (N k + 1)) : u k i = grid k i := congrArg (grid k) (Fin.clamp_val_self i)
  have h := hI.tendstoInMeasure_sum_range_sub_sq hW (grid := u)
    (fun k ↦ ((hgrid k).comp Fin.clamp_monotone).monotoneOn _)
    (fun k ↦ (hu k 0).trans (hzero k)) (fun k ↦ (hu k (Fin.last _)).trans (hlast k))
    (fun k j hj ↦ by simpa [← hu] using hmesh k ⟨j, hj⟩) hδ
  simpa only [quadraticSum_eq_sum_range, Fin.val_last] using h

/-- **The covariation of two Itô integrals.** Let `I` and `G` be Itô integrals of `H` and `K`
against the same pre-Brownian motion relative to the filtration. Along deterministic grids of
`[0, t]` with vanishing mesh, the sums of products of increments of `I` and `G` converge in
probability to `∫₀ᵗ H s * K s ds`. -/
theorem tendstoInMeasure_covariationSum {K G : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hG : IsItoIntegral ℱ P W K G) {t : ℝ≥0} {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} (hgrid : ∀ k, Monotone (grid k))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (Fin.last (N k)) = t)
    {δ : ι → ℝ} (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ covariationSum I G (grid k)) l
      fun ω ↦ ∫ s, H s ω * K s ω ∂timeMeasure t := by
  refine (TauCeti.Probability.tendstoInMeasure_covariationSum
    ((hI.add hG).tendstoInMeasure_quadraticSum hW hgrid hzero hlast hmesh hδ)
    ((hI.sub hG).tendstoInMeasure_quadraticSum hW hgrid hzero hlast hmesh hδ)).congr_right ?_
  filter_upwards [hI.locallyBrownianIntegrable.ae_memLp_timeMeasure,
    hG.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hH hK
  rw [(hH t).integral_mul_eq_integral_sq_sub_integral_sq_div_four (hK t)]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

end IsItoIntegral

end TauCeti.Probability
