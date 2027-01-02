/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QuadraticSums.ItoFormula
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
public import TauCeti.Probability.StochasticIntegral.Extension.QuadraticVariation
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.Topology.Order.FineGrid
import TauCeti.Topology.Order.LeftStep.Basic

/-!
# Itô's formula for extensions of the elementary integral

Let `X` be an adapted process with càdlàg paths against which the elementary integral extends to the
predictable processes with locally bounded paths
(`TauCeti.IsElementaryIntegralExtension`). This file proves Itô's formula for `f (X)` with `f` of
class `C²`.

For real `X`, almost surely, simultaneously at all times `t`,
`f (X t) = f (X ⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X] + ∑_{s ∈ (⊥, t]} R s`,
where `X₋` is the left-limit process `MeasureTheory.leftLimProcess X`, the quadratic variation is
`[X] t = (X t)² - (X ⊥)² - 2 ∫_{(⊥, t]} X₋ dX`, which is almost surely nondecreasing and
right-continuous, `d[X]` is its Stieltjes measure, and `R s` is the second-order Taylor remainder of
`f` between `X₋ s` and `X s`. The series converges absolutely.

For `X` with values in a real inner product space, the scalar quadratic variation
`‖X t‖² - ‖X ⊥‖² - 2 ∫_{(⊥, t]} ⟪X₋, dX⟫` records only the squared norms of the increments and not
their directions, so in general it does not determine the contribution of the second derivative.
The second-order term of the formula is instead half the limit in probability of the sums
`∑ d, D²f (X d⁻) (X d - X d⁻, X d - X d⁻)` over finer and finer partitions of `[⊥, t]`, where `d⁻`
is the point before `d`. With this term, the integral of `Df (X₋)` and the series of Taylor
remainders, the formula holds almost surely at each time `t`.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.ae_forall_summable_norm_taylorRemainder_leftLimProcess`:
  almost surely, the Taylor remainders of `f` at the jumps of `X` are absolutely summable on every
  `(⊥, t]`.
* `TauCeti.IsElementaryIntegralExtension.tendstoInMeasure_sum_fderiv_fderiv_leftStep`: **Taylor
  expansion along partitions**, the limit in probability of the second-order sums.
* `TauCeti.IsElementaryIntegralExtension.ae_itoFormula`: **Itô's formula** for real processes.

## Implementation notes

The integrals are arbitrary extensions of the elementary integral. Itô's formula for a real `X`
with values of `f` in a Banach space `G` uses two of them: one integrates `G`-valued processes
against `X`, and one integrates real processes against `X`, which gives the quadratic variation.
When `G = ℝ` they can be taken to be the same.

The formula is obtained from the pathwise formula `IsCadlag.tendsto_sum_smul_deriv` along a
subsequence of partitions on which the Riemann sums of the integrals converge almost surely. The
paths of the quadratic variation and the summability of the squared jumps are in
`TauCeti.Probability.StochasticIntegral.Extension.QuadraticVariation`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, Theorem 27.1.
* P. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Springer, 2005,
  Chapter II, §7.
* H. Föllmer, *Calcul d'Itô sans probabilités*, Séminaire de probabilités XV, 1981.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-! ### Taylor expansion along partitions -/

variable {G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : ι → Ω → F} {J : (ι → Ω → F) → ι → Ω → ℝ} {S' : Set (ι → Ω → F)}

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- Stopping at `s ≤ t` the points of a partition sum of `[⊥, t]`, for a function vanishing on the
diagonal, gives the partition sum of `[⊥, s]`. -/
private theorem sum_leftStep_min {M : Type*} [AddCommMonoid M] (D : Finset ι) {s t : ι}
    (hst : s ≤ t) (φ : ι → ι → M) (hφ : ∀ p, φ p p = 0) :
    ∑ d ∈ insert t (D.filter (· < t)), φ (min (D.leftStep d) s) (min d s) =
      ∑ d ∈ insert s (D.filter (· < s)), φ (D.leftStep d) d := by
  set E := insert t (D.filter (· < t)) with hE
  have hle (d : ι) (hd : d ∈ E) : d ≤ t := by
    obtain h | h := Finset.mem_insert.1 hd
    exacts [h.le, (Finset.mem_filter.1 h).2.le]
  have hbelow : E.filter (· < s) = D.filter (· < s) := by
    ext d
    simp only [hE, Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hds⟩ ↦ ⟨h.elim (fun h ↦ absurd (h ▸ hds) hst.not_gt) (·.1), hds⟩,
      fun ⟨hd, hds⟩ ↦ ⟨.inr ⟨hd, hds.trans_le hst⟩, hds⟩⟩
  -- Only the least point `m` of the partition of `[⊥, t]` from `s` on contributes beyond `s`.
  obtain ⟨m, hm, hmin⟩ := (E.filter (¬ · < s)).exists_min_image id
    ⟨t, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hst.not_gt⟩⟩
  obtain ⟨hmE, hsm⟩ := Finset.mem_filter.1 hm
  rw [not_lt] at hsm
  have hleft : D.leftStep m = D.leftStep s := by
    rw [Finset.leftStep_def, Finset.leftStep_def]
    refine congrArg (Finset.sup · id)
      (Finset.filter_congr fun x hx ↦ ⟨fun hxm ↦ ?_, (·.trans_le hsm)⟩)
    refine lt_of_not_ge fun hsx ↦ hxm.not_ge (hmin x (Finset.mem_filter.2 ⟨?_, hsx.not_gt⟩))
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, hxm.trans_le (hle m hmE)⟩)
  have habove : ∑ d ∈ E.filter (¬ · < s), φ (min (D.leftStep d) s) (min d s) =
      φ (D.leftStep s) s := by
    rw [Finset.sum_eq_single_of_mem m hm, hleft, min_eq_left (D.leftStep_le s), min_eq_right hsm]
    intro d hd hdm
    obtain ⟨hdE, hsd⟩ := Finset.mem_filter.1 hd
    have hmd : m < d := (hmin d hd).lt_of_ne hdm.symm
    have hmD : m ∈ D := by
      obtain h | h := Finset.mem_insert.1 hmE
      exacts [absurd (h ▸ hmd) (hle d hdE).not_gt, (Finset.mem_filter.1 h).1]
    rw [min_eq_right (hsm.trans (Finset.le_leftStep hmD hmd)), min_eq_right (not_lt.1 hsd), hφ]
  rw [← Finset.sum_filter_add_sum_filter_not E (· < s), habove, hbelow,
    Finset.sum_insert (by simp), add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun d hd ↦ ?_)
  have hds := (Finset.mem_filter.1 hd).2.le
  rw [min_eq_left ((D.leftStep_le d).trans hds), min_eq_left hds]

/-- **Absolute convergence of the jump terms of Itô's formula.** For `f` of class `C²`, almost
surely, at all times `t`, the second-order Taylor remainders of `f` at the jumps of the integrator
over `(⊥, t]` are absolutely summable. -/
theorem ae_forall_summable_norm_taylorRemainder_leftLimProcess
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) {f : F → G} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t : ι, Summable fun s : Ioc ⊥ t ↦
      ‖f (X s ω) - f (leftLimProcess X s ω) -
        fderiv ℝ f (leftLimProcess X s ω) (X s ω - leftLimProcess X s ω) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)
          (X s ω - leftLimProcess X s ω) (X s ω - leftLimProcess X s ω)‖ := by
  filter_upwards [hJ.ae_forall_summable_norm_sub_leftLimProcess_sq hS' hX hXc] with ω hω t
  exact (hXc ω).summable_norm_taylorRemainder_fderiv (f' := fun s ↦ leftLimProcess X s ω)
    (fun s _ ↦ tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT s)) hf (hω t)

omit [SecondCountableTopology ι] in
/-- **Taylor expansion along partitions.** Let `X` be an adapted càdlàg process with values in a
real inner product space, let `f` be of class `C²`, and let `D n` be finite sets of times whose left
steps at every time `b` are eventually above each `a < b`. Then the sums
`∑ d, D²f (X d⁻) (X d - X d⁻, X d - X d⁻)` over the partitions of `[⊥, t]` cut out by `D n`
converge in probability to
`2 (f (X t) - f (X ⊥) - ∫_{(⊥, t]} Df (X₋) dX - ∑_{s ∈ (⊥, t]} R s)`,
where `R s` is the second-order Taylor remainder of `f` between `X₋ s` and `X s`. The integral of
`Df (X₋)` is given by `I`, and `J` integrates against `X` for the inner product. -/
theorem tendstoInMeasure_sum_fderiv_fderiv_leftStep [CompleteSpace G] [IsFiniteMeasure P]
    {I : (ι → Ω → F →L[ℝ] G) → ι → Ω → G} {S : Set (ι → Ω → F →L[ℝ] G)}
    (hI : IsElementaryIntegralExtension (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) {f : F → G} (hf : ContDiff ℝ 2 f)
    {D : ℕ → Finset ι} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) (t : ι) :
    TendstoInMeasure P
      (fun n ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        fderiv ℝ (fderiv ℝ f) (X ((D n).leftStep d) ω) (X d ω - X ((D n).leftStep d) ω)
          (X d ω - X ((D n).leftStep d) ω))
      atTop
      (fun ω ↦ (2 : ℝ) • (f (X t ω) - f (X ⊥ ω) -
        I (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) t ω -
        ∑' s : Ioc ⊥ t, (f (X s ω) - f (leftLimProcess X s ω) -
          fderiv ℝ f (leftLimProcess X s ω) (X s ω - leftLimProcess X s ω) -
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)
            (X s ω - leftLimProcess X s ω) (X s ω - leftLimProcess X s ω)))) := by
  have hc : Continuous fun p : F × F ↦
      fderiv ℝ (fderiv ℝ f) p.1 (p.2 - p.1) (p.2 - p.1) := by
    have := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    fun_prop
  have hXm (s : ι) : StronglyMeasurable (X s) := (hX s).mono (𝓕.le s)
  refine (exists_seq_tendstoInMeasure_atTop_iff fun n ↦
    (Finset.stronglyMeasurable_fun_sum _ fun d _ ↦
      hc.comp_stronglyMeasurable ((hXm _).prodMk (hXm d))).aestronglyMeasurable).2 fun ns hns ↦ ?_
  have hD' (b a : ι) (ha : a < b) : ∀ᶠ n in atTop, a ≤ (D (ns n)).leftStep b :=
    hns.tendsto_atTop.eventually (hD b a ha)
  obtain ⟨φ, hφ, h⟩ := exists_subseq_ae_tendsto_sum_leftStep hI hS hJ hS' hX hXc
    (hf.continuous_fderiv two_ne_zero) hD'
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h] with ω hω
  obtain ⟨N, u, hu, -, hu0, huN, hfine, hus, himg⟩ :=
    exists_monotone_grid_image_Iic_eq_insert_filter
      (D := fun k ↦ D (ns (φ k))) t (fun b _ a ha ↦ hφ.tendsto_atTop.eventually (hD' b a ha))
  have hsumℝ (k : ℕ) (χ : ι → ι → ℝ) (hχ : χ ⊥ ⊥ = 0) :=
    (D (ns (φ k))).sum_insert_filter_leftStep_eq_sum_range t (hus k) (himg k) hχ
  have hsumG (k : ℕ) (χ : ι → ι → G) (hχ : χ ⊥ ⊥ = 0) :=
    (D (ns (φ k))).sum_insert_filter_leftStep_eq_sum_range t (hus k) (himg k) hχ
  -- The squared increments are bounded along the grids, since they converge.
  have hC : ∀ᶠ k in atTop, ∑ i ∈ Finset.range (N k), ‖X (u k (i + 1)) ω - X (u k i) ω‖ ^ 2 ≤
      ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * J (leftLimProcess X) t ω + 1 :=
    ((hω t).2.congr fun k ↦ hsumℝ k (fun p q ↦ ‖X q ω - X p ω‖ ^ 2) (by simp)).eventually_le_const
      (lt_add_one _)
  have h₁ : Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      fderiv ℝ f (X (u k i) ω) (X (u k (i + 1)) ω - X (u k i) ω)) atTop
      (𝓝 (I (fun s ω ↦ fderiv ℝ f (leftLimProcess X s ω)) t ω)) :=
    (hω t).1.congr fun k ↦ hsumG k (fun p q ↦ fderiv ℝ f (X p ω) (X q ω - X p ω)) (by simp)
  refine (((hXc ω).tendsto_sum_fderiv_iff (f' := fun s ↦ leftLimProcess X s ω)
    (fun s _ ↦ tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT s)) hf
    (fun k ↦ (hu k).monotoneOn _) hu0 huN hfine hC).1 (h₁.trans_eq (congrArg 𝓝 ?_))).congr
    fun k ↦ (hsumG k (fun p q ↦ fderiv ℝ (fderiv ℝ f) (X p ω) (X q ω - X p ω) (X q ω - X p ω))
      (by simp)).symm
  rw [inv_smul_smul₀ two_ne_zero]
  abel

/-! ### Itô's formula for real processes -/

/-- **Itô's formula.** Let `X` be a real adapted càdlàg process, and let `I` and `J` be extensions
of the elementary integral against `X` to the predictable processes with locally bounded paths, for
integrands with values in a Banach space `G` and in `ℝ`. Then for `f : ℝ → G` of class `C²`, almost
surely, at all times `t`,
`f (X t) = f (X ⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X] + ∑_{s ∈ (⊥, t]} R s`,
where `[X] s = (X s)² - (X ⊥)² - 2 ∫_{(⊥, s]} X₋ dX` and `R s` is the second-order Taylor remainder
of `f` between `X₋ s` and `X s`.

Almost surely `[X]` is nondecreasing and right-continuous, by
`ae_monotone_and_isRightContinuous_norm_sq_sub`, so `stieltjesMeasureOfMono` gives its Stieltjes
measure. The series converges absolutely, by
`ae_forall_summable_norm_taylorRemainder_leftLimProcess`. -/
theorem ae_itoFormula [MeasurableSpace ι] [BorelSpace ι] [CompleteSpace G] {X : ι → Ω → ℝ}
    {I : (ι → Ω → G) → ι → Ω → G} {S : Set (ι → Ω → G)}
    {J : (ι → Ω → ℝ) → ι → Ω → ℝ} {S' : Set (ι → Ω → ℝ)}
    (hI : IsElementaryIntegralExtension (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).flip
      X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) {f : ℝ → G} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t : ι, f (X t ω) = f (X ⊥ ω) +
      I (fun s ω ↦ deriv f (leftLimProcess X s ω)) t ω +
      (2⁻¹ : ℝ) • (∫ s in Ioc ⊥ t, iteratedDeriv 2 f (leftLimProcess X s ω)
        ∂stieltjesMeasureOfMono fun s ↦ X s ω ^ 2 - X ⊥ ω ^ 2 - 2 * J (leftLimProcess X) s ω) +
      ∑' s : Ioc ⊥ t, (f (X s ω) - f (leftLimProcess X s ω) -
        (X s ω - leftLimProcess X s ω) • deriv f (leftLimProcess X s ω) -
        (2⁻¹ : ℝ) • (X s ω - leftLimProcess X s ω) ^ 2 •
          iteratedDeriv 2 f (leftLimProcess X s ω)) := by
  have hleft (t : ι) (ω : Ω) :
      Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (leftLimProcess X t ω)) :=
    tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT t)
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  obtain ⟨φ, hφ, h⟩ := exists_subseq_ae_tendsto_sum_leftStep hI hS hJ hS' hX hXc
    (hf.continuous_deriv one_le_two) hD
  filter_upwards [h, hJ.ae_monotone_and_isRightContinuous_norm_sq_sub hS' hX hXc]
    with ω hω ⟨hqmono, hqrc, hqbot⟩ t
  simp only [Real.norm_eq_abs, sq_abs] at hqmono hqrc hqbot
  set q : ι → ℝ := fun s ↦ X s ω ^ 2 - X ⊥ ω ^ 2 - 2 * J (leftLimProcess X) s ω
  replace hqbot : q ⊥ = 0 := hqbot
  have hν (s : ι) : (stieltjesMeasureOfMono q).real (Ioc ⊥ s) = q s := by
    rw [Measure.real, hqmono.stieltjesMeasureOfMono_Ioc hqrc, hqbot, sub_zero,
      ENNReal.toReal_ofReal (hqbot ▸ hqmono bot_le)]
  obtain ⟨N, u, hu, -, hu0, huN, hfine, hus, himg⟩ :=
    exists_monotone_grid_image_Iic_eq_insert_filter (D := fun k ↦ D (φ k))
      t (fun b _ a ha ↦ hφ.tendsto_atTop.eventually (hD b a ha))
  have hsumℝ (k : ℕ) (χ : ι → ι → ℝ) (hχ : χ ⊥ ⊥ = 0) :=
    (D (φ k)).sum_insert_filter_leftStep_eq_sum_range t (hus k) (himg k) hχ
  have hsumG (k : ℕ) (χ : ι → ι → G) (hχ : χ ⊥ ⊥ = 0) :=
    (D (φ k)).sum_insert_filter_leftStep_eq_sum_range t (hus k) (himg k) hχ
  -- The sums of squared increments stopped at `s` are the sums over the partitions of `[⊥, s]`.
  have hquad : ∀ s ∈ Ioc ⊥ t, Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      (X (min (u k (i + 1)) s) ω - X (min (u k i) s) ω) ^ 2) atTop
      (𝓝 ((stieltjesMeasureOfMono q).real (Ioc ⊥ s))) := fun s hs ↦ by
    rw [hν]
    have hs₂ := (hω s).2
    simp only [Real.norm_eq_abs, sq_abs] at hs₂
    refine hs₂.congr fun k ↦ ?_
    rw [← hsumℝ k (fun a b ↦ (X (min b s) ω - X (min a s) ω) ^ 2) (by simp),
      sum_leftStep_min (D (φ k)) hs.2 (fun a b ↦ (X b ω - X a ω) ^ 2) (by simp)]
  have h₁ := (hω t).1
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at h₁
  have h₂ := (hXc ω).tendsto_sum_smul_deriv (a := ⊥) (fun s _ ↦ hleft s ω) hf
    (fun k ↦ (hu k).monotoneOn _) hu0 huN hfine (stieltjesMeasureOfMono_Ioc_ne_top q ⊥ t) hquad
  rw [tendsto_nhds_unique h₁ (h₂.congr fun k ↦
    (hsumG k (fun a b ↦ (X b ω - X a ω) • deriv f (X a ω)) (by simp)).symm)]
  abel

end TauCeti.IsElementaryIntegralExtension
