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
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Probability.StochasticIntegral.Extension.Path
import TauCeti.Probability.StochasticIntegral.Extension.RiemannSum
import TauCeti.Topology.Order.Cadlag.PartitionSum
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

For `X` with values in a real inner product space, there is no scalar quadratic variation against
which to integrate the second derivative. The second-order term is instead the limit in probability
of the sums `∑ d, D²f (X d⁻) (X d - X d⁻, X d - X d⁻)` along finer and finer partitions, where `d⁻`
is the point before `d`, and this limit is determined by the same formula, with the integral of
`Df (X₋)`.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.ae_forall_summable_norm_sub_leftLimProcess_sq`: the squared
  jumps of `X` are summable on every `(⊥, t]`.
* `TauCeti.IsElementaryIntegralExtension.ae_forall_summable_norm_taylorRemainder_leftLimProcess`:
  the Taylor remainders of `f` at the jumps of `X` are absolutely summable on every `(⊥, t]`.
* `TauCeti.IsElementaryIntegralExtension.tendstoInMeasure_sum_fderiv_fderiv_leftStep`: **Taylor
  expansion along partitions**, the limit in probability of the second-order sums.
* `TauCeti.IsElementaryIntegralExtension.ae_itoFormula`: **Itô's formula** for real processes.

## Implementation notes

The integrals are arbitrary extensions of the elementary integral. Itô's formula for a real `X`
with values of `f` in a Banach space `G` uses two of them: one integrates `G`-valued processes
against `X`, and one integrates real processes against `X`, which gives the quadratic variation.
When `G = ℝ` they can be taken to be the same.

The formula is obtained from the pathwise formula `IsCadlag.tendsto_sum_smul_deriv` along a
subsequence of partitions on which the Riemann sums of the integrals converge almost surely.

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

section Jumps

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [CompactIccSpace ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → F}
  {J : (ι → Ω → F) → ι → Ω → ℝ} {S' : Set (ι → Ω → F)}

omit [InnerProductSpace ℝ F] in
/-- A continuous function of the left limits of an adapted càdlàg process is predictable, with paths
bounded on every `[⊥, t]`. -/
private theorem isStronglyPredictable_and_bddAbove_comp_leftLimProcess {E : Type*}
    [NormedAddCommGroup E] (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) {g : F → E}
    (hg : Continuous g) :
    IsStronglyPredictable 𝓕 (fun s ω ↦ g (leftLimProcess X s ω)) ∧
      ∀ ω t, BddAbove ((fun s ↦ ‖g (leftLimProcess X s ω)‖) '' Iic t) := by
  refine ⟨hg.comp_stronglyMeasurable (hX.isStronglyPredictable_leftLimProcess_of_isCadlag hXc),
    fun ω t ↦ ?_⟩
  have h := ((hXc ω).continuous_comp hg).bddAbove_norm_image_Iic_leftLimProcess
    (X := fun s ω ↦ g (X s ω)) (ω := ω) t
  simpa only [leftLimProcess_comp hg ((hXc ω).tendsto_nhdsLT _)] using h

/-- Along a subsequence of partitions which become fine, almost surely at all times the Riemann sums
of the integral of `g (X₋)` and the sums of the squared increments of `X` converge. -/
private theorem exists_subseq_ae_tendsto_sum_leftStep {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {B : E →L[ℝ] F →L[ℝ] H}
    {I : (ι → Ω → E) → ι → Ω → H} {S : Set (ι → Ω → E)}
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) {g : F → E} (hg : Continuous g)
    {D : ℕ → Finset ι} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun k ↦ ∑ d ∈ insert t ((D (φ k)).filter (· < t)),
          B (g (X ((D (φ k)).leftStep d) ω)) (X d ω - X ((D (φ k)).leftStep d) ω)) atTop
        (𝓝 (I (fun s ω ↦ g (leftLimProcess X s ω)) t ω)) ∧
      Tendsto (fun k ↦ ∑ d ∈ insert t ((D (φ k)).filter (· < t)),
          ‖X d ω - X ((D (φ k)).leftStep d) ω‖ ^ 2) atTop
        (𝓝 (‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * J (leftLimProcess X) t ω)) := by
  have hleft (t : ι) (ω : Ω) :
      Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (leftLimProcess X t ω)) :=
    tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT t)
  have h₁ := hI.tendstoUcp_sum_leftStep_of_isCadlag hS (Y := fun s ω ↦ g (X s ω))
    (fun s ↦ hg.comp_stronglyMeasurable (hX s)) (fun ω ↦ (hXc ω).continuous_comp hg)
    (Y' := fun s ω ↦ g (leftLimProcess X s ω)) (by simp only [leftLimProcess_bot])
    (fun t ω ↦ (hg.tendsto _).comp (hleft t ω)) hD
  obtain ⟨φ, hφ, h₁'⟩ := h₁.exists_subseq_ae_tendstoUniformlyOn
  have h₂ := hJ.tendstoUcp_sum_norm_sub_leftStep_sq_of_isCadlag hS' hX hXc (leftLimProcess_bot X)
    hleft (D := fun k ↦ D (φ k)) fun t a ha ↦ hφ.tendsto_atTop.eventually (hD t a ha)
  obtain ⟨ψ, hψ, h₂'⟩ := h₂.exists_subseq_ae_tendstoUniformlyOn
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [h₁', h₂'] with ω hω₁ hω₂ t
  exact ⟨((hω₁ t).tendsto_at self_mem_Iic).comp hψ.tendsto_atTop,
    (hω₂ t).tendsto_at self_mem_Iic⟩

/-! ### The jumps -/

/-- Almost surely, at all times `t`, the squared jumps of the integrator over `(⊥, t]` are
summable. -/
theorem ae_forall_summable_norm_sub_leftLimProcess_sq
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, ∀ t : ι, Summable fun s : Ioc ⊥ t ↦ ‖X s ω - leftLimProcess X s ω‖ ^ 2 := by
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  obtain ⟨φ, hφ, h⟩ := exists_subseq_ae_tendsto_sum_leftStep hJ hS' hJ hS' hX hXc
    continuous_id hD
  filter_upwards [h] with ω hω t
  obtain ⟨N, u, hu, huJ, -, -, hfine, hsum⟩ :=
    exists_monotone_grid_sum_insert_filter_leftStep_eq (M := ℝ) (D := fun k ↦ D (φ k))
      (fun b a ha ↦ hφ.tendsto_atTop.eventually (hD b a ha)) t
  refine IsRightContinuous.summable_norm_sub_sq_of_frequently_sum_le (f := fun s ↦ X s ω)
    (g := fun s ↦ leftLimProcess X s ω) (hXc ω).isRightContinuous
    (fun s _ ↦ tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT s))
    (fun k ↦ (hu k).monotoneOn _) (fun k i _ ↦ huJ k i) hfine
    (C := ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * J (leftLimProcess X) t ω + 1) ?_
  refine (((hω t).2.congr fun k ↦ ?_).eventually_le_const (lt_add_one _)).frequently
  exact hsum k (fun p q ↦ ‖X q ω - X p ω‖ ^ 2) (by simp)

end Jumps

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

omit [SecondCountableTopology ι] [NormedSpace ℝ G] in
/-- The partitions of `[⊥, t]` cut out by finite sets which become fine, as monotone grids along
which both the sums with values in `ℝ` and those with values in `G` can be computed. -/
private theorem exists_monotone_grid_sum_real_and_vector {D : ℕ → Finset ι}
    (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) (t : ι) :
    ∃ (N : ℕ → ℕ) (u : ℕ → ℕ → ι), (∀ k, Monotone (u k)) ∧ (∀ k i, u k i ∈ Icc ⊥ t) ∧
      (∀ k, u k 0 = ⊥) ∧ (∀ k, u k (N k) = t) ∧
      (∀ s ∈ Icc ⊥ t, ∀ U ∈ 𝓝[Icc ⊥ t ∩ Ici s] s,
        ∀ᶠ k in atTop, ∃ i ≤ N k, s ≤ u k i ∧ u k i ∈ U) ∧
      (∀ (k : ℕ) (ψ : ι → ι → ℝ), ψ ⊥ ⊥ = 0 →
        ∑ d ∈ insert t ((D k).filter (· < t)), ψ ((D k).leftStep d) d =
          ∑ i ∈ Finset.range (N k), ψ (u k i) (u k (i + 1))) ∧
      ∀ (k : ℕ) (ψ : ι → ι → G), ψ ⊥ ⊥ = 0 →
        ∑ d ∈ insert t ((D k).filter (· < t)), ψ ((D k).leftStep d) d =
          ∑ i ∈ Finset.range (N k), ψ (u k i) (u k (i + 1)) := by
  obtain ⟨N, u, hu, huJ, hu0, huN, hfine, hsum⟩ :=
    exists_monotone_grid_sum_insert_filter_leftStep_eq (M := ℝ × G) hD t
  refine ⟨N, u, hu, huJ, hu0, huN, hfine, fun k ψ h0 ↦ ?_, fun k ψ h0 ↦ ?_⟩
  · simpa only [Prod.fst_sum] using
      congrArg Prod.fst (hsum k (fun a b ↦ (ψ a b, 0)) (by simp [h0]))
  · simpa only [Prod.snd_sum] using
      congrArg Prod.snd (hsum k (fun a b ↦ (0, ψ a b)) (by simp [h0]))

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
  obtain ⟨N, u, hu, -, hu0, huN, hfine, hsumℝ, hsumG⟩ :=
    exists_monotone_grid_sum_real_and_vector (G := G) (D := fun k ↦ D (ns (φ k)))
      (fun b a ha ↦ hφ.tendsto_atTop.eventually (hD' b a ha)) t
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

/-- Almost surely, the quadratic variation `X² - (X ⊥)² - 2 ∫ X₋ dX` of a real process is
nondecreasing, right-continuous and vanishes at `⊥`. -/
private theorem ae_monotone_and_isRightContinuous_sq_sub {X : ι → Ω → ℝ}
    {J : (ι → Ω → ℝ) → ι → Ω → ℝ} {S' : Set (ι → Ω → ℝ)}
    (hJ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P,
      Monotone (fun s ↦ X s ω ^ 2 - X ⊥ ω ^ 2 - 2 * J (leftLimProcess X) s ω) ∧
      IsRightContinuous (fun s ↦ X s ω ^ 2 - X ⊥ ω ^ 2 - 2 * J (leftLimProcess X) s ω) ∧
      X ⊥ ω ^ 2 - X ⊥ ω ^ 2 - 2 * J (leftLimProcess X) ⊥ ω = 0 := by
  obtain ⟨hpred, hbdd⟩ :=
    isStronglyPredictable_and_bddAbove_comp_leftLimProcess hX hXc continuous_id
  have hmem : leftLimProcess X ∈ S' := hS' _ hpred hbdd
  have hrc := hJ.ae_isRightContinuous (.of_forall fun ω ↦ (hXc ω).isRightContinuous) hpred hmem
  have hmono : ∀ᵐ ω ∂P, Monotone fun s ↦ X s ω ^ 2 - 2 * J (leftLimProcess X) s ω := by
    refine Probability.ae_monotone_of_ae_le_of_isRightContinuous (fun s t hst ↦ ?_) ?_
    · simpa only [Real.norm_eq_abs, sq_abs] using hJ.ae_norm_sq_sub_two_mul_le hS' hX
        (fun ω ↦ (hXc ω).bddAbove_norm_image_Iic) (leftLimProcess_bot X)
        (fun t ω ↦ tendsto_coe_Iio_leftLimProcess ((hXc ω).tendsto_nhdsLT t)) hst
    · filter_upwards [hrc] with ω hω s
      exact (((hXc ω).isRightContinuous s).pow 2).sub ((hω s).const_mul 2)
  filter_upwards [hmono, hrc, hJ.apply_bot_ae_eq_zero hpred hmem] with ω hmonoω hrcω hbot
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ?_, ?_⟩
  · have := hmonoω hab
    dsimp only at this ⊢
    linarith
  · exact ((((hXc ω).isRightContinuous s).pow 2).sub continuousWithinAt_const).sub
      ((hrcω s).const_mul 2)
  · simp [show J (leftLimProcess X) ⊥ ω = 0 from hbot]

/-- **Itô's formula.** Let `X` be a real adapted càdlàg process, and let `I` and `J` be extensions
of the elementary integral against `X` to the predictable processes with locally bounded paths, for
integrands with values in a Banach space `G` and in `ℝ`. Then for `f : ℝ → G` of class `C²`, almost
surely, at all times `t`,
`f (X t) = f (X ⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X] + ∑_{s ∈ (⊥, t]} R s`,
where `[X] s = (X s)² - (X ⊥)² - 2 ∫_{(⊥, s]} X₋ dX` and `R s` is the second-order Taylor remainder
of `f` between `X₋ s` and `X s`.

Almost surely `[X]` is nondecreasing and right-continuous, so `stieltjesMeasureOfMono` gives its
Stieltjes measure. The series converges absolutely, by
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
  filter_upwards [h, ae_monotone_and_isRightContinuous_sq_sub hJ hS' hX hXc]
    with ω hω ⟨hqmono, hqrc, hqbot⟩ t
  set q : ι → ℝ := fun s ↦ X s ω ^ 2 - X ⊥ ω ^ 2 - 2 * J (leftLimProcess X) s ω
  replace hqbot : q ⊥ = 0 := hqbot
  have hν (s : ι) : (stieltjesMeasureOfMono q).real (Ioc ⊥ s) = q s := by
    rw [Measure.real, hqmono.stieltjesMeasureOfMono_Ioc hqrc, hqbot, sub_zero,
      ENNReal.toReal_ofReal (hqbot ▸ hqmono bot_le)]
  obtain ⟨N, u, hu, -, hu0, huN, hfine, hsumℝ, hsumG⟩ :=
    exists_monotone_grid_sum_real_and_vector (G := G) (D := fun k ↦ D (φ k))
      (fun b a ha ↦ hφ.tendsto_atTop.eventually (hD b a ha)) t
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
