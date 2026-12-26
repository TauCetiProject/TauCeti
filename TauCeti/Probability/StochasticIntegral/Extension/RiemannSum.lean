/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Order.LeftStep
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.LeftStep
import TauCeti.Topology.Order.LeftStep

/-!
# Riemann sums of stochastic integrals

A stochastic integral is constructed by approximation, and a priori it is not given by any formula.
For an adapted integrand `Y` with left limits it is nevertheless the limit of the sums
`∑ d, B (Y d⁻) (X d - X d⁻)` along finer and finer partitions, where `d⁻` is the point before `d`:
the integrand is evaluated at the left endpoint of each interval, and the limit is the integral of
the left limits `Y₋`. This file proves the convergence, uniformly on compacts in probability, for
every extension of the elementary integral (`TauCeti.IsElementaryIntegralExtension`), hence for
every stochastic integral which is linear and satisfies the dominated convergence theorem. Nothing
else is asked of the integrator.

The convergence of the Riemann sums gives the limits of the sums of products of increments, by
summation by parts: for a continuous bilinear map `C`,
`∑ d, C (U d - U d⁻) (X d - X d⁻)` converges to
`C (U t) (X t) - C (U ⊥) (X ⊥) - ∫ C (U₋, dX) - ∫ C (dU, X₋)`.
For `C` the inner product and `U = X`, the sums of squared increments of `X` converge to
`‖X t‖² - ‖X ⊥‖² - 2 ∫ ⟪X₋, dX⟫`. This limit, the quadratic variation of `X`, is therefore almost
surely at least as large at `t` as at `s`, for all `s ≤ t`, although its expression through the
integral does not show it.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.indist_sum_leftStep`: the integral of a step process is a
  Riemann sum.
* `TauCeti.IsElementaryIntegralExtension.tendstoUcp_sum_leftStep_of_norm_le`: dominated convergence
  of Riemann sums.
* `TauCeti.IsElementaryIntegralExtension.tendstoUcp_sum_leftStep`,
  `TauCeti.IsElementaryIntegralExtension.tendstoUcp_sum_leftStep_of_isCadlag`: the Riemann sums of
  an adapted process with left limits and locally bounded paths, for instance with càdlàg paths,
  converge to the integral of its left limits.
* `TauCeti.IsElementaryIntegralExtension.tendstoUcp_sum_sub_leftStep_sub_leftStep`: convergence of
  the sums of products of increments of two processes.
* `TauCeti.IsElementaryIntegralExtension.indist_sum_norm_sub_leftStep_sq`: the sum of squared
  increments along a finite set, in terms of the integral of a step process.
* `TauCeti.IsElementaryIntegralExtension.tendstoUcp_sum_norm_sub_leftStep_sq`,
  `TauCeti.IsElementaryIntegralExtension.tendstoUcp_sum_norm_sub_leftStep_sq_of_isCadlag`:
  convergence of the sums of squared increments.
* `TauCeti.IsElementaryIntegralExtension.ae_norm_sq_sub_two_mul_le`: for `s ≤ t`, the limit of the
  sums of squared increments is almost surely at most as large at `s` as at `t`.

## Implementation notes

For a finite set `D` of times, the partition of `[⊥, t]` consists of the points of `D` strictly
before `t`, and of `t`; the point before `d` is `D.leftStep d`, the largest point of `insert ⊥ D`
strictly before `d`. Since `⊥` is its own left step, it does not matter whether `⊥ ∈ D`.

A sequence `D` of finite sets is fine enough for the convergence if, for every `t` and `a < t`, the
left step of `D n` at `t` is eventually above `a`. There is such a sequence as soon as the time
index is second countable (`TauCeti.exists_seq_finset_eventually_le_leftStep`). The left value
`Y' t` is the limit of `Y` along `atTop` on `Iio t`: this is the left limit when `t` is not isolated
on the left, and the value at the predecessor of `t` when there is one. In particular all the
statements are meaningful on `ℕ`, where `D n = Finset.range n` is fine enough and the Riemann sums
at `t` do not depend on `n ≥ t`.

The domain of the extension is asked to contain every predictable process with locally bounded
paths. On `ℕ` this holds for the discrete stochastic integral
(`TauCeti.isElementaryIntegralExtension_sum_range`), whose domain consists of all the predictable
processes.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§24–25.
* P. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Springer, 2005,
  Chapter II, §§5–6.

## Provenance

The main statements are those of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, files by
Rémy Degenne, for the integral built there from a control process and for semimartingales:
* `BrownianMotion/Ito/RiemannSum.lean`, declarations `ae_stochIntegral_comp_leftStep` and
  `tendstoUcp_stochIntegral_comp_leftStep`;
* `BrownianMotion/Ito/QuadVariation.lean`, declarations `IsSemimartingale.ae_sumSqIncrement_eq`,
  `IsSemimartingale.exists_subseq_tendsto_sumSqIncrement` and
  `IsSemimartingale.ae_monotone_semimartQuadVariation`;
* `BrownianMotion/Ito/Covariation.lean`, declaration `IsSemimartingale.tendstoInMeasure_sum_inner`.

Here they are proved for an arbitrary extension of the elementary integral, from its characteristic
properties, and the convergence of the sums of products and of squares is uniform on compacts.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [(atTop : Filter ι).IsCountablyGenerated]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)} {Y Y' : ι → Ω → E}

/-! ### The integral of a step process -/

/-- **The integral of a step process is a Riemann sum.** Let `Y` be an adapted process and `D` a
finite set of times. If the step process `t ↦ Y (D.leftStep t)` belongs to the domain of an
extension of the elementary integral, then its integral is the Riemann sum of `Y` along `D`, up to
indistinguishability. The process `Y` need not be bounded. -/
theorem indist_sum_leftStep (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hY : StronglyAdapted 𝓕 Y) (D : Finset ι) (hYS : (fun t ↦ Y (D.leftStep t)) ∈ S) :
    I (fun t ↦ Y (D.leftStep t)) ≡ᵐ[P] fun t ω ↦ ∑ d ∈ insert t (D.filter (· < t)),
      B (Y (D.leftStep d) ω) (X d ω - X (D.leftStep d) ω) := by
  -- Truncate `Y` at height `n` and the time at `T n`: the integrands are then simple processes.
  obtain ⟨T, hT⟩ := exists_seq_tendsto (atTop : Filter ι)
  let Z (n : ℕ) (t : ι) (ω : Ω) : E := if ‖Y t ω‖ ≤ n then Y t ω else 0
  have hZ (n : ℕ) : StronglyAdapted 𝓕 (Z n) := fun t ↦
    .ite (measurableSet_le (hY t).norm.measurable measurable_const) (hY t) stronglyMeasurable_const
  have hZn (n : ℕ) (t : ι) (ω : Ω) : ‖Z n t ω‖ ≤ n := by
    by_cases h : ‖Y t ω‖ ≤ n <;> simp [Z, h]
  have hZY (n : ℕ) (t : ι) (ω : Ω) : ‖Z n t ω‖ ≤ ‖Y t ω‖ := by
    by_cases h : ‖Y t ω‖ ≤ n <;> simp [Z, h]
  have hZlim (t : ι) (ω : Ω) : ∀ᶠ n in atTop, Z n t ω = Y t ω := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖Y t ω‖] with n hn
    exact ite_eq_left hn
  choose V hV hV₀ hVX using fun n ↦
    SimpleProcess.exists_eq_comp_leftStep (F := F) (G := G) (hZ n) (hZn n) D (T n)
  have h_le (n : ℕ) (t : ι) (ω : Ω) : ‖V n t ω‖ ≤ ‖Y (D.leftStep t) ω‖ := by
    rcases le_or_gt t (T n) with ht | ht
    · rw [hV n t ht]
      exact hZY n _ ω
    · simp [hV₀ n t ht]
  have h_lim (t : ι) (ω : Ω) : Tendsto (fun n ↦ V n t ω) atTop (𝓝 (Y (D.leftStep t) ω)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hT.eventually_ge_atTop t, hZlim (D.leftStep t) ω] with n hn hn'
    rw [hV n t hn, hn']
  obtain ⟨φ, hφ, hφ_lim⟩ := (hI.tendstoUcp (fun n ↦ hI.mem_simple (V n)) hYS h_le
    h_lim).exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hφ_lim, ae_all_iff.2 fun n ↦ hI.simple (V n)] with ω h_int h_eq t
  refine tendsto_nhds_unique ((h_int t).tendsto_at self_mem_Iic) (tendsto_const_nhds.congr' ?_)
  -- At a given time and sample point, the truncated Riemann sums are eventually the Riemann sum.
  filter_upwards [hφ.tendsto_atTop.eventually (hT.eventually_ge_atTop t),
    hφ.tendsto_atTop.eventually ((Finset.eventually_all (insert t (D.filter (· < t)))).2
      fun d _ ↦ hZlim (D.leftStep d) ω)] with n hn hn'
  rw [h_eq, hVX _ B X t hn]
  exact Finset.sum_congr rfl fun d hd ↦ by rw [hn' d hd]

/-! ### Convergence of the Riemann sums -/

/-- **Dominated convergence of Riemann sums.** If the step processes `t ↦ Y ((D n).leftStep t)` of
an adapted process `Y` are dominated by a process of the domain of an extension of the elementary
integral and converge pointwise to `Y'`, then the Riemann sums of `Y` along `D n` converge to the
integral of `Y'`, uniformly on compacts in probability. -/
theorem tendstoUcp_sum_leftStep_of_norm_le (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hY : StronglyAdapted 𝓕 Y) {D : ℕ → Finset ι} {Φ : ι → Ω → E} (hΦ : Φ ∈ S)
    (h_le : ∀ n t ω, ‖Y ((D n).leftStep t) ω‖ ≤ ‖Φ t ω‖)
    (h_lim : ∀ t ω, Tendsto (fun n ↦ Y ((D n).leftStep t) ω) atTop (𝓝 (Y' t ω))) :
    TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      B (Y ((D n).leftStep d) ω) (X d ω - X ((D n).leftStep d) ω)) (I Y') := by
  have hmem (n : ℕ) : (fun t ↦ Y ((D n).leftStep t)) ∈ S :=
    hI.mem_of_norm_le (hY.isStronglyPredictable_comp_leftStep (D n)) hΦ (h_le n)
  exact (hI.tendstoUcp hmem hΦ h_le h_lim).congr fun n ↦ hI.indist_sum_leftStep hY (D n) (hmem n)

/-- **Riemann sums converge uniformly on compacts in probability.** Let `Y` be an adapted process
with paths bounded on every `[⊥, t]` and with left values `Y'`, and let `D n` be finite sets of
times whose left steps at every `t` are eventually above each `a < t`. Then the Riemann sums of `Y`
along `D n` converge to the integral of `Y'`, for every extension of the elementary integral whose
domain contains the predictable processes with paths bounded on every `[⊥, t]`. -/
theorem tendstoUcp_sum_leftStep (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hY : StronglyAdapted 𝓕 Y) (hYb : ∀ ω t, BddAbove ((fun s ↦ ‖Y s ω‖) '' Iic t))
    (hbot : Y' ⊥ = Y ⊥) (hY' : ∀ t ω, Tendsto (fun x : Iio t ↦ Y x ω) atTop (𝓝 (Y' t ω)))
    {D : ℕ → Finset ι} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      B (Y ((D n).leftStep d) ω) (X d ω - X ((D n).leftStep d) ω)) (I Y') := by
  obtain ⟨Φ, hΦ, hΦb, h_le⟩ := hY.exists_isStronglyPredictable_norm_comp_leftStep_le hYb D
  refine hI.tendstoUcp_sum_leftStep_of_norm_le hY (hS Φ hΦ hΦb) h_le fun t ω ↦ ?_
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp [hbot]
  · exact Tendsto.comp_leftStep (f := (Y · ω)) (hY' t ω) ht (hD t)

omit [NormedSpace ℝ E] [(atTop : Filter ι).IsCountablyGenerated] in
/-- The norm of a càdlàg function is bounded on every `[⊥, t]`, if these intervals are compact. -/
private theorem bddAbove_norm_image_Iic_of_isCadlag [TopologicalSpace ι]
    [CompactIccSpace ι] {f : ι → E} (hf : IsCadlag f) (t : ι) :
    BddAbove ((fun s ↦ ‖f s‖) '' Iic t) := by
  obtain ⟨C, hC⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact hf (isCompact_Icc (a := ⊥) (b := t))).exists_norm_le
  exact ⟨C, forall_mem_image.2 fun s hs ↦ hC _ ⟨s, ⟨bot_le, hs⟩, rfl⟩⟩

/-- **Riemann sums of càdlàg processes.** For an adapted process `Y` with càdlàg paths and left
values `Y'`, the Riemann sums of `Y` along finite sets which are eventually fine converge to the
integral of `Y'`, uniformly on compacts in probability. -/
theorem tendstoUcp_sum_leftStep_of_isCadlag [TopologicalSpace ι] [CompactIccSpace ι]
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hY : StronglyAdapted 𝓕 Y) (hYc : ∀ ω, IsCadlag (Y · ω))
    (hbot : Y' ⊥ = Y ⊥) (hY' : ∀ t ω, Tendsto (fun x : Iio t ↦ Y x ω) atTop (𝓝 (Y' t ω)))
    {D : ℕ → Finset ι} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
      B (Y ((D n).leftStep d) ω) (X d ω - X ((D n).leftStep d) ω)) (I Y') :=
  hI.tendstoUcp_sum_leftStep hS hY (fun ω ↦ bddAbove_norm_image_Iic_of_isCadlag (hYc ω)) hbot hY' hD

/-! ### Sums of products of increments -/

section Covariation

variable {C : E →L[ℝ] F →L[ℝ] G} {U U' : ι → Ω → E} {X' : ι → Ω → F}
  {J : (ι → Ω → F) → ι → Ω → G} {S' : Set (ι → Ω → F)}

omit [(atTop : Filter ι).IsCountablyGenerated] in
/-- Summation by parts along a finite set: for a continuous bilinear map `C`, the sum of the
values of `C` at the increments of `u` and `x` along the partition of `[⊥, t]` cut out by `D` is the
increment of `C (u ·) (x ·)` minus the Riemann sums of `u` against `x` and of `x` against `u`. -/
private theorem sum_map_sub_leftStep_sub_leftStep (C : E →L[ℝ] F →L[ℝ] G) (D : Finset ι)
    (u : ι → E) (x : ι → F) (t : ι) :
    ∑ d ∈ insert t (D.filter (· < t)), C (u d - u (D.leftStep d)) (x d - x (D.leftStep d)) =
      C (u t) (x t) - C (u ⊥) (x ⊥) -
        ∑ d ∈ insert t (D.filter (· < t)), C (u (D.leftStep d)) (x d - x (D.leftStep d)) -
        ∑ d ∈ insert t (D.filter (· < t)), C.flip (x (D.leftStep d)) (u d - u (D.leftStep d)) := by
  rw [← D.sum_sub_leftStep (fun s ↦ C (u s) (x s)) t, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [map_sub, _root_.sub_apply, ContinuousLinearMap.flip_apply]
  abel

/-- **Sums of products of increments.** Let `U` and `X` be adapted processes with paths bounded on
every `[⊥, t]` and with left values `U'` and `X'`, and let `C` be a continuous bilinear map. Along
finite sets which are eventually fine, the sums of the values of `C` at the increments of `U` and
`X` converge to `C (U t) (X t) - C (U ⊥) (X ⊥) - ∫ C (U', dX) - ∫ C (dU, X')`, uniformly on compacts
in probability. Here `I` integrates against `X`, and `J` against `U`, for the bilinear map `C` with
its arguments exchanged. -/
theorem tendstoUcp_sum_sub_leftStep_sub_leftStep
    (hI : IsElementaryIntegralExtension C X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hJ : IsElementaryIntegralExtension C.flip U 𝓕 P J S')
    (hS' : ∀ V, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S')
    (hU : StronglyAdapted 𝓕 U) (hUb : ∀ ω t, BddAbove ((fun s ↦ ‖U s ω‖) '' Iic t))
    (hU_bot : U' ⊥ = U ⊥) (hU' : ∀ t ω, Tendsto (fun x : Iio t ↦ U x ω) atTop (𝓝 (U' t ω)))
    (hX : StronglyAdapted 𝓕 X) (hXb : ∀ ω t, BddAbove ((fun s ↦ ‖X s ω‖) '' Iic t))
    (hX_bot : X' ⊥ = X ⊥) (hX' : ∀ t ω, Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (X' t ω)))
    {D : ℕ → Finset ι} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        C (U d ω - U ((D n).leftStep d) ω) (X d ω - X ((D n).leftStep d) ω))
      (fun t ω ↦ C (U t ω) (X t ω) - C (U ⊥ ω) (X ⊥ ω) - I U' t ω - J X' t ω) := by
  simp only [fun n t ω ↦ sum_map_sub_leftStep_sub_leftStep C (D n) (U · ω) (X · ω) t]
  exact ((tendstoUcp_const fun t ω ↦ C (U t ω) (X t ω) - C (U ⊥ ω) (X ⊥ ω)).sub
    (hI.tendstoUcp_sum_leftStep hS hU hUb hU_bot hU' hD)).sub
      (hJ.tendstoUcp_sum_leftStep hS' hX hXb hX_bot hX' hD)

end Covariation

/-! ### Sums of squared increments -/

section Square

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X X' : ι → Ω → F}
  {I : (ι → Ω → F) → ι → Ω → ℝ} {S : Set (ι → Ω → F)}

omit [(atTop : Filter ι).IsCountablyGenerated] in
/-- The real inner product, as a continuous bilinear map, is symmetric. -/
private theorem flip_innerSL_real : (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).flip = innerSL ℝ := by
  ext x y
  simp

/-- The sum of the squared increments of `X` along `D` is given by the integral of the step process
of `X` along `D`: it is `‖X t‖² - ‖X ⊥‖² - 2 ∫ ⟪X (D.leftStep ·), dX⟫`, up to
indistinguishability. -/
theorem indist_sum_norm_sub_leftStep_sq
    (hI : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P I S) (hX : StronglyAdapted 𝓕 X)
    (D : Finset ι) (hXS : (fun t ↦ X (D.leftStep t)) ∈ S) :
    (fun t ω ↦ ∑ d ∈ insert t (D.filter (· < t)), ‖X d ω - X (D.leftStep d) ω‖ ^ 2) ≡ᵐ[P]
      fun t ω ↦ ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * I (fun t ↦ X (D.leftStep t)) t ω := by
  filter_upwards [hI.indist_sum_leftStep hX D hXS] with ω hω t
  have h := sum_map_sub_leftStep_sub_leftStep (innerSL ℝ) D (X · ω) (X · ω) t
  rw [flip_innerSL_real, ← hω t] at h
  simpa only [innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq, sub_sub, two_mul, add_assoc]
    using h

/-- **Sums of squared increments.** Let `X` be an adapted process with values in a real inner
product space, with paths bounded on every `[⊥, t]` and with left values `X'`. Along finite sets
which are eventually fine, the sums of the squared increments of `X` converge to
`‖X t‖² - ‖X ⊥‖² - 2 ∫ ⟪X', dX⟫`, uniformly on compacts in probability. -/
theorem tendstoUcp_sum_norm_sub_leftStep_sq
    (hI : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hX : StronglyAdapted 𝓕 X) (hXb : ∀ ω t, BddAbove ((fun s ↦ ‖X s ω‖) '' Iic t))
    (hbot : X' ⊥ = X ⊥) (hX' : ∀ t ω, Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (X' t ω)))
    {D : ℕ → Finset ι} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        ‖X d ω - X ((D n).leftStep d) ω‖ ^ 2)
      (fun t ω ↦ ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * I X' t ω) := by
  have hJ := hI
  rw [← flip_innerSL_real] at hJ
  have h := hI.tendstoUcp_sum_sub_leftStep_sub_leftStep hS hJ hS hX hXb hbot hX' hX hXb hbot hX' hD
  simpa only [innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq, sub_sub, two_mul, add_assoc]
    using h

/-- **Sums of squared increments of càdlàg processes.** For an adapted process `X` with càdlàg paths
and left values `X'`, the sums of the squared increments of `X` along finite sets which are
eventually fine converge to `‖X t‖² - ‖X ⊥‖² - 2 ∫ ⟪X', dX⟫`, uniformly on compacts in
probability. -/
theorem tendstoUcp_sum_norm_sub_leftStep_sq_of_isCadlag
    [TopologicalSpace ι] [CompactIccSpace ι]
    (hI : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω))
    (hbot : X' ⊥ = X ⊥) (hX' : ∀ t ω, Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (X' t ω)))
    {D : ℕ → Finset ι} (hD : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (D n).leftStep t) :
    TendstoUcp P (fun n t ω ↦ ∑ d ∈ insert t ((D n).filter (· < t)),
        ‖X d ω - X ((D n).leftStep d) ω‖ ^ 2)
      (fun t ω ↦ ‖X t ω‖ ^ 2 - ‖X ⊥ ω‖ ^ 2 - 2 * I X' t ω) :=
  hI.tendstoUcp_sum_norm_sub_leftStep_sq hS hX
    (fun ω ↦ bddAbove_norm_image_Iic_of_isCadlag (hXc ω)) hbot hX' hD

/-- **The limit of the sums of squared increments is nondecreasing.** For an adapted process `X`
with paths bounded on every `[⊥, t]` and with left values `X'`, and for times `s ≤ t`, almost surely
`‖X s‖² - 2 ∫_{(⊥, s]} ⟪X', dX⟫ ≤ ‖X t‖² - 2 ∫_{(⊥, t]} ⟪X', dX⟫`. -/
theorem ae_norm_sq_sub_two_mul_le
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    (hI : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P I S)
    (hS : ∀ V, IsStronglyPredictable 𝓕 V → (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ S)
    (hX : StronglyAdapted 𝓕 X) (hXb : ∀ ω t, BddAbove ((fun s ↦ ‖X s ω‖) '' Iic t))
    (hbot : X' ⊥ = X ⊥) (hX' : ∀ t ω, Tendsto (fun x : Iio t ↦ X x ω) atTop (𝓝 (X' t ω)))
    {s t : ι} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ‖X s ω‖ ^ 2 - 2 * I X' s ω ≤ ‖X t ω‖ ^ 2 - 2 * I X' t ω := by
  rcases hst.eq_or_lt with rfl | hst
  · exact ae_of_all _ fun _ ↦ le_rfl
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  -- Along grids containing `s`, the sum stopped at `s` is a part of the sum stopped at `t`.
  have hD' : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (insert s (D n)).leftStep t := fun t a ha ↦
    (hD t a ha).mono fun n hn ↦
      hn.trans (Finset.leftStep_le_leftStep_of_subset (Finset.subset_insert _ _) t)
  obtain ⟨φ, -, hφ⟩ := (hI.tendstoUcp_sum_norm_sub_leftStep_sq hS hX hXb hbot hX'
    hD').exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hφ] with ω hω
  have h := le_of_tendsto_of_tendsto' ((hω t).tendsto_at hst.le) ((hω t).tendsto_at self_mem_Iic)
    fun n ↦ Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun _ _ _ ↦ sq_nonneg _
  linarith

end Square

end TauCeti.IsElementaryIntegralExtension
