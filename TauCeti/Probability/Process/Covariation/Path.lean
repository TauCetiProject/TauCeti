/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.Measure.Stieltjes.KunitaWatanabe
public import TauCeti.Probability.Process.Covariation.Basic
public import TauCeti.Probability.Process.LeftLimProcess
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Probability.Process.MonotoneAE
import TauCeti.Topology.Algebra.Order.QuadraticDiscriminant
import TauCeti.Topology.EMetricSpace.BoundedVariation.CauchySchwarz
import TauCeti.Topology.EMetricSpace.BoundedVariation.Jumps
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.UniformLimit
import TauCeti.Topology.Order.LeftStep.Basic
import TauCeti.Topology.Order.LeftStep.Sum
import TauCeti.Topology.Order.Monotone.Discriminant
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order

/-!
# Paths of the covariation

Let `V` be the covariation of two processes `X` and `Y` for a continuous bilinear map `B`
(`ContinuousLinearMap.IsCovariation`), that is the limit, uniformly on compacts in probability, of
the sums of the `B (X d - X d⁻) (Y d - Y d⁻)` along finer and finer partitions. The paths of `V`
inherit from these sums the following properties, which hold almost surely for all times
simultaneously:

* if `X` and `Y` are right-continuous, respectively càdlàg, then so is `V`;
* at the times where `X` and `Y` have left values, `V` has a left value, and `ΔV = B (ΔX) (ΔY)`;
* if `X = Y` and `B x x ≥ 0` for all `x`, that is for the quadratic variation, `V` is nonnegative;
  if moreover `X` is right-continuous, then `V` is nondecreasing, and if `X` is càdlàg, the jumps
  `B (ΔX) (ΔX)` add up to at most the increments of `V`;
* for a symmetric `B` with `B x x ≥ 0`, the covariation `V` of `X` and `Y` is bounded by their
  quadratic variations, `|V| ≤ √U √W`. If moreover `X` and `Y` are right-continuous,
  then `(V t - V s)² ≤ (U t - U s) (W t - W s)`. Hence the paths of the covariation have locally
  bounded variation, and the Kunita–Watanabe inequality holds.

## Main statements

* `ContinuousLinearMap.IsCovariation.ae_isRightContinuous`,
  `ContinuousLinearMap.IsCovariation.ae_isCadlag`: the paths of the covariation are
  right-continuous, and càdlàg.
* `ContinuousLinearMap.IsCovariation.ae_forall_tendsto_coe_Iio_atTop`,
  `ContinuousLinearMap.IsCovariation.ae_forall_sub_leftLimProcess_eq`: the jumps of the
  covariation.
* `ContinuousLinearMap.IsCovariation.ae_monotone`,
  `ContinuousLinearMap.IsCovariation.ae_forall_nonneg`: the quadratic variation is nondecreasing and
  nonnegative.
* `ContinuousLinearMap.IsCovariation.ae_monotone_quadraticForm`: the quadratic form
  `a² U + 2 a b V + b² W` in the brackets is nondecreasing.
* `ContinuousLinearMap.IsCovariation.ae_forall_tsum_jump_le`: the sum of the squared jumps is at
  most the increment of the quadratic variation.
* `ContinuousLinearMap.IsCovariation.ae_forall_sq_sub_le_mul`,
  `ContinuousLinearMap.IsCovariation.ae_forall_abs_le`: the Cauchy–Schwarz inequality for the
  covariation.
* `ContinuousLinearMap.IsCovariation.ae_locallyBoundedVariationOn`: the paths of the covariation
  have locally bounded variation.
* `ContinuousLinearMap.IsCovariation.ae_forall_setLIntegral_mul_le`: the **Kunita–Watanabe
  inequality** `∫ₛ H K |dV| ≤ (∫ₛ H² dU)^(1/2) (∫ₛ K² dW)^(1/2)`.

## Conventions

The left value of a path at `t` is its limit along `atTop` on `Iio t`: the left limit if `t` is not
isolated on the left, and the value at the predecessor of `t` when there is one, so that the jumps
of a process on `ℕ` are its increments. This is the value of `MeasureTheory.leftLimProcess` at
`t ≠ ⊥`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§25–26.
* P. Protter, *Stochastic Integration and Differential Equations*, 2nd edition, Springer, 2005,
  Chapter II, §6.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter VI, §6.

## Provenance

The statements are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, files
`BrownianMotion/Ito/QuadVariation.lean` and `BrownianMotion/Ito/Covariation.lean` by Rémy Degenne,
where they are proved for semimartingales from the integration by parts formula. Here they are
obtained from the convergence of the sums, for any two processes with a covariation.
-/

public section

open MeasureTheory Filter Set Function TauCeti
open scoped ENNReal Topology

namespace ContinuousLinearMap.IsCovariation

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Càdlàg paths and jumps -/

section Jumps

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {B : E →L[𝕜] F →L[𝕜] G} {X : ι → Ω → E} {Y : ι → Ω → F} {V : ι → Ω → G}

/-- **Left values of the covariation.** Almost surely, at every time `t` at which the paths of `X`
and `Y` have left values `x` and `y`, the path of the covariation `V` has the left value
`V t - B (X t - x) (Y t - y)`: the jump of the covariation is the value of `B` at the jumps of the
two processes. Nothing else is assumed on the paths. -/
theorem ae_forall_tendsto_coe_Iio_atTop (h : B.IsCovariation X Y P V) :
    ∀ᵐ ω ∂P, ∀ t x y, Tendsto (fun s : Iio t ↦ X s ω) atTop (𝓝 x) →
      Tendsto (fun s : Iio t ↦ Y s ω) atTop (𝓝 y) →
      Tendsto (fun s : Iio t ↦ V s ω) atTop (𝓝 (V t ω - B (X t ω - x) (Y t ω - y))) := by
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  have := isCountablyGenerated_atTop_of_eventually_le_leftStep hD
  obtain ⟨φ, hφ, hlim⟩ := (isCovariation_iff.1 h D hD).exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hlim] with ω hω t x y hx hy
  rcases eq_or_ne t ⊥ with rfl | ht
  · have : IsEmpty (Iio (⊥ : ι)) := ⟨fun r ↦ not_lt_bot r.property⟩
    simp [filter_eq_bot_of_isEmpty]
  -- The sums converge uniformly on `Iio t`, so that one can exchange the two limits.
  have hunif := (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1
    ((hω t).mono Iio_subset_Iic_self))
  let ψ (p q : E × F) : G := B (q.1 - p.1) (q.2 - p.2)
  have hψ : Continuous (uncurry ψ) := B.continuous_apply_sub_sub
  let c (k : ℕ) : E × F := (X ((D (φ k)).leftStep t) ω, Y ((D (φ k)).leftStep t) ω)
  have hc : Tendsto c atTop (𝓝 (x, y)) :=
    (hx.prodMk_nhds hy).comp_leftStep (f := fun s ↦ (X s ω, Y s ω)) ht
      fun a ha ↦ hφ.tendsto_atTop.eventually (hD t a ha)
  refine hunif.tendsto_of_eventually_tendsto (.of_forall fun k ↦
    (hx.prodMk_nhds hy).sum_leftStep (x := fun s ↦ (X s ω, Y s ω)) hψ.uncurry_left (by simp [ψ])
      (D (φ k))) ?_
  -- The left value of the sum differs from its value at `t` by its last term.
  have hlast (z : E × F) : Tendsto (fun k ↦ ψ (c k) z) atTop (𝓝 (ψ (x, y) z)) :=
    (hψ.tendsto ((x, y), z)).comp (hc.prodMk_nhds tendsto_const_nhds)
  have hVt := (((hω t).tendsto_at self_mem_Iic).sub (hlast (X t ω, Y t ω))).add (hlast (x, y))
  rw [show ψ (x, y) (x, y) = 0 by simp [ψ], add_zero] at hVt
  refine hVt.congr fun k ↦ ?_
  rw [Finset.sum_insert (by simp)]
  simp only [ψ, c]
  abel

/-- The covariation of two processes with almost surely right-continuous paths has almost surely
right-continuous paths. -/
theorem ae_isRightContinuous (h : B.IsCovariation X Y P V)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hY : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω)) :
    ∀ᵐ ω ∂P, IsRightContinuous (V · ω) := by
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  have := isCountablyGenerated_atTop_of_eventually_le_leftStep hD
  obtain ⟨φ, -, hlim⟩ := (isCovariation_iff.1 h D hD).exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hlim, hX, hY] with ω hω hXω hYω
  -- Right continuity passes to the uniform limit of the sums.
  have hXY : IsRightContinuous fun t ↦ (X t ω, Y t ω) := fun t ↦ (hXω t).prodMk (hYω t)
  have hsum (k : ℕ) := hXY.sum_leftStep
    (fun p ↦ B.continuous_apply_sub_sub.uncurry_left p) (by simp) (D (φ k))
  exact (tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic hω).isRightContinuous
    (Frequently.of_forall hsum)

/-- The covariation of two processes with almost surely càdlàg paths has almost surely càdlàg
paths. -/
theorem ae_isCadlag (h : B.IsCovariation X Y P V)
    (hX : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (hY : ∀ᵐ ω ∂P, IsCadlag (Y · ω)) :
    ∀ᵐ ω ∂P, IsCadlag (V · ω) := by
  filter_upwards [h.ae_isRightContinuous (hX.mono fun _ hω ↦ hω.isRightContinuous)
    (hY.mono fun _ hω ↦ hω.isRightContinuous), h.ae_forall_tendsto_coe_Iio_atTop, hX, hY]
    with ω hω hV hXω hYω
  refine ⟨hω, fun t ↦ ?_⟩
  -- The left limits come from the left values of the covariation.
  by_cases ht : ∃ s, s ⋖ t
  · obtain ⟨s, hs⟩ := ht
    exact ⟨V t ω, hs.nhdsLT ▸ tendsto_bot⟩
  obtain ⟨x, hx, -⟩ := hXω.exists_forall_tendsto_coe_Iio_atTop
  obtain ⟨y, hy, -⟩ := hYω.exists_forall_tendsto_coe_Iio_atTop
  exact ⟨_, (tendsto_comp_coe_Iio_atTop (not_exists.1 ht)).1 (hV t _ _ (hx t) (hy t))⟩

/-- **Jumps of the covariation.** For two processes whose paths almost surely have left limits,
almost surely the jump of the covariation at every time `t` is the value of `B` at the jumps of the
two processes. -/
theorem ae_forall_sub_leftLimProcess_eq (h : B.IsCovariation X Y P V)
    (hX : ∀ᵐ ω ∂P, ∀ t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l))
    (hY : ∀ᵐ ω ∂P, ∀ t, ∃ l, Tendsto (Y · ω) (𝓝[<] t) (𝓝 l)) :
    ∀ᵐ ω ∂P, ∀ t, V t ω - leftLimProcess V t ω =
      B (X t ω - leftLimProcess X t ω) (Y t ω - leftLimProcess Y t ω) := by
  filter_upwards [h.ae_forall_tendsto_coe_Iio_atTop, hX, hY] with ω hω hXω hYω t
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp
  have hX' := tendsto_coe_Iio_leftLimProcess (hXω t)
  have hY' := tendsto_coe_Iio_leftLimProcess (hYω t)
  rw [leftLimProcess_eq_of_tendsto (not_isMin_iff_ne_bot.2 ht) (hω t _ _ hX' hY'), sub_sub_cancel]

end Jumps

/-! ### Quadratic variation -/

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {X Y : ι → Ω → E} {U V W : ι → Ω → ℝ}

/-- If `B x x ≥ 0` for all `x`, then for each fixed pair of times `s ≤ t`, the quadratic variation
is almost surely at most as large at `s` as at `t`. Nothing is assumed on the paths. For
right-continuous paths the exceptional set can be chosen independently of `s` and `t`, see
`ContinuousLinearMap.IsCovariation.ae_monotone`. -/
theorem ae_apply_le (hB : ∀ x, 0 ≤ B x x) (h : B.IsCovariation X X P V) {s t : ι} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, V s ω ≤ V t ω := by
  rcases hst.eq_or_lt with rfl | hst
  · exact ae_of_all _ fun _ ↦ le_rfl
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  have := isCountablyGenerated_atTop_of_eventually_le_leftStep hD
  -- Along finite sets containing `s`, the sum up to `s` is a part of the sum up to `t`.
  have hD' : ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (insert s (D n)).leftStep t := fun t a ha ↦
    (hD t a ha).mono fun n hn ↦
      hn.trans (Finset.leftStep_le_leftStep_of_subset (Finset.subset_insert _ _) t)
  obtain ⟨φ, -, hφ⟩ := (isCovariation_iff.1 h _ hD').exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hφ] with ω hω
  exact le_of_tendsto_of_tendsto' ((hω t).tendsto_at hst.le) ((hω t).tendsto_at self_mem_Iic)
    fun n ↦ Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun _ _ _ ↦ hB _

/-- **The quadratic variation is nondecreasing.** If `B x x ≥ 0` for all `x`, the quadratic
variation of a process with almost surely right-continuous paths has almost surely nondecreasing
paths. -/
theorem ae_monotone (hB : ∀ x, 0 ≤ B x x) (h : B.IsCovariation X X P V)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) : ∀ᵐ ω ∂P, Monotone (V · ω) :=
  Probability.ae_monotone_of_ae_le_of_isRightContinuous (fun _ _ hst ↦ h.ae_apply_le hB hst)
    (h.ae_isRightContinuous hX hX)

/-- If `B x x ≥ 0` for all `x`, the quadratic variation is almost surely nonnegative at all times.
Nothing is assumed on the paths. -/
theorem ae_forall_nonneg (hB : ∀ x, 0 ≤ B x x) (h : B.IsCovariation X X P V) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ V t ω := by
  obtain ⟨D, -, hD⟩ := exists_seq_finset_eventually_le_leftStep ι
  have := isCountablyGenerated_atTop_of_eventually_le_leftStep hD
  obtain ⟨φ, -, hφ⟩ := (isCovariation_iff.1 h D hD).exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hφ] with ω hω t
  exact ge_of_tendsto' ((hω t).tendsto_at self_mem_Iic) fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ hB _

/-- **The jumps of a process are locally square summable.** Let `B x x ≥ 0` for all `x`, and let
`X` be a process with almost surely càdlàg paths. Then almost surely, for all `s ≤ t`, the sum of
the `B (ΔX r) (ΔX r)` over the times `r` of `(s, t]` is at most the increment of the quadratic
variation of `X` between `s` and `t`. For `B` the inner product, these terms are the squared norms
of the jumps. The sum is taken in `ℝ≥0∞`: the bound shows that it is finite. -/
theorem ae_forall_tsum_jump_le (hB : ∀ x, 0 ≤ B x x) (h : B.IsCovariation X X P V)
    (hX : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∀ᵐ ω ∂P, ∀ s t, ∑' r : Ioc s t, ENNReal.ofReal
        (B (X r ω - leftLimProcess X r ω) (X r ω - leftLimProcess X r ω)) ≤
      ENNReal.ofReal (V t ω - V s ω) := by
  filter_upwards [h.ae_forall_tendsto_coe_Iio_atTop,
    h.ae_monotone hB (hX.mono fun _ hω ↦ hω.isRightContinuous), hX] with ω hω hmono hXω s t
  have hX' (r : ι) := tendsto_coe_Iio_leftLimProcess (hXω.tendsto_nhdsLT r)
  have hle := eVariationOn.tsum_edist_le_of_tendsto (g := (V · ω)) (a := s) (b := t)
    fun r _ ↦ hω r _ _ (hX' r) (hX' r)
  have hvar := (hmono.monotoneOn univ).eVariationOn_eq (mem_univ s) (mem_univ t)
  rw [univ_inter] at hvar
  refine (tsum_le_tsum fun r ↦ ?_).trans (hle.trans_eq hvar)
  rw [edist_comm, edist_dist, Real.dist_eq, sub_sub_cancel, abs_of_nonneg (hB _)]

omit [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] in
/-- The quadratic variation of `a • X + b • Y`, for a symmetric bilinear map. -/
private lemma smul_add_smul_self (hB : B.flip = B) (hU : B.IsCovariation X X P U)
    (hV : B.IsCovariation X Y P V) (hW : B.IsCovariation Y Y P W) (a b : ℝ) :
    B.IsCovariation (a • X + b • Y) (a • X + b • Y) P
      fun t ω ↦ a ^ 2 * U t ω + 2 * a * b * V t ω + b ^ 2 * W t ω := by
  convert ((hU.const_smul_left a).const_smul_right a).add_add_self hB
    ((hV.const_smul_left a).const_smul_right b) ((hW.const_smul_left b).const_smul_right b) using 1
  ext t ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Monotonicity of the quadratic form in the brackets.** Let `B` be symmetric with `B x x ≥ 0`
for all `x`, let `X` and `Y` be processes with almost surely right-continuous paths, with quadratic
variations `U` and `W` and covariation `V`. Then for all real `a` and `b`, almost surely
`a² U + 2 a b V + b² W`, the quadratic variation of `a X + b Y`, is nondecreasing. -/
theorem ae_monotone_quadraticForm (hB : ∀ x, 0 ≤ B x x) (hB' : B.flip = B)
    (hU : B.IsCovariation X X P U) (hV : B.IsCovariation X Y P V) (hW : B.IsCovariation Y Y P W)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hY : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
    (a b : ℝ) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ a ^ 2 * U t ω + 2 * a * b * V t ω + b ^ 2 * W t ω :=
  (smul_add_smul_self hB' hU hV hW a b).ae_monotone hB <| by
    filter_upwards [hX, hY] with ω hXω hYω using (hXω.const_smul a).add (hYω.const_smul b)

/-- **The Cauchy–Schwarz inequality for the increments of the covariation.** Let `B` be symmetric
with `B x x ≥ 0` for all `x`, let `X` and `Y` be processes with almost surely right-continuous
paths, with quadratic variations `U` and `W` and covariation `V`. Then almost surely
`(V t - V s) ^ 2 ≤ (U t - U s) (W t - W s)` for all `s` and `t`. -/
theorem ae_forall_sq_sub_le_mul (hB : ∀ x, 0 ≤ B x x) (hB' : B.flip = B)
    (hU : B.IsCovariation X X P U) (hV : B.IsCovariation X Y P V) (hW : B.IsCovariation Y Y P W)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hY : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ s t, (V t ω - V s ω) ^ 2 ≤ (U t ω - U s ω) * (W t ω - W s ω) := by
  -- The quadratic variation of `X + q Y` is nondecreasing, for every rational `q`.
  have hmono (q : ℚ) : ∀ᵐ ω ∂P, Monotone fun t ↦ U t ω + 2 * q * V t ω + q ^ 2 * W t ω := by
    simpa only [one_pow, one_mul, mul_one] using
      ae_monotone_quadraticForm hB hB' hU hV hW hX hY 1 q
  filter_upwards [ae_all_iff.2 hmono] with ω hω s t
  exact sq_sub_le_mul_of_forall_rat_monotone hω s t

/-- **The covariation is bounded by the quadratic variations.** Let `B` be symmetric with
`B x x ≥ 0` for all `x`, and let `X` and `Y` be processes with quadratic variations `U` and `W` and
covariation `V`. Then almost surely `|V t| ≤ √(U t) √(W t)` for all `t`. Nothing is assumed on the
paths. -/
theorem ae_forall_abs_le (hB : ∀ x, 0 ≤ B x x) (hB' : B.flip = B)
    (hU : B.IsCovariation X X P U) (hV : B.IsCovariation X Y P V) (hW : B.IsCovariation Y Y P W) :
    ∀ᵐ ω ∂P, ∀ t, |V t ω| ≤ √(U t ω) * √(W t ω) := by
  -- The quadratic variation of `X + q Y` is nonnegative, for every rational `q`.
  have hnonneg (q : ℚ) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ U t ω + 2 * q * V t ω + q ^ 2 * W t ω := by
    simpa only [one_pow, one_mul, mul_one] using
      (smul_add_smul_self hB' hU hV hW 1 q).ae_forall_nonneg hB
  filter_upwards [ae_all_iff.2 hnonneg, hU.ae_forall_nonneg hB] with ω hω hU_nonneg t
  rw [← Real.sqrt_mul (hU_nonneg t)]
  exact Real.abs_le_sqrt (sq_le_mul_of_forall_rat_nonneg fun q ↦ hω q t)

/-- Let `B` be symmetric with `B x x ≥ 0` for all `x`. The covariation of two processes with almost
surely right-continuous paths, which have quadratic variations, almost surely has paths of locally
bounded variation. -/
theorem ae_locallyBoundedVariationOn (hB : ∀ x, 0 ≤ B x x) (hB' : B.flip = B)
    (hU : B.IsCovariation X X P U) (hV : B.IsCovariation X Y P V) (hW : B.IsCovariation Y Y P W)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hY : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω)) :
    ∀ᵐ ω ∂P, LocallyBoundedVariationOn (V · ω) univ := by
  filter_upwards [ae_forall_sq_sub_le_mul hB hB' hU hV hW hX hY, hU.ae_monotone hB hX,
    hW.ae_monotone hB hY] with ω hω hUω hWω
  refine (hUω.monotoneOn univ).locallyBoundedVariationOn_of_sq_dist_le (hWω.monotoneOn univ)
    fun a _ b _ _ ↦ ?_
  rw [dist_comm, Real.dist_eq, sq_abs]
  exact hω a b

/-- **Kunita–Watanabe inequality.** Let `B` be symmetric with `B x x ≥ 0` for all `x`, and let `X`
and `Y` be processes with almost surely right-continuous paths, with quadratic variations `U` and
`W` and covariation `V`. Then almost surely, for every set `s` of times and all `H, K ≥ 0` which are
a.e.-measurable for `dU` and `dW` restricted to `s`,
`∫ₛ H K |dV| ≤ (∫ₛ H² dU)^(1/2) (∫ₛ K² dW)^(1/2)`, where `|dV|` is the Stieltjes measure of the
cumulative variation of the path of `V`. The exceptional null set depends neither on `s` nor on `H`
and `K`, so that these may be random. -/
theorem ae_forall_setLIntegral_mul_le [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
    (hB : ∀ x, 0 ≤ B x x) (hB' : B.flip = B)
    (hU : B.IsCovariation X X P U) (hV : B.IsCovariation X Y P V) (hW : B.IsCovariation Y Y P W)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hY : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω)) :
    ∀ᵐ ω ∂P, ∀ (s : Set ι) (H K : ι → ℝ≥0∞),
      AEMeasurable H ((stieltjesMeasureOfMono (U · ω)).restrict s) →
      AEMeasurable K ((stieltjesMeasureOfMono (W · ω)).restrict s) →
      ∫⁻ r in s, H r * K r ∂stieltjesMeasureOfMono (variationOnFromTo (V · ω) univ ⊥) ≤
        (∫⁻ r in s, H r ^ 2 ∂stieltjesMeasureOfMono (U · ω)) ^ (2 : ℝ)⁻¹ *
          (∫⁻ r in s, K r ^ 2 ∂stieltjesMeasureOfMono (W · ω)) ^ (2 : ℝ)⁻¹ := by
  filter_upwards [ae_forall_sq_sub_le_mul hB hB' hU hV hW hX hY, hU.ae_monotone hB hX,
    hW.ae_monotone hB hY, hU.ae_isRightContinuous hX hX, hW.ae_isRightContinuous hY hY]
    with ω hω hUω hWω hUc hWc s H K hH hK
  refine hUω.setLIntegral_mul_stieltjesMeasureOfMono_variationOnFromTo_le hUc hWω hWc
    (fun a b _ ↦ ?_) ⊥ hH hK
  rw [dist_comm, Real.dist_eq, sq_abs]
  exact hω a b

end Quadratic

end ContinuousLinearMap.IsCovariation
