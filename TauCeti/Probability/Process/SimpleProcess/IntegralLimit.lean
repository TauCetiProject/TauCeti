/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.MeasureTheory.Function.LpSeminorm.Cauchy
import TauCeti.MeasureTheory.Function.LpSeminorm.UniformConvergence
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.Approximation
import TauCeti.Probability.Process.SimpleProcess.Map

/-!
# Limits of elementary integrals under a maximal inequality

Let `X` be a process, `S ω` a set of times which may depend on `ω`, and `ν` a measure on `ι × Ω`. We
suppose that the elementary integrals of the simple processes `U` against `X` satisfy the maximal
inequality `‖sup_{t ∈ S} ‖(U ●[B] X)_t‖‖_{Lᵖ(P)} ≤ ‖U‖_{Lᵖ(ν)}`, with `1 ≤ p`. Let `W n` be simple
processes which tend to a process `V` in `Lᵖ(ν)`.

* If the increments of `W` are summable in `Lᵖ(ν)` and the integrals take their values in a complete
  space, then almost surely `W n ●[B] X` converges uniformly on `S`.
* If almost surely `W n ●[B] X` converges to a process `Y` pointwise on `S`, then `Y` satisfies the
  approximation inequality `‖sup_{t ∈ S} ‖(U ●[B] X)_t - Y_t‖‖_{Lᵖ(P)} ≤ ‖U - V‖_{Lᵖ(ν)}` for every
  simple process `U`. In particular `W n ●[B] X` tends to `Y` for the `Lᵖ` seminorm of the maximal
  function on `S`, and `Y` is unique on `S` up to a null set.

The elementary integral therefore extends to the strongly predictable processes `V` in `Lᵖ(ν)`, when
the values are in a complete space, `ν` is finite and `p < ∞`.

This is the common part of several constructions of the stochastic integral, with `‖B‖ ≤ 1`. The
maximal inequality holds with `p = 2` for a càdlàg square-integrable martingale `X` with values in a
Hilbert space, when the integrals also take their values in a Hilbert space; then `ν` is a multiple
of the Doléans measure of the predictable quadratic variation of `X` and `S` is the set of all
times. It holds with `p = 1` for a right-continuous process `X` of integrable variation, with values
in any normed space. For a càdlàg semimartingale, again with Hilbert spaces, it holds with `p = 2`
for a sequence of measures `ν k`, with `S k = {t | t < τ k}` for the stopping times `τ k` of a
localizing sequence. For this reason the existence theorem is stated for countably many pairs
`(S k, ν k)`: it gives one process `Y` which is the limit for all of them, and no gluing is needed.

The maximal inequality is stated with the seminorm `eLpNorm`, which is `∞` on functions that are not
almost everywhere strongly measurable. When its right-hand side is finite, it therefore contains the
almost everywhere strong measurability of the supremum. For `p = 2`,
`TauCeti.eLpNorm_two_sq_eq_lintegral_sq` and `ENNReal.iSup_pow_of_ne_zero` relate it to the integral
of the supremum of the squares.

## Main statements

* `TauCeti.SimpleProcess.exists_forall_eLpNorm_iSup_integral_sub_le`: existence of the limit `Y`,
  for countably many maximal inequalities. It is strongly adapted if `X` is strongly adapted.
* `TauCeti.SimpleProcess.ae_tendstoUniformlyOn_limUnder_integral`: almost sure uniform convergence
  of `W n ●[B] X` when the increments of `W` are summable in `Lᵖ(ν)`.
* `TauCeti.SimpleProcess.eLpNorm_iSup_integral_sub_le`: the approximation inequality for the limit.
* `TauCeti.SimpleProcess.eLpNorm_iSup_le_of_tendsto_integral`: the maximal inequality for the limit.
* `TauCeti.SimpleProcess.eLpNorm_iSup_integral_sub_integral_le_of_assoc`: the approximation
  inequality for the integral of a simple process against the limit `Y`, by associativity.
* `TauCeti.SimpleProcess.ae_eq_of_tendsto_integral`: the limit does not depend on the approximating
  sequence.
* `TauCeti.SimpleProcess.ae_continuousWithinAt_Ioi_of_tendstoUniformlyOn_integral`: if `X` is
  right-continuous and `W n ●[B] X` converges uniformly on `S`, almost surely, then almost surely
  the limit is right-continuous at the times `t` such that `S` contains a right neighbourhood of
  `t`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1,
  Lemmas 1 to 3, and §24.4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Construction.lean` by Rémy Degenne, declarations
`ae_tendstoUniformlyOn_of_controlNormSq_le`, `ae_eq_of_tendsto_lintegral_iSup` and
`ae_eq_of_tendsto_controlNormSq`. There the exponent is `2` and the maximal inequality is the one
defining a control process.
-/

public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [MeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {V : ι → Ω → E}
  {Y Y' : ι → Ω → G} {W W' : ℕ → SimpleProcess E 𝓕} {S : Ω → Set ι} {ν : Measure (ι × Ω)}
  {p : ℝ≥0∞}

/-! ### Convergence of the elementary integrals -/

/-- The maximal function of the difference of two elementary integrals is bounded by the distance
of the simple processes. -/
private theorem eLpNorm_iSup_integral_sub_integral_le
    (hB : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U) p ν) (U U' : SimpleProcess E 𝓕) :
    eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω - (U' ●[B] X) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U - uncurry ⇑U') p ν := by
  have h := hB (U - U')
  rw [integral_sub_left, coe_sub, uncurry_sub] at h
  simpa only [Pi.sub_apply] using h

/-- If the increments of `W` are summable in `Lᵖ(ν)`, then so are the maximal functions of the
increments of the elementary integrals. -/
private theorem tsum_eLpNorm_iSup_edist_integral_succ_ne_top
    (hB : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U) p ν)
    (hW : ∑' n, eLpNorm (uncurry ⇑(W (n + 1)) - uncurry ⇑(W n)) p ν ≠ ∞) :
    ∑' n, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, edist ((W n ●[B] X) t ω) ((W (n + 1) ●[B] X) t ω)) p P ≠
      ∞ := by
  refine ne_top_of_le_ne_top hW (tsum_le_tsum fun n ↦ ?_)
  rw [eLpNorm_sub_comm]
  simpa only [eDist_eq_eNorm_sub] using eLpNorm_iSup_integral_sub_integral_le hB (W n) (W (n + 1))

/-- **Almost sure uniform convergence.** Under the maximal inequality on `S` for the measure `ν`, if
the increments of a sequence `W` of simple processes are summable in `Lᵖ(ν)`, then almost surely the
elementary integrals `W n ●[B] X` converge uniformly on `S`. -/
theorem ae_tendstoUniformlyOn_limUnder_integral [CompleteSpace G] (hp : 1 ≤ p)
    (hB : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U) p ν)
    (hW : ∑' n, eLpNorm (uncurry ⇑(W (n + 1)) - uncurry ⇑(W n)) p ν ≠ ∞) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ (W n ●[B] X) t ω)
      (fun t ↦ limUnder atTop fun n ↦ (W n ●[B] X) t ω) atTop (S ω) :=
  ae_tendstoUniformlyOn_limUnder_of_tsum_eLpNorm_iSup_edist_succ_ne_top
    (Y := fun n ↦ W n ●[B] X) hp (tsum_eLpNorm_iSup_edist_integral_succ_ne_top hB hW)

/-- **The approximation inequality.** Under the maximal inequality on `S` for the measure `ν`, if
simple processes `W n` tend to `V` in `Lᵖ(ν)` and `W n ●[B] X` tends to `Y` pointwise on `S`, almost
surely, then the maximal function on `S` of `U ●[B] X - Y` is bounded in `Lᵖ` by the distance of
`U` to `V` in `Lᵖ(ν)`, for every simple process `U`. -/
theorem eLpNorm_iSup_integral_sub_le (hp : 1 ≤ p)
    (hB : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U) p ν)
    (hW : Tendsto (fun n ↦ eLpNorm (uncurry ⇑(W n) - uncurry V) p ν) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t ∈ S ω, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (U : SimpleProcess E 𝓕) :
    eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω - Y t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U - uncurry V) p ν := by
  -- Along a subsequence with summable errors, the elementary integrals converge uniformly.
  obtain ⟨φ, hφ, hlt⟩ := extraction_forall_of_eventually fun n ↦
    hW.eventually_lt_const (ENNReal.pow_pos (a := 2⁻¹) (by simp) n)
  have hsum : ∑' n, eLpNorm (uncurry ⇑(W (φ n)) - uncurry V) p ν ≠ ∞ :=
    ((tsum_le_tsum fun n ↦ (hlt n).le).trans_lt (by simp)).ne
  have hunif : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ (W (φ n) ●[B] X) t ω)
      (fun t ↦ Y t ω) atTop (S ω) :=
    ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_edist_succ_ne_top (Y := fun n ↦ W (φ n) ●[B] X) hp
      (tsum_eLpNorm_iSup_edist_integral_succ_ne_top (W := fun n ↦ W (φ n)) hB
        (tsum_eLpNorm_succ_sub_ne_top hsum))
      (hY.mono fun ω hω t ht ↦ (hω t ht).comp hφ.tendsto_atTop)
  refine eLpNorm_iSup_le_of_ae_tendstoUniformlyOn
    (Y := fun n t ω ↦ (U ●[B] X) t ω - (W (φ n) ●[B] X) t ω)
    (Z := fun t ω ↦ (U ●[B] X) t ω - Y t ω)
    (c := fun n ↦ eLpNorm (uncurry ⇑U - uncurry V) p ν +
      eLpNorm (uncurry ⇑(W (φ n)) - uncurry V) p ν)
    (hunif.mono fun ω hω ↦ TendstoUniformlyOn.const_left.sub hω) (fun n ↦ ?_) ?_
  · refine (eLpNorm_iSup_integral_sub_integral_le hB U (W (φ n))).trans ?_
    rw [← sub_sub_sub_cancel_right (uncurry ⇑U) (uncurry ⇑(W (φ n))) (uncurry V)]
    exact eLpNorm_sub_le hp
  · simpa using tendsto_const_nhds.add (hW.comp hφ.tendsto_atTop)

/-- **The maximal inequality for the limit.** The maximal inequality on `S` for the measure `ν`
passes from the elementary integrals to their limits: if simple processes `W n` tend to `V` in
`Lᵖ(ν)` and `W n ●[B] X` tends to `Y` pointwise on `S`, almost surely, then the maximal function of
`Y` on `S` is bounded in `Lᵖ` by the seminorm of `V` in `Lᵖ(ν)`. -/
theorem eLpNorm_iSup_le_of_tendsto_integral (hp : 1 ≤ p)
    (hB : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U) p ν)
    (hW : Tendsto (fun n ↦ eLpNorm (uncurry ⇑(W n) - uncurry V) p ν) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t ∈ S ω, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω))) :
    eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖Y t ω‖ₑ) p P ≤ eLpNorm (uncurry V) p ν := by
  have h := eLpNorm_iSup_integral_sub_le hp hB hW hY 0
  simpa only [integral_zero_left, Pi.zero_apply, zero_sub, eNorm_neg, coe_zero,
    uncurry_zero, eLpNorm_neg] using h

/-- **Associativity for the limits, as an approximation inequality.** Let the bilinear maps satisfy
`B₁ (x, B(y, z)) = B₄ (B₃ (x, y), z)`, and let the elementary integrals for `B₄` against `X` satisfy
the maximal inequality on `S` for the measure `ν`, where `S ω` contains with a time all earlier
ones. If simple processes `W n` tend to `V` in `Lᵖ(ν)` and `W n ●[B] X` tends to `Y` pointwise on
`S`, almost surely, then for all simple processes `U` and `Z` the maximal function on `S` of
`Z ●[B₄] X - U ●[B₁] Y` is bounded in `Lᵖ` by the distance of `Z` to `B₃(U, V)` in `Lᵖ(ν)`. -/
theorem eLpNorm_iSup_integral_sub_integral_le_of_assoc {E' H J : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [TopologicalSpace ι] [OrderClosedTopology ι]
    [OpensMeasurableSpace ι] {B₁ : E' →L[ℝ] G →L[ℝ] H} {B₃ : E' →L[ℝ] E →L[ℝ] J}
    {B₄ : J →L[ℝ] F →L[ℝ] H} (h_assoc : ∀ x y z, B₁ x (B y z) = B₄ (B₃ x y) z) (hp : 1 ≤ p)
    (hB : ∀ U : SimpleProcess J 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B₄] X) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U) p ν)
    (hS : ∀ ω, IsLowerSet (S ω))
    (hW : Tendsto (fun n ↦ eLpNorm (uncurry ⇑(W n) - uncurry V) p ν) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t ∈ S ω, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (U : SimpleProcess E' 𝓕) (Z : SimpleProcess J 𝓕) :
    eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(Z ●[B₄] X) t ω - (U ●[B₁] Y) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑Z - uncurry fun t ω ↦ B₃ (U t ω) (V t ω)) p ν := by
  refine eLpNorm_iSup_integral_sub_le (W := fun n ↦ map₂ B₃ U (W n)) hp hB ?_ ?_ Z
  · -- `U` is bounded, so `B₃(U, W n)` tends to `B₃(U, V)` in `Lᵖ(ν)`
    obtain ⟨C, hC⟩ := U.exists_norm_coe_le
    have hlim := ENNReal.Tendsto.const_mul (a := .ofReal (‖B₃‖ * C)) hW (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hW.eventually_lt_const ENNReal.zero_lt_top] with n hn
    have hmeas : AEStronglyMeasurable (uncurry ⇑(W n) - uncurry V) ν := by
      by_contra h
      exact hn.ne (eLpNorm_of_not_aestronglyMeasurable h)
    have hU : StronglyMeasurable (uncurry ⇑U) :=
      U.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod
    have h_eq : (uncurry ⇑(map₂ B₃ U (W n)) - uncurry fun t ω ↦ B₃ (U t ω) (V t ω)) =
        fun q ↦ B₃ (uncurry ⇑U q) ((uncurry ⇑(W n) - uncurry V) q) := by
      ext q
      simp [uncurry_def]
    rw [h_eq]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (B₃.continuous₂.comp_aestronglyMeasurable (hU.aestronglyMeasurable.prodMk hmeas))
      (ae_of_all _ fun q ↦ (B₃.le_opNorm₂ _ _).trans ?_) p
    gcongr
    exact hC q.1 q.2
  · filter_upwards [hY] with ω hω t ht
    simp only [← integral_assoc h_assoc]
    exact U.tendsto_integral_apply fun s hs ↦ hω s (hS ω hs ht)

/-- **Independence of the approximating sequence.** Under the maximal inequality on `S` for the
measure `ν`, if `W n - W' n` tends to `0` in `Lᵖ(ν)` and the elementary integrals `W n ●[B] X` and
`W' n ●[B] X` tend to `Y` and `Y'` pointwise on `S`, almost surely, then almost surely `Y = Y'` on
`S`. -/
theorem ae_eq_of_tendsto_integral (hp : 1 ≤ p)
    (hB : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U) p ν)
    (hWW' : Tendsto (fun n ↦ eLpNorm (uncurry ⇑(W n) - uncurry ⇑(W' n)) p ν) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t ∈ S ω, Tendsto (fun n ↦ (W n ●[B] X) t ω) atTop (𝓝 (Y t ω)))
    (hY' : ∀ᵐ ω ∂P, ∀ t ∈ S ω, Tendsto (fun n ↦ (W' n ●[B] X) t ω) atTop (𝓝 (Y' t ω))) :
    ∀ᵐ ω ∂P, ∀ t ∈ S ω, Y t ω = Y' t ω := by
  -- The differences `W n - W' n` approximate the process `0`.
  have h := eLpNorm_iSup_le_of_tendsto_integral (V := ⇑(0 : SimpleProcess E 𝓕)) (Y := Y - Y')
    (W := fun n ↦ W n - W' n) hp hB
    (hWW'.congr fun n ↦ by rw [coe_sub, uncurry_sub, coe_zero, uncurry_zero, sub_zero]) (by
      filter_upwards [hY, hY'] with ω h h' t ht
      refine ((h t ht).sub (h' t ht)).congr fun n ↦ ?_
      rw [integral_sub_left, Pi.sub_apply, Pi.sub_apply])
  rw [coe_zero, uncurry_zero, eLpNorm_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne'] at h
  filter_upwards [h] with ω hω t ht
  have := (ENNReal.iSup_eq_zero.1 (ENNReal.iSup_eq_zero.1 hω t)) ht
  simpa [sub_eq_zero] using this

/-! ### Consequences of the approximation inequality -/

/-- If `Y` satisfies the approximation inequality for `V`, then almost surely `W n ●[B] X` converges
to `Y` uniformly on `S`, for every sequence `W` of simple processes with summable distances to `V`
in `Lᵖ(ν)`. -/
theorem ae_tendstoUniformlyOn_integral_of_forall_eLpNorm_iSup_integral_sub_le (hp : 1 ≤ p)
    (hY : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω - Y t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U - uncurry V) p ν)
    (hW : ∑' n, eLpNorm (uncurry ⇑(W n) - uncurry V) p ν ≠ ∞) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ (W n ●[B] X) t ω) (fun t ↦ Y t ω) atTop (S ω) :=
  ae_tendstoUniformlyOn_of_tsum_eLpNorm_iSup_edist_ne_top (Y := fun n ↦ W n ●[B] X) hp
    (ne_top_of_le_ne_top hW (tsum_le_tsum fun n ↦ by
      simpa only [eDist_eq_eNorm_sub] using hY (W n)))

/-- Two processes which satisfy the approximation inequality for the same `V` are almost surely
equal on `S`, if some sequence of simple processes has summable distances to `V` in `Lᵖ(ν)`. -/
theorem ae_eq_of_forall_eLpNorm_iSup_integral_sub_le (hp : 1 ≤ p)
    (hY : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω - Y t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U - uncurry V) p ν)
    (hY' : ∀ U : SimpleProcess E 𝓕, eLpNorm (fun ω ↦ ⨆ t ∈ S ω, ‖(U ●[B] X) t ω - Y' t ω‖ₑ) p P ≤
      eLpNorm (uncurry ⇑U - uncurry V) p ν)
    (hW : ∑' n, eLpNorm (uncurry ⇑(W n) - uncurry V) p ν ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t ∈ S ω, Y t ω = Y' t ω := by
  filter_upwards [ae_tendstoUniformlyOn_integral_of_forall_eLpNorm_iSup_integral_sub_le hp hY hW,
    ae_tendstoUniformlyOn_integral_of_forall_eLpNorm_iSup_integral_sub_le hp hY' hW]
    with ω h h' t ht
  exact tendsto_nhds_unique (h.tendsto_at ht) (h'.tendsto_at ht)

omit [MeasurableSpace ι] in
/-- **Right-continuity of the limit.** If `X` has right-continuous paths and `W n ●[B] X` converges
to `Y` uniformly on `S`, almost surely, then almost surely the path of `Y` is right-continuous at
each time `t` such that `S` contains a right neighbourhood of `t`. -/
theorem ae_continuousWithinAt_Ioi_of_tendstoUniformlyOn_integral [TopologicalSpace ι]
    [OrderClosedTopology ι] (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hY : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t ↦ (W n ●[B] X) t ω) (fun t ↦ Y t ω) atTop (S ω)) :
    ∀ᵐ ω ∂P, ∀ t, S ω ∈ 𝓝[≥] t → ContinuousWithinAt (Y · ω) (Ioi t) t := by
  filter_upwards [hX, hY] with ω hXω hYω t ht
  exact (hYω.tendstoUniformlyOnFilter.mono_right (le_principal_iff.2
    (nhdsWithin_mono t Ioi_subset_Ici_self ht))).tendsto_of_eventually_tendsto
    (.of_forall fun n ↦ (W n).isRightContinuous_integral hXω t)
    (hYω.tendsto_at (mem_of_mem_nhdsWithin self_mem_Ici ht))

/-! ### Existence of the limit -/

/-- **Existence of the limit.** Suppose that the elementary integrals against `X` satisfy the
maximal inequality on `S k` for a finite measure `ν k`, for countably many `k`, with `1 ≤ p < ∞`.
For every strongly predictable process `V` which is in `Lᵖ(ν k)` for all `k`, there is a process `Y`
which satisfies the approximation inequality for `V`, on `S k` and for the measure `ν k`, for all
`k`. Its values are strongly measurable if those of `X` are, and it is strongly adapted if `X` is
strongly adapted, without completing the filtration. -/
theorem exists_forall_eLpNorm_iSup_integral_sub_le {κ : Type*} [Countable κ] [CompleteSpace G]
    [(atTop : Filter ι).IsCountablyGenerated] [TopologicalSpace ι] [OrderClosedTopology ι]
    [OpensMeasurableSpace ι] {S : κ → Ω → Set ι} {ν : κ → Measure (ι × Ω)}
    [∀ k, IsFiniteMeasure (ν k)] (hp_one : 1 ≤ p) (hp : p ≠ ∞)
    (hB : ∀ k (U : SimpleProcess E 𝓕),
      eLpNorm (fun ω ↦ ⨆ t ∈ S k ω, ‖(U ●[B] X) t ω‖ₑ) p P ≤ eLpNorm (uncurry ⇑U) p (ν k))
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : ∀ k, MemLp (uncurry V) p (ν k)) :
    ∃ Y : ι → Ω → G, ((∀ t, StronglyMeasurable (X t)) → ∀ t, StronglyMeasurable (Y t)) ∧
      (StronglyAdapted 𝓕 X → StronglyAdapted 𝓕 Y) ∧
      ∀ k (U : SimpleProcess E 𝓕), eLpNorm (fun ω ↦ ⨆ t ∈ S k ω, ‖(U ●[B] X) t ω - Y t ω‖ₑ) p P ≤
        eLpNorm (uncurry ⇑U - uncurry V) p (ν k) := by
  obtain ⟨W, hW⟩ := exists_seq_forall_tsum_eLpNorm_sub_ne_top hp_one hp hV hV_mem
  refine ⟨fun t ω ↦ limUnder atTop fun n ↦ (W n ●[B] X) t ω,
    fun hX t ↦ .limUnder fun n ↦ (W n).stronglyMeasurable_integral hX t,
    fun hX t ↦ ?_, fun k ↦ ?_⟩
  · let : MeasurableSpace Ω := 𝓕 t
    exact .limUnder fun n ↦ (W n).stronglyAdapted_integral hX t
  · refine eLpNorm_iSup_integral_sub_le hp_one (hB k)
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hW k)) ?_
    exact (ae_tendstoUniformlyOn_limUnder_integral hp_one (hB k)
      (tsum_eLpNorm_succ_sub_ne_top (hW k))).mono fun ω hω t ht ↦ hω.tendsto_at ht

end TauCeti.SimpleProcess
