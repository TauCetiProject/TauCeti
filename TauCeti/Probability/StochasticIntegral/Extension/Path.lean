/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Topology.Order.Cadlag.UniformLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Order

/-!
# Paths and jumps of the stochastic integral

Let `I` be an extension of the elementary integral against a process `X`, for a continuous bilinear
map `B`, and let `V` be a predictable process of its domain. This file describes the paths of `I V`.
They are almost surely right-continuous, càdlàg or continuous if those of `X` are, and the jump of
`I V` at a time `t` is `B (V t) (ΔX t)`: the left limit of `I V` at `t` is
`I V t - B (V t) (X t - l)`, where `l` is the left limit of `X` at `t`. The almost sure event does
not depend on `t`.

These properties hold for the elementary integrals and are preserved by sums and by the uniform
limits on the intervals `Iic T`. They then hold for all predictable processes of the domain by
`TauCeti.IsElementaryIntegralExtension.ae_induction`. The extension is
arbitrary, so the results apply to every construction of the stochastic integral.

The jump formula is proved for the limits along any filter of times `< t` which eventually pass
every `u < t`. This gives the topological left limits, and also the left values along `atTop` on
`Iio t`, which are the values at the predecessor of `t` when there is one. In discrete time, where
topological left limits carry no information, the second form gives the increments of `I V`.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.apply_bot_ae_eq_zero`: the integral vanishes at `⊥`.
* `TauCeti.IsElementaryIntegralExtension.ae_isRightContinuous`,
  `TauCeti.IsElementaryIntegralExtension.ae_isCadlag`,
  `TauCeti.IsElementaryIntegralExtension.ae_continuous`: regularity of the paths of the integral.
* `TauCeti.IsElementaryIntegralExtension.ae_forall_tendsto_of_forall_lt`: the left values of the
  integral, with the special cases
  `TauCeti.IsElementaryIntegralExtension.ae_forall_tendsto_coe_Iio_atTop` and
  `TauCeti.IsElementaryIntegralExtension.ae_forall_tendsto_nhdsLT`.
* `TauCeti.IsElementaryIntegralExtension.ae_forall_sub_leftLim_eq`: the **jump formula**, with
  `Function.leftLim`.
* `TauCeti.IsElementaryIntegralExtension.ae_forall_sub_leftLimProcess_eq`: the **jump formula**,
  with the left-limit process `MeasureTheory.leftLimProcess`, which also gives the increments in
  discrete time.
* `TauCeti.IsElementaryIntegralExtension.ae_forall_continuousWithinAt_Iio`: the integral jumps only
  when the integrator does.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter IX.

## Provenance

The statements follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`BrownianMotion/Integral/Jump.lean` by Rémy Degenne, declarations `ae_isCadlag_stochIntegral`,
`ae_jump_stochIntegral` and `ae_jump_stochIntegral_eq_zero`. They are about the integral built from
a control process of the integrator; here the extension of the elementary integral is arbitrary. The
proofs were written for this file from the mathematics.
-/

public section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology TauCeti.SimpleProcess

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [(atTop : Filter ι).IsCountablyGenerated]
  {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)} {V : ι → Ω → E}

/-! ### Initial value and regularity of the paths -/

/-- The integral of a predictable process vanishes at the initial time. -/
theorem apply_bot_ae_eq_zero (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) : I V ⊥ =ᵐ[P] 0 :=
  hI.ae_induction (p := fun _ _ y ↦ y ⊥ = 0) (fun W ↦ ae_of_all _ fun ω ↦ by simp)
    (fun _ _ _ _ _ hy hz ↦ by simp [hy, hz])
    (fun _ _ _ _ _ hy _ h_lim ↦ tendsto_nhds_unique ((h_lim ⊥).tendsto_at self_mem_Iic)
      (by simp [hy])) hV hVS

section Topology

variable [TopologicalSpace ι]

/-- If the paths of the integrator are almost surely right-continuous, so are the paths of the
integral of a predictable process. -/
theorem ae_isRightContinuous [OrderClosedTopology ι]
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, IsRightContinuous (I V · ω) :=
  hI.ae_induction (p := fun _ _ y ↦ IsRightContinuous y)
    (fun W ↦ hX.mono fun _ ↦ W.isRightContinuous_integral)
    (fun _ _ _ _ _ hy hz ↦ hy.add hz)
    (fun _ _ _ _ _ hy _ h_lim ↦
      (tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic h_lim).isRightContinuous
        (.of_forall hy)) hV hVS

/-- If the paths of the integrator are almost surely continuous, so are the paths of the integral of
a predictable process. -/
theorem ae_continuous [ClosedIciTopology ι] [ContinuousInf ι]
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, Continuous (I V · ω) :=
  hI.ae_induction (p := fun _ _ y ↦ Continuous y) (fun W ↦ hX.mono fun _ ↦ W.continuous_integral)
    (fun _ _ _ _ _ hy hz ↦ hy.add hz)
    (fun _ _ _ _ _ hy _ h_lim ↦
      (tendstoLocallyUniformly_of_forall_tendstoUniformlyOn_Iic h_lim).continuous (.of_forall hy))
    hV hVS

end Topology

/-! ### Jumps -/

/-- **Left values of the integral, along any filter.** Almost surely, for every time `t`: if the
path of the integrator `X` tends to `l` along times `< t` which eventually pass every `u < t`, then
the path of the integral tends to `I V t ω - B (V t ω) (X t ω - l)` along these times. -/
theorem ae_forall_tendsto_of_forall_lt (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, ∀ (t : ι) (l : F) (k : Filter ι), (∀ᶠ s in k, s < t) → (∀ u < t, ∀ᶠ s in k, u ≤ s) →
      Tendsto (X · ω) k (𝓝 l) →
      Tendsto (I V · ω) k (𝓝 (I V t ω - B (V t ω) (X t ω - l))) := by
  refine hI.ae_induction (p := fun ω v y ↦ ∀ (t : ι) (l : F) (k : Filter ι), (∀ᶠ s in k, s < t) →
    (∀ u < t, ∀ᶠ s in k, u ≤ s) → Tendsto (X · ω) k (𝓝 l) →
      Tendsto y k (𝓝 (y t - B (v t) (X t ω - l))))
    (fun W ↦ ae_of_all _ fun ω t l k hkt hk hX ↦ W.tendsto_integral_of_forall_lt hX hkt hk)
    (fun ω v w y z hy hz t l k hkt hk hX ↦ ?_)
    (fun ω v v' y y' hy h_lim h_unif t l k hkt hk hX ↦ ?_) hV hVS
  · have h : (y + z) t - B ((v + w) t) (X t ω - l) =
        (y t - B (v t) (X t ω - l)) + (z t - B (w t) (X t ω - l)) := by
      simp only [Pi.add_apply, map_add, add_apply]
      abel
    rw [h]
    exact (hy t l k hkt hk hX).add (hz t l k hkt hk hX)
  · have hk_Iic : k ≤ 𝓟 (Iic t) := le_principal_iff.2 (hkt.mono fun _ ↦ le_of_lt)
    exact ((h_unif t).tendstoUniformlyOnFilter.mono_right hk_Iic).tendsto_of_eventually_tendsto
      (.of_forall fun n ↦ hy n t l k hkt hk hX) (((h_unif t).tendsto_at self_mem_Iic).sub
        (((B.flip (X t ω - l)).continuous.tendsto _).comp (h_lim t)))

/-- **Left values of the integral.** Almost surely, for every time `t`: if the path of the
integrator `X` has the left value `l` at `t`, then the path of the integral has the left value
`I V t ω - B (V t ω) (X t ω - l)` at `t`. The left values are the limits along `atTop` on `Iio t`;
when `t` has a predecessor, they are the values at the predecessor. -/
theorem ae_forall_tendsto_coe_Iio_atTop (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, ∀ (t : ι) (l : F), Tendsto (fun s : Iio t ↦ X s ω) atTop (𝓝 l) →
      Tendsto (fun s : Iio t ↦ I V s ω) atTop (𝓝 (I V t ω - B (V t ω) (X t ω - l))) := by
  filter_upwards [hI.ae_forall_tendsto_of_forall_lt hV hVS] with ω hω t l hX
  exact tendsto_map'_iff.1 (hω t l (map Subtype.val (atTop : Filter (Iio t)))
    (eventually_map.2 (.of_forall Subtype.property))
    (fun u hu ↦ eventually_map.2 (eventually_ge_atTop (⟨u, hu⟩ : Iio t))) (tendsto_map'_iff.2 hX))

/-- **Left limits of the integral.** Almost surely, for every time `t`: if the path of the
integrator `X` has the left limit `l` at `t`, then the path of the integral has the left limit
`I V t ω - B (V t ω) (X t ω - l)` at `t`. -/
theorem ae_forall_tendsto_nhdsLT [TopologicalSpace ι] [ClosedIicTopology ι]
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, ∀ (t : ι) (l : F), Tendsto (X · ω) (𝓝[<] t) (𝓝 l) →
      Tendsto (I V · ω) (𝓝[<] t) (𝓝 (I V t ω - B (V t ω) (X t ω - l))) := by
  filter_upwards [hI.ae_forall_tendsto_of_forall_lt hV hVS] with ω hω t l hX
  exact hω t l _ self_mem_nhdsWithin
    (fun _ hu ↦ mem_of_superset (Ioo_mem_nhdsLT hu) fun _ hs ↦ hs.1.le) hX

/-- If the paths of the integrator are almost surely càdlàg, so are the paths of the integral of a
predictable process. The space in which the integral takes values need not be complete, because the
left limits of the integral are explicit. -/
theorem ae_isCadlag [TopologicalSpace ι] [OrderClosedTopology ι]
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, IsCadlag (X · ω)) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, IsCadlag (I V · ω) := by
  filter_upwards [hX, hI.ae_isRightContinuous (hX.mono fun _ h ↦ h.isRightContinuous) hV hVS,
    hI.ae_forall_tendsto_nhdsLT hV hVS] with ω hω h_right h_left
  exact ⟨h_right, fun t ↦ (hω.tendsto_nhdsLT t).elim fun l hl ↦ ⟨_, h_left t l hl⟩⟩

/-- **Jumps of the integral.** If the paths of the integrator almost surely have left limits, in
particular if they are almost surely càdlàg, then almost surely the jump of the integral at every
time `t` is the value of the integrand at `t` paired with the jump of the integrator. -/
theorem ae_forall_sub_leftLim_eq [TopologicalSpace ι] [OrderTopology ι]
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, ∀ t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l))
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, I V t ω - leftLim (I V · ω) t = B (V t ω) (X t ω - leftLim (X · ω) t) := by
  filter_upwards [hI.ae_forall_tendsto_nhdsLT hV hVS, hX] with ω hω hXω t
  rcases eq_or_neBot (𝓝[<] t) with ht | ht
  · simp [leftLim_eq_of_eq_bot _ ht]
  · rw [leftLim_eq_of_tendsto (hω t _ (tendsto_leftLim_of_tendsto (hXω t)))]
    abel

/-- **Jumps of the integral, for the left-limit process.** If the paths of the integrator almost
surely have left limits, in particular if they are almost surely càdlàg, then almost surely
`I V t - I V t- = B (V t, X t - X t-)` at every time `t`, where the left value `X t-` is that of the
left-limit process `MeasureTheory.leftLimProcess`. This is the value at the predecessor of `t` if
there is one, so that the formula gives the increments of the integral in discrete time. -/
theorem ae_forall_sub_leftLimProcess_eq [TopologicalSpace ι] [OrderTopology ι]
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hX : ∀ᵐ ω ∂P, ∀ t, ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l))
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, I V t ω - leftLimProcess (I V) t ω =
      B (V t ω) (X t ω - leftLimProcess X t ω) := by
  filter_upwards [hI.ae_forall_tendsto_coe_Iio_atTop hV hVS, hX] with ω hω hXω t
  by_cases ht : IsMin t
  · simp [leftLimProcess_of_isMin ht]
  · rw [leftLimProcess_eq_of_tendsto ht (hω t _ (tendsto_coe_Iio_leftLimProcess (hXω t)))]
    abel

/-- The paths of the integral of a predictable process are almost surely left-continuous at every
time at which the path of the integrator is left-continuous. -/
theorem ae_forall_continuousWithinAt_Iio [TopologicalSpace ι] [ClosedIicTopology ι]
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (X · ω) (Iio t) t →
      ContinuousWithinAt (I V · ω) (Iio t) t := by
  filter_upwards [hI.ae_forall_tendsto_nhdsLT hV hVS] with ω hω t hX
  simpa [ContinuousWithinAt] using hω t _ hX

end TauCeti.IsElementaryIntegralExtension
