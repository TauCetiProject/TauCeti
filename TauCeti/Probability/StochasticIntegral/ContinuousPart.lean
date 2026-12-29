/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Continuous.Part
public import TauCeti.Probability.StochasticIntegral.Isometric
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Stochastic integrals and the continuous part of a martingale

Let `X` be a square-integrable martingale with values in a Hilbert space, with continuous part `Xᶜ`
and purely discontinuous part `Xᵈ`. This file proves that the stochastic integral respects this
decomposition:

`(∫ B(V, dX))ᶜ = ∫ B(V, dXᶜ)` and `(∫ B(V, dX))ᵈ = ∫ B(V, dXᵈ)`,

for the elementary integral of a simple process `V` and for the isometric stochastic integral of a
square-integrable predictable process `V`.

The integral against a martingale without jumps has no jumps. The main point is that the integral
against a purely discontinuous martingale is purely discontinuous. By definition, such a martingale
`X` is orthogonal in the Hilbert space `ℳ²` to the martingales `Y` without jumps. The adjoint of
the elementary integral for this inner product is an elementary integral,

`⟪∫ B(V, dX), Y⟫ = ⟪X, ∫ B'(V, dY)⟫`, where `B' e` is the adjoint of `B e`
(`TauCeti.SimpleProcess.inner_integralL2ₗ_left_eq_right`),

and `∫ B'(V, dY)` has no jumps, so both sides vanish. The case of a general integrand follows by
density, as both subspaces of `ℳ²` are closed.

## Main statements

* `TauCeti.SimpleProcess.isPurelyDiscontinuous_integral`,
  `TauCeti.isPurelyDiscontinuous_stochasticIntegralL2`: the elementary integral and the isometric
  stochastic integral against a purely discontinuous martingale are purely discontinuous.
* `TauCeti.IsAESquareIntegrable.continuousPart_integral`,
  `TauCeti.IsAESquareIntegrable.discontinuousPart_integral`: the two parts of an elementary
  integral.
* `TauCeti.IsPurelyDiscontinuous.setLIntegral_eNorm_add_sub_add_sq`: the second moments of the
  increments of a martingale without jumps and of a purely discontinuous one add up to those of
  their sum, on every event known at the start of the interval.
* `TauCeti.IsAESquareIntegrable.setLIntegral_eNorm_continuousPart_sub_sq_add_discontinuousPart`: in
  particular, those of `Xᶜ` and `Xᵈ` add up to those of `X`.
* `TauCeti.IsAESquareIntegrable.setLIntegral_eNorm_continuousPart_sub_sq_le`,
  `TauCeti.IsAESquareIntegrable.setLIntegral_eNorm_discontinuousPart_sub_sq_le`: so each of them is
  at most that of `X`, and a measure which dominates `X` for the construction of the isometric
  integral also dominates `Xᶜ` and `Xᵈ`.
* `TauCeti.IsSquareIntegrable.continuousPart_stochasticIntegralL2`,
  `TauCeti.IsSquareIntegrable.discontinuousPart_stochasticIntegralL2`: the two parts of an isometric
  stochastic integral.

## References

* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §4.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17 and §20.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace TauCeti.SimpleProcess

namespace TauCeti

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The elementary integral -/

namespace SimpleProcess

/-- The elementary integral against a square-integrable martingale without jumps is in the space
`ℳ²_c(G)` of the square-integrable martingales without jumps. -/
theorem integralL2ₗ_mem_continuousSquareIntegrable [OrderClosedTopology ι]
    [SigmaFiniteFiltration P 𝓕] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} (V : SimpleProcess E 𝓕)
    (hX : IsSquareIntegrable X 𝓕 P) (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) :
    integralL2ₗ B hX V ∈ continuousSquareIntegrable G P 𝓕 := by
  rw [integralL2ₗ_apply, mk_mem_continuousSquareIntegrable]
  filter_upwards [hXj] with ω hω using V.hasNoJumps_integral hω

end SimpleProcess

variable [OrderTopology ι] [SecondCountableTopology ι]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}

/-- **The elementary integral against a purely discontinuous martingale is purely
discontinuous.** -/
theorem SimpleProcess.isPurelyDiscontinuous_integral [SigmaFiniteFiltration P 𝓕]
    (V : SimpleProcess E 𝓕) (hXd : IsPurelyDiscontinuous X 𝓕 P) :
    IsPurelyDiscontinuous (V ●[B] X) 𝓕 P := by
  -- Replace `X` by a square-integrable martingale.
  obtain ⟨X', hX, h⟩ := isAESquareIntegrable_def.1 hXd.isAESquareIntegrable
  replace hXd := hXd.congr h
  refine IsPurelyDiscontinuous.congr (X := V ●[B] X') ?_
    (h.symm.mono fun ω hω t ↦ V.integral_apply_congr fun s _ ↦ hω s)
  rw [← (V.isSquareIntegrable_integral hX).isAESquareIntegrable
    |>.mk_mem_orthogonal_continuousSquareIntegrable, ← SimpleProcess.integralL2ₗ_apply hX V,
    Submodule.mem_orthogonal']
  intro Y hY
  rw [← Y.mk_coeFn Y.isSquareIntegrable.isAESquareIntegrable,
    V.inner_integralL2ₗ_left_eq_right (B' := .adjointRealCLM ∘L B) (fun e x y ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjointRealCLM_apply,
        ContinuousLinearMap.adjoint_inner_right]) hX Y.isSquareIntegrable]
  exact Submodule.inner_left_of_mem_orthogonal
    (V.integralL2ₗ_mem_continuousSquareIntegrable Y.isSquareIntegrable
      (mem_continuousSquareIntegrable.1 hY))
    (hX.isAESquareIntegrable.mk_mem_orthogonal_continuousSquareIntegrable.2 hXd)

namespace IsAESquareIntegrable

variable [IsFiniteMeasure P] [𝓕.IsComplete P] (hX : IsAESquareIntegrable X 𝓕 P)

include hX

/-- **The continuous part of an elementary integral** is the integral against the continuous part:
`(V ●[B] X)ᶜ = V ●[B] Xᶜ`, up to indistinguishability. -/
theorem continuousPart_integral (V : SimpleProcess E 𝓕) :
    continuousPart (V ●[B] X) 𝓕 P ≡ᵐ[P] (V ●[B] continuousPart X 𝓕 P) := by
  have hXc := isSquareIntegrable_continuousPart X 𝓕 P
  refine ((V.isPurelyDiscontinuous_integral (B := B)
    hX.isPurelyDiscontinuous_discontinuousPart).indist_continuousPart
    (V.isSquareIntegrable_integral hXc).isAESquareIntegrable ?_ ?_).symm
  · filter_upwards [ae_hasNoJumps_continuousPart X 𝓕 P] with ω hω using V.hasNoJumps_integral hω
  · rw [← SimpleProcess.integral_add_right, continuousPart_add_discontinuousPart]

/-- **The purely discontinuous part of an elementary integral** is the integral against the purely
discontinuous part: `(V ●[B] X)ᵈ = V ●[B] Xᵈ`, up to indistinguishability. -/
theorem discontinuousPart_integral (V : SimpleProcess E 𝓕) :
    TauCeti.discontinuousPart (V ●[B] X) 𝓕 P ≡ᵐ[P]
      (V ●[B] TauCeti.discontinuousPart X 𝓕 P) := by
  simpa only [discontinuousPart_def, SimpleProcess.integral_sub_right] using
    (Indistinguishable.refl P (V ●[B] X)).sub (hX.continuousPart_integral V)

end IsAESquareIntegrable

/-! ### The second moments of the increments -/

/-- **The second moments of the increments add up.** If `X` is a square-integrable martingale
without jumps and `Y` is purely discontinuous, then for `s ≤ t` and `A` known at time `s`,
`E[1_A ‖(X + Y) t - (X + Y) s‖²] = E[1_A ‖X t - X s‖²] + E[1_A ‖Y t - Y s‖²]`. -/
theorem IsPurelyDiscontinuous.setLIntegral_eNorm_add_sub_add_sq [SigmaFiniteFiltration P 𝓕]
    {Y : ι → Ω → F} (hY : IsPurelyDiscontinuous Y 𝓕 P) (hX : IsAESquareIntegrable X 𝓕 P)
    (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖(X + Y) t ω - (X + Y) s ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P + ∫⁻ ω in A, ‖Y t ω - Y s ω‖ₑ ^ 2 ∂P := by
  -- Replace `X` and `Y` by square-integrable martingales `X'` and `Y'`.
  obtain ⟨X', hX', h⟩ := isAESquareIntegrable_def.1 hX
  obtain ⟨Y', hY', h'⟩ := isAESquareIntegrable_def.1 hY.isAESquareIntegrable
  have hcongr {Z Z' : ι → Ω → F} (hZ : Z ≡ᵐ[P] Z') :
      ∫⁻ ω in A, ‖Z t ω - Z s ω‖ₑ ^ 2 ∂P = ∫⁻ ω in A, ‖Z' t ω - Z' s ω‖ₑ ^ 2 ∂P :=
    lintegral_congr_ae (ae_restrict_of_ae (hZ.mono fun ω hω ↦ by simp only [hω]))
  rw [hcongr (h.add h'), hcongr h, hcongr h']
  -- The second moments are the squared norms in `ℳ²(F)` of the integrals of `1_{(s, t] × A}`, and
  -- the integrals against `X'` and `Y'` are orthogonal.
  have hnorm {Z : ι → Ω → F} (hZ : IsSquareIntegrable Z 𝓕 P) :
      ∫⁻ ω in A, ‖Z t ω - Z s ω‖ₑ ^ 2 ∂P =
        ‖SimpleProcess.integralL2ₗ (.lsmul ℝ ℝ) hZ
          ((ElementaryPredictableSet.IocProd s t hA).indicator (1 : ℝ))‖ₑ ^ 2 := by
    simp [SimpleProcess.eNorm_integralL2ₗ_indicator_IocProd_sq hZ (1 : ℝ) hst hA]
  rw [hnorm (hX'.add hY'), hnorm hX', hnorm hY']
  set V : SimpleProcess ℝ 𝓕 := (ElementaryPredictableSet.IocProd s t hA).indicator 1
  have hadd : SimpleProcess.integralL2ₗ (.lsmul ℝ ℝ) (hX'.add hY') V =
      SimpleProcess.integralL2ₗ (.lsmul ℝ ℝ) hX' V +
        SimpleProcess.integralL2ₗ (.lsmul ℝ ℝ) hY' V := by
    simp only [SimpleProcess.integralL2ₗ_apply, SquareIntegrable.mk_add_mk,
      SimpleProcess.integral_add_right]
  have hd : SimpleProcess.integralL2ₗ (.lsmul ℝ ℝ) hY' V ∈ (continuousSquareIntegrable F P 𝓕)ᗮ := by
    rw [SimpleProcess.integralL2ₗ_apply,
      IsAESquareIntegrable.mk_mem_orthogonal_continuousSquareIntegrable]
    exact V.isPurelyDiscontinuous_integral (hY.congr h')
  have hinner := Submodule.inner_right_of_mem_orthogonal
    (V.integralL2ₗ_mem_continuousSquareIntegrable (B := .lsmul ℝ ℝ) hX'
      (by filter_upwards [hXj, h] with ω hω hω' using by simpa only [hω'] using hω)) hd
  simp only [hadd, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), norm_add_sq_real, hinner, mul_zero,
    add_zero]

namespace IsAESquareIntegrable

variable [IsFiniteMeasure P] [𝓕.IsComplete P] (hX : IsAESquareIntegrable X 𝓕 P)

include hX

/-- **The second moments of the increments of the two parts add up**: for `s ≤ t` and `A` known at
time `s`, `E[1_A ‖Xᶜ t - Xᶜ s‖²] + E[1_A ‖Xᵈ t - Xᵈ s‖²] = E[1_A ‖X t - X s‖²]`. -/
theorem setLIntegral_eNorm_continuousPart_sub_sq_add_discontinuousPart {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖continuousPart X 𝓕 P t ω - continuousPart X 𝓕 P s ω‖ₑ ^ 2 ∂P +
        ∫⁻ ω in A, ‖TauCeti.discontinuousPart X 𝓕 P t ω -
          TauCeti.discontinuousPart X 𝓕 P s ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P := by
  rw [← hX.isPurelyDiscontinuous_discontinuousPart.setLIntegral_eNorm_add_sub_add_sq
    (isSquareIntegrable_continuousPart X 𝓕 P).isAESquareIntegrable
    (ae_hasNoJumps_continuousPart X 𝓕 P) hst hA, continuousPart_add_discontinuousPart]

/-- **The increments of the continuous part have smaller second moments**: for `s ≤ t` and `A` known
at time `s`, `E[1_A ‖Xᶜ t - Xᶜ s‖²] ≤ E[1_A ‖X t - X s‖²]`. -/
theorem setLIntegral_eNorm_continuousPart_sub_sq_le {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖continuousPart X 𝓕 P t ω - continuousPart X 𝓕 P s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P :=
  le_self_add.trans_eq (hX.setLIntegral_eNorm_continuousPart_sub_sq_add_discontinuousPart hst hA)

/-- **The increments of the purely discontinuous part have smaller second moments**: for `s ≤ t` and
`A` known at time `s`, `E[1_A ‖Xᵈ t - Xᵈ s‖²] ≤ E[1_A ‖X t - X s‖²]`. -/
theorem setLIntegral_eNorm_discontinuousPart_sub_sq_le {s t : ι} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω in A, ‖TauCeti.discontinuousPart X 𝓕 P t ω -
        TauCeti.discontinuousPart X 𝓕 P s ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω in A, ‖X t ω - X s ω‖ₑ ^ 2 ∂P :=
  le_add_self.trans_eq (hX.setLIntegral_eNorm_continuousPart_sub_sq_add_discontinuousPart hst hA)

end IsAESquareIntegrable

/-! ### The isometric stochastic integral -/

section Isometric

variable [MeasurableSpace ι] [OpensMeasurableSpace ι] [IsFiniteMeasure P] [𝓕.IsComplete P]
  {ν : Measure (ι × Ω)} [IsFiniteMeasure ν]

/-- **The isometric stochastic integral against a martingale without jumps has no jumps**: it is in
the space `ℳ²_c(G)`. The martingale may have values in a Banach space. -/
theorem stochasticIntegralL2_mem_continuousSquareIntegrable {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F}
    (hX : IsSquareIntegrable X 𝓕 P) (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω))
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖X v ω - X u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (V : L2Predictable E 𝓕 ν) :
    stochasticIntegralL2 B hX ν V ∈ continuousSquareIntegrable G P 𝓕 := by
  refine SimpleProcess.denseRange_toL2Predictable.induction_on
    (p := fun V ↦ stochasticIntegralL2 B hX ν V ∈ continuousSquareIntegrable G P 𝓕) V
    (isClosed_continuousSquareIntegrable.preimage (stochasticIntegralL2 B hX ν).continuous)
    fun W ↦ ?_
  rw [stochasticIntegralL2_toL2Predictable hX hν]
  exact W.integralL2ₗ_mem_continuousSquareIntegrable hX hXj

/-- **The isometric stochastic integral against a purely discontinuous martingale is purely
discontinuous.** -/
theorem isPurelyDiscontinuous_stochasticIntegralL2 (hX : IsSquareIntegrable X 𝓕 P)
    (hXd : IsPurelyDiscontinuous X 𝓕 P)
    (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
      ∫⁻ ω in A, ‖X v ω - X u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A)) (V : L2Predictable E 𝓕 ν) :
    IsPurelyDiscontinuous (stochasticIntegralL2 B hX ν V) 𝓕 P := by
  rw [← SquareIntegrable.mem_orthogonal_continuousSquareIntegrable]
  refine SimpleProcess.denseRange_toL2Predictable.induction_on
    (p := fun V ↦ stochasticIntegralL2 B hX ν V ∈ (continuousSquareIntegrable G P 𝓕)ᗮ) V
    ((Submodule.isClosed_orthogonal _).preimage (stochasticIntegralL2 B hX ν).continuous)
    fun W ↦ ?_
  rw [stochasticIntegralL2_toL2Predictable hX hν, SimpleProcess.integralL2ₗ_apply,
    IsAESquareIntegrable.mk_mem_orthogonal_continuousSquareIntegrable]
  exact W.isPurelyDiscontinuous_integral hXd

namespace IsSquareIntegrable

variable (hX : IsSquareIntegrable X 𝓕 P)
  (hν : ∀ u v, u ≤ v → ∀ A, MeasurableSet[𝓕 u] A →
    ∫⁻ ω in A, ‖X v ω - X u ω‖ₑ ^ 2 ∂P ≤ ν (Ioc u v ×ˢ A))

include hν

/-- The isometric stochastic integral against `X` is the sum of the integrals against `Xᶜ` and
`Xᵈ`. -/
theorem stochasticIntegralL2_eq_continuousPart_add_discontinuousPart :
    stochasticIntegralL2 B hX ν =
      stochasticIntegralL2 B (isSquareIntegrable_continuousPart X 𝓕 P) ν +
        stochasticIntegralL2 B hX.discontinuousPart ν := by
  have hX' := hX.isAESquareIntegrable
  refine stochasticIntegralL2_unique hX _ fun V ↦ ?_
  rw [FunLike.coe_add, Pi.add_apply, stochasticIntegralL2_toL2Predictable _
      fun u v huv A hA ↦ (hX'.setLIntegral_eNorm_continuousPart_sub_sq_le huv hA).trans
        (hν u v huv A hA),
    stochasticIntegralL2_toL2Predictable _
      fun u v huv A hA ↦ (hX'.setLIntegral_eNorm_discontinuousPart_sub_sq_le huv hA).trans
        (hν u v huv A hA)]
  simp only [SimpleProcess.integralL2ₗ_apply, SquareIntegrable.mk_add_mk,
    ← SimpleProcess.integral_add_right, continuousPart_add_discontinuousPart]

/-- **The continuous part of a stochastic integral** is the integral against the continuous part:
`(∫ B(V, dX))ᶜ = ∫ B(V, dXᶜ)`, up to indistinguishability. -/
theorem continuousPart_stochasticIntegralL2 (V : L2Predictable E 𝓕 ν) :
    continuousPart (stochasticIntegralL2 B hX ν V) 𝓕 P ≡ᵐ[P]
      stochasticIntegralL2 B (isSquareIntegrable_continuousPart X 𝓕 P) ν V := by
  have hX' := hX.isAESquareIntegrable
  refine ((isPurelyDiscontinuous_stochasticIntegralL2 (B := B) hX.discontinuousPart
    hX'.isPurelyDiscontinuous_discontinuousPart (fun u v huv A hA ↦
      (hX'.setLIntegral_eNorm_discontinuousPart_sub_sq_le huv hA).trans (hν u v huv A hA))
    V).indist_continuousPart (SquareIntegrable.isSquareIntegrable _).isAESquareIntegrable
    (mem_continuousSquareIntegrable.1 (stochasticIntegralL2_mem_continuousSquareIntegrable _
      (ae_hasNoJumps_continuousPart X 𝓕 P) (fun u v huv A hA ↦
        (hX'.setLIntegral_eNorm_continuousPart_sub_sq_le huv hA).trans (hν u v huv A hA)) V))
    ?_).symm
  rw [hX.stochasticIntegralL2_eq_continuousPart_add_discontinuousPart hν,
    FunLike.coe_add, Pi.add_apply]
  exact SquareIntegrable.coeFn_add _ _

/-- **The purely discontinuous part of a stochastic integral** is the integral against the purely
discontinuous part: `(∫ B(V, dX))ᵈ = ∫ B(V, dXᵈ)`, up to indistinguishability. -/
theorem discontinuousPart_stochasticIntegralL2 (V : L2Predictable E 𝓕 ν) :
    TauCeti.discontinuousPart (stochasticIntegralL2 B hX ν V) 𝓕 P ≡ᵐ[P]
      stochasticIntegralL2 B hX.discontinuousPart ν V := by
  have h : stochasticIntegralL2 B hX ν V ≡ᵐ[P]
      stochasticIntegralL2 B (isSquareIntegrable_continuousPart X 𝓕 P) ν V +
        stochasticIntegralL2 B hX.discontinuousPart ν V := by
    rw [hX.stochasticIntegralL2_eq_continuousPart_add_discontinuousPart hν,
      FunLike.coe_add, Pi.add_apply]
    exact SquareIntegrable.coeFn_add _ _
  simpa only [discontinuousPart_def, add_sub_cancel_left] using
    h.sub (hX.continuousPart_stochasticIntegralL2 (B := B) hν V)

end IsSquareIntegrable

end Isometric

end TauCeti
