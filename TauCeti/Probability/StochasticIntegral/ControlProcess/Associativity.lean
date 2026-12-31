/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Map
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integrable
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
public import TauCeti.Probability.StochasticIntegral.SqNormIntegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.UniformConvergence
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.IntegralLimit
import TauCeti.Probability.StochasticIntegral.ControlProcess.Seminorm
import TauCeti.Topology.Instances.ENNReal

/-!
# Control processes of stochastic integrals and associativity

Let `A` be a control process of a process `X`, let `V` be integrable with respect to `A`
(`TauCeti.IsControlIntegrable`), and let `S = ∫ V dX` be the limit of the elementary integrals
`Vₙ ●[B₂] X` of simple processes `Vₙ` which tend to `V` in the control seminorms of `A`. Integrating
a second time, against `S`, needs a control process of `S`. This file shows that `A' = c (A + λ)` is
one, where `λ_t = ∫_{(⊥, t]} ‖V‖² dA` is `TauCeti.sqNormIntegral A V` and `c` is a bound for the
norm of the bilinear map which multiplies the two integrands. When `V` is not simple, `X` is assumed
to have almost surely right-continuous paths and almost everywhere strongly measurable values.

The reason is a change of variables. The Stieltjes measure of `A'` has the density `c (1 + ‖V‖²)`
with respect to `dA`, so that along each path the integral of `‖W V‖²` against `dA` is at most `c`
times the integral of `‖W‖²` against `dA'`. The summand `A` in `A'` is there for the other
factor of the control inequality: the left value of `A'` has to dominate `c` times that of `A`. If
the integral of a simple process `W` against `S` is the integral of the product `W V` against `X`,
the control inequality of `X` for `W V` gives that of `S` for `W`.

That identity is associativity. It is elementary when `V` is simple
(`TauCeti.SimpleProcess.integral_assoc`), and the general case follows by approximation. The
bilinear maps satisfy `B₁ (x, B₂ (y, z)) = B₄ (B₃ (x, y), z)`: the integrals against `X` are taken
for `B₂` and `B₄`, those against `S` for `B₁`, and `B₃` multiplies the integrands. For real
integrands all four maps are scalar multiplications, and `c = 1`.

The integral `S` enters the statements only through the convergence of `Vₙ ●[B₂] X`. Under the
assumptions above on `V` and `X`, they therefore apply to every process `S` which is the almost sure
pointwise limit of the integrals of such an approximating sequence. Nothing else has to be known
about the paths or the measurability of `S`.

## Main statements

* `TauCeti.IsControlIntegrable.setLIntegral_enorm_bilin_sq_le`: the pathwise inequality between the
  integral of `‖B₃ (W, V)‖²` against `dA` and that of `‖W‖²` against `dA'`.
* `TauCeti.IsControlIntegrable.bilin`: if `V` is integrable for `A` and `W` for `A'`, then
  `B₃ (W, V)` is integrable for `A`.
* `TauCeti.IsControlIntegrable.controlNormSq_bilin_le`: the squared control seminorm of `B₃ (W, V)`
  for `A` is at most that of `W` for `A'`.
* `TauCeti.IsControlIntegrable.isControlProcess_of_lintegral_iSup_le`: `A'` is a control process of
  `S` as soon as the maximal functions of the integrals of simple `W` against `S` are bounded by the
  control seminorms of `B₃ (W, V)` for `A`.
* `ContinuousLinearMap.IsControlProcess.integral`: `A'` is a control process of `V ●[B₂] X` for
  a simple process `V`.
* `ContinuousLinearMap.IsControlProcess.of_tendsto_integral`: `A'` is a control process of the limit
  `S` of the integrals `Vₙ ●[B₂] X`, if `V` is integrable for `A`, if `Vₙ` tends to `V` in the
  control seminorms at stopping times which exhaust the time set, and if `X` has almost surely
  right-continuous paths and almost everywhere strongly measurable values.
* `ContinuousLinearMap.IsControlProcess.eLpNorm_iSup_integral_sub_integral_sq_le`: the distance
  between the integral of a simple `W` against `S` and that of a simple `Z` against `X` is at most
  the control seminorm of `Z - B₃ (W, V)`.
* `ContinuousLinearMap.IsControlProcess.ae_eq_of_tendsto_integral`: **associativity**. A limit of
  integrals against `S` with integrands tending to `W` and a limit of integrals against `X` with
  integrands tending to `B₃ (W, V)`, in the control seminorms at a stopping time `τ`, are almost
  surely equal at all times strictly before `τ`.
* `ContinuousLinearMap.IsControlProcess.stochIntegral`: `A'` is a control process of the stochastic
  integral `ContinuousLinearMap.stochIntegral` of `V` against `X`, for a finite measure.
* `ContinuousLinearMap.IsControlProcess.stochIntegral_stochIntegral`: **associativity** of the
  stochastic integral, `∫ B₁(W, d(∫ B₂(V, dX))) = ∫ B₄(B₃(W, V), dX)`, with the special case
  `ContinuousLinearMap.IsControlProcess.stochIntegral_lsmul_stochIntegral` of a real process `W`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.4.

## Provenance

The control process `A'` and the statements `bilin`, `setLIntegral_enorm_bilin_sq_le`,
`controlNormSq_bilin_le` and `of_tendsto_integral` are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Associativity.lean` by Rémy Degenne, declarations
`IsControlIntegrable.bilin`, `lintegral_bilin_le`, `controlNormSq_bilin_le` and
`isControlProcess_stochIntegral`. There the last one is stated for one fixed construction of the
stochastic integral, with values in Hilbert spaces. Here it is stated for limits of elementary
integrals, with values in normed spaces, and with a bound `c` of `‖B₃‖` in place of the norm. The
statement for the stochastic integral is `ContinuousLinearMap.IsControlProcess.stochIntegral`, and
`ContinuousLinearMap.IsControlProcess.stochIntegral_stochIntegral` is adapted from the declaration
`ae_stochIntegral_stochIntegral` of the same file.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

variable {ι Ω E E' F G H J : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [MeasurableSpace ι] [BorelSpace ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J] [NormedSpace ℝ J]
  {B₁ : E' →L[ℝ] G →L[ℝ] H} {B₂ : E →L[ℝ] F →L[ℝ] G} {B₃ : E' →L[ℝ] E →L[ℝ] J}
  {B₄ : J →L[ℝ] F →L[ℝ] H} {A : ι → Ω → ℝ} {V : ι → Ω → E} {X : ι → Ω → F} {S : ι → Ω → G}
  {τ : Ω → WithTop ι} {c : ℝ}

/-! ### Products of integrands -/

namespace TauCeti.IsControlIntegrable

/-- Along each path, the integral of `‖B₃ (W, V)‖²` against `dA` is at most `c` times the integral
of `‖W‖²` against the Stieltjes measure of `c (A + ∫ ‖V‖² dA)`, for every bound `c` of `‖B₃‖`. No
measurability of `W` is needed. -/
theorem setLIntegral_enorm_bilin_sq_le (hV : IsControlIntegrable 𝓕 A V) (hc : ‖B₃‖ ≤ c)
    (W : ι → Ω → E') (ω : Ω) (s : Set ι) :
    ∫⁻ t in s, ‖B₃ (W t ω) (V t ω)‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≤
      ENNReal.ofReal c * ∫⁻ t in s, ‖W t ω‖ₑ ^ 2
        ∂(stieltjesMeasureOfMono fun t ↦ c * (A t ω + sqNormIntegral A V t ω)) := by
  by_cases hA : Monotone (A · ω) ∧ IsRightContinuous (A · ω)
  swap
  · simp [stieltjesMeasureOfMono_of_not hA]
  have hc0 : 0 ≤ c := (norm_nonneg B₃).trans hc
  have hfin := hV.lintegral_ne_top ω
  let g : ι → ℝ≥0∞ := fun t ↦ ‖V t ω‖ₑ ^ 2
  have hg : Measurable g := hV.isStronglyPredictable.measurable_enorm_sq_path
  -- the control on the right-hand side has the density `c (1 + ‖V‖²)` with respect to `dA`
  have h_meas : stieltjesMeasureOfMono (fun t ↦ c * (A t ω + sqNormIntegral A V t ω)) =
      ENNReal.ofReal c • (stieltjesMeasureOfMono (A · ω)).withDensity (1 + g) := by
    rw [stieltjesMeasureOfMono_const_mul hc0, withDensity_add_left measurable_one, withDensity_one,
      ← stieltjesMeasureOfMono_sqNormIntegral hfin]
    exact congrArg _ (hA.1.stieltjesMeasureOfMono_add hA.2 (monotone_sqNormIntegral hfin)
      (isRightContinuous_sqNormIntegral hfin))
  have h_int : ∫⁻ t in s, ‖W t ω‖ₑ ^ 2
      ∂(stieltjesMeasureOfMono fun t ↦ c * (A t ω + sqNormIntegral A V t ω)) =
      ENNReal.ofReal c * ∫⁻ t in s, (1 + g t) * ‖W t ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) := by
    rw [h_meas, setLIntegral_smul_measure, smul_eq_mul]
    exact congrArg _ <| setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀' _ s
      (measurable_one.add hg).aemeasurable _ (ae_of_all _ fun t ↦ by simp [g])
  rw [h_int, ← mul_assoc, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun t ↦ ?_
  have hc' : ‖B₃‖ₑ ≤ ENNReal.ofReal c := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hc
  calc ‖B₃ (W t ω) (V t ω)‖ₑ ^ 2
      ≤ (ENNReal.ofReal c * ‖W t ω‖ₑ * ‖V t ω‖ₑ) ^ 2 := by
        gcongr
        exact (B₃.le_opENorm₂ _ _).trans (by gcongr)
    _ = ENNReal.ofReal c * ENNReal.ofReal c * (g t * ‖W t ω‖ₑ ^ 2) := by ring
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal c * ((1 + g t) * ‖W t ω‖ₑ ^ 2) := by
        gcongr
        exact le_add_self

/-- If `V` is integrable for the control `A`, and `W` for the control `c (A + ∫ ‖V‖² dA)` with
`‖B₃‖ ≤ c`, then the product `B₃ (W, V)` is integrable for `A`. -/
theorem bilin (hV : IsControlIntegrable 𝓕 A V) (hc : ‖B₃‖ ≤ c) {W : ι → Ω → E'}
    (hW : IsControlIntegrable 𝓕 (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) W) :
    IsControlIntegrable 𝓕 A fun t ω ↦ B₃ (W t ω) (V t ω) where
  isStronglyPredictable := .of_stronglyMeasurable_uncurry <|
    B₃.continuous₂.comp_stronglyMeasurable <|
      hW.isStronglyPredictable.stronglyMeasurable_uncurry.prodMk
        hV.isStronglyPredictable.stronglyMeasurable_uncurry
  lintegral_ne_top ω t := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hW.lintegral_ne_top ω t))
    (hV.setLIntegral_enorm_bilin_sq_le hc W ω _)

/-- The squared control seminorm of the product `B₃ (W, V)` for `A` is at most that of `W` for the
control `c (A + ∫ ‖V‖² dA)`, if `‖B₃‖ ≤ c`. -/
theorem controlNormSq_bilin_le (hV : IsControlIntegrable 𝓕 A V) (hc : ‖B₃‖ ≤ c) (P : Measure Ω)
    (τ : Ω → WithTop ι) (W : ι → Ω → E') :
    P.controlNormSq A τ (fun t ω ↦ B₃ (W t ω) (V t ω)) ≤
      P.controlNormSq (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) τ W := by
  have hc0 : 0 ≤ c := (norm_nonneg B₃).trans hc
  rw [Measure.controlNormSq_def, Measure.controlNormSq_def]
  refine lintegral_mono fun ω ↦ ?_
  refine (mul_le_mul_right (hV.setLIntegral_enorm_bilin_sq_le hc W ω _) _).trans ?_
  rw [← mul_assoc, mul_comm (leftValue A τ ω), ← leftValue_const_mul hc0]
  gcongr
  exact leftValue_mono fun t _ ↦ mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sqNormIntegral_nonneg A V t ω)) hc0

/-- **A criterion for `c (A + ∫ ‖V‖² dA)` to be a control process.** Let `V` be integrable for an
adapted process `A` with nonnegative, nondecreasing and right-continuous paths, and let `‖B₃‖ ≤ c`.
If, strictly before every stopping time, the elementary integrals of the simple processes `W`
against `S` are bounded in `L²` by the control seminorms of `B₃ (W, V)` for `A`, then
`c (A + ∫ ‖V‖² dA)` is a control process of `S`. The hypothesis is the control inequality of an
integrator `X` such that the integral of `W` against `S` is that of `B₃ (W, V)` against `X`. -/
theorem isControlProcess_of_lintegral_iSup_le (hV : IsControlIntegrable 𝓕 A V) (hc : ‖B₃‖ ≤ c)
    (hA : Adapted 𝓕 A) (hA_nonneg : ∀ t ω, 0 ≤ A t ω) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (h : ∀ (W : SimpleProcess E' 𝓕) {τ : Ω → WithTop ι}, IsStoppingTime 𝓕 τ →
      ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(W ●[B₁] S) t ω‖ₑ ^ 2 ∂P ≤
        P.controlNormSq A τ fun t ω ↦ B₃ (W t ω) (V t ω)) :
    B₁.IsControlProcess S (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) 𝓕 P where
  adapted t := ((hA t).add (adapted_sqNormIntegral hA hA_mono hA_rc
    hV.isStronglyPredictable.isStronglyProgressive t)).const_mul c
  nonneg t ω := mul_nonneg ((norm_nonneg B₃).trans hc)
    (add_nonneg (hA_nonneg t ω) (sqNormIntegral_nonneg A V t ω))
  monotone ω := ((hA_mono ω).add (monotone_sqNormIntegral (hV.lintegral_ne_top ω))).const_mul
    ((norm_nonneg B₃).trans hc)
  isRightContinuous ω := ((hA_rc ω).add
    (isRightContinuous_sqNormIntegral (hV.lintegral_ne_top ω))).const_smul c
  lintegral_iSup_le W τ hτ := (h W hτ).trans (hV.controlNormSq_bilin_le hc P τ W)

end TauCeti.IsControlIntegrable

/-! ### Control processes of integrals, and associativity -/

namespace ContinuousLinearMap.IsControlProcess

/-- **The control process of the integral of a simple process.** If `A` is a control process of
`X`, then `c (A + ∫ ‖V‖² dA)` is a control process of the elementary integral `V ●[B₂] X`, for every
bound `c` of `‖B₃‖`. No regularity of `X` is needed. -/
protected theorem integral (hA : B₄.IsControlProcess X A 𝓕 P)
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hc : ‖B₃‖ ≤ c) (V : SimpleProcess E 𝓕) :
    B₁.IsControlProcess (V ●[B₂] X) (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) 𝓕 P :=
  V.isControlIntegrable.isControlProcess_of_lintegral_iSup_le hc hA.adapted hA.nonneg hA.monotone
    hA.isRightContinuous fun W τ hτ ↦ by
      simpa only [SimpleProcess.integral_assoc h_assoc, SimpleProcess.coe_map₂] using
        hA.lintegral_iSup_le (SimpleProcess.map₂ B₃ W V) hτ

variable {Vn : ℕ → SimpleProcess E 𝓕}

/-- **Associativity as an approximation inequality.** Let `A` be a control process of `X`, and let
`S` be the pointwise limit, strictly before the stopping time `τ`, of the integrals `Vₙ ●[B₂] X` of
simple processes which tend to `V` in the control seminorm at `τ`. For simple processes `W` and `Z`,
the maximal function strictly before `τ` of `Z ●[B₄] X - W ●[B₁] S` is bounded in `L²` by the
control seminorm of `Z - B₃ (W, V)`. The statement with `eLpNorm` contains the almost everywhere
measurability of this maximal function when the right-hand side is finite. -/
theorem eLpNorm_iSup_integral_sub_integral_sq_le (hA : B₄.IsControlProcess X A 𝓕 P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hτ : IsStoppingTime 𝓕 τ)
    (hV : StronglyMeasurable (uncurry V))
    (hVn : Tendsto (fun n ↦ P.controlNormSq A τ (⇑(Vn n) - V)) atTop (𝓝 0))
    (hS : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (Vn n ●[B₂] X) t ω) atTop (𝓝 (S t ω)))
    (W : SimpleProcess E' 𝓕) (Z : SimpleProcess J 𝓕) :
    eLpNorm (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
        ‖(Z ●[B₄] X) t ω - (W ●[B₁] S) t ω‖ₑ) 2 P ^ 2 ≤
      P.controlNormSq A τ (⇑Z - fun t ω ↦ B₃ (W t ω) (V t ω)) := by
  obtain ⟨ν, hν⟩ := Measure.exists_lintegral_eq_lintegral_leftValue_mul (P := P)
    (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl) hA.monotone hA.isRightContinuous hτ.measurable'
  -- the control inequality is the maximal inequality in `L²` for the measure `ν`
  have h_max (U : SimpleProcess J 𝓕) :
      eLpNorm (fun ω ↦ ⨆ t ∈ {t : ι | (t : WithTop ι) < τ ω}, ‖(U ●[B₄] X) t ω‖ₑ) 2 P ≤
        eLpNorm (uncurry ⇑U) 2 ν := by
    have h_meas : AEMeasurable
        (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖(U ●[B₄] X) t ω‖ₑ) P := by
      have h := U.aemeasurable_iSup_lt_eNorm_integral_sq (B := B₄) hX hX_rc hτ
      simp only [← ENNReal.iSup_pow_of_ne_zero two_ne_zero] at h
      exact (ENNReal.powOrderIso 2
        two_ne_zero).toHomeomorph.measurableEmbedding.aemeasurable_comp_iff.1 h
    simp only [mem_ofPred_eq]
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
      Measure.eLpNorm_two_sq_eq_controlNormSq hν U.stronglyMeasurable_uncurry,
      eLpNorm_two_sq_eq_lintegral_sq h_meas]
    simpa only [ENNReal.iSup_pow_of_ne_zero two_ne_zero] using hA.lintegral_iSup_le U hτ
  have h_lim : Tendsto (fun n ↦ eLpNorm (uncurry ⇑(Vn n) - uncurry V) 2 ν) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_nhds_zero_iff two_ne_zero).1 <| hVn.congr fun n ↦
      (Measure.eLpNorm_two_sq_eq_controlNormSq hν (V := ⇑(Vn n) - V)
        ((Vn n).stronglyMeasurable_uncurry.sub hV)).symm
  have h := SimpleProcess.eLpNorm_iSup_integral_sub_integral_le_of_assoc h_assoc one_le_two h_max
    (ae_of_all _ fun ω s t hts hs ↦ (WithTop.coe_le_coe.2 hts).trans_lt hs) h_lim
    (hS.mono fun ω hω t ht ↦ hω t ht) W Z
  simp only [mem_ofPred_eq] at h
  refine (pow_le_pow_left h 2).trans_eq ?_
  exact Measure.eLpNorm_two_sq_eq_controlNormSq hν (V := ⇑Z - fun t ω ↦ B₃ (W t ω) (V t ω))
    (Z.stronglyMeasurable_uncurry.sub <|
      B₃.continuous₂.comp_stronglyMeasurable (W.stronglyMeasurable_uncurry.prodMk hV))

/-- **The control process of a stochastic integral.** Let `A` be a control process of `X`, let `V`
be integrable for `A`, and let `Vₙ` be simple processes which tend to `V` in the control seminorms
at stopping times `ρ k` exhausting the time set. If `Vₙ ●[B₂] X` tends to `S` pointwise, almost
surely, then `c (A + ∫ ‖V‖² dA)` is a control process of `S`, for every bound `c` of `‖B₃‖`. -/
theorem of_tendsto_integral (hA : B₄.IsControlProcess X A 𝓕 P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hc : ‖B₃‖ ≤ c)
    (hV : IsControlIntegrable 𝓕 A V) {ρ : ℕ → Ω → WithTop ι} (hρ : ∀ k, IsStoppingTime 𝓕 (ρ k))
    (hρ_lim : ∀ᵐ ω ∂P, ∀ t : ι, ∀ᶠ k in atTop, (t : WithTop ι) < ρ k ω)
    (hVn : ∀ k, Tendsto (fun n ↦ P.controlNormSq A (ρ k) (⇑(Vn n) - V)) atTop (𝓝 0))
    (hS : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ (Vn n ●[B₂] X) t ω) atTop (𝓝 (S t ω))) :
    B₁.IsControlProcess S (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) 𝓕 P := by
  refine hV.isControlProcess_of_lintegral_iSup_le hc hA.adapted hA.nonneg hA.monotone
    hA.isRightContinuous fun W τ hτ ↦ ?_
  refine lintegral_iSup_lt_sq_le_of_forall_eLpNorm_min_le hρ_lim fun k ↦ ?_
  have h := hA.eLpNorm_iSup_integral_sub_integral_sq_le hX_rc hX h_assoc (hτ.min (hρ k))
    (hV.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hVn k) (fun _ ↦ zero_le)
      fun n ↦ Measure.controlNormSq_mono_right (ae_of_all _ fun ω ↦ min_le_right _ _) _)
    (hS.mono fun ω hω t _ ↦ hω t) W 0
  simp only [SimpleProcess.integral_zero_left, Pi.zero_apply, zero_sub, eNorm_neg,
    SimpleProcess.coe_zero] at h
  refine h.trans ?_
  refine (Measure.controlNormSq_mono_process (ae_of_all _ fun ω t _ _ ↦ ?_)).trans
    (Measure.controlNormSq_mono_right (ae_of_all _ fun ω ↦ min_le_left _ _) _)
  simp

/-- **Associativity of the stochastic integral.** Let `A` be a control process of `X`, and let `S`
be the integral of `V` against `X`, as the limit of `Vₙ ●[B₂] X`. Strictly before the stopping time
`τ`, the integral `Y` of `W` against `S`, as the limit of `Wₙ ●[B₁] S`, is almost surely equal to
the integral `Y'` of the product `B₃ (W, V)` against `X`, as the limit of `Zₙ ●[B₄] X`. The simple
processes `Vₙ` and `Zₙ` tend to their limits in the control seminorm of `A` at `τ`, and `Wₙ` in that
of `c (A + ∫ ‖V‖² dA)`. The convergence is only assumed strictly before `τ`, so this last process
need not be a control process of `S`. -/
theorem ae_eq_of_tendsto_integral (hA : B₄.IsControlProcess X A 𝓕 P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hc : ‖B₃‖ ≤ c)
    (hτ : IsStoppingTime 𝓕 τ) (hV : IsControlIntegrable 𝓕 A V)
    (hVn : Tendsto (fun n ↦ P.controlNormSq A τ (⇑(Vn n) - V)) atTop (𝓝 0))
    (hS : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (Vn n ●[B₂] X) t ω) atTop (𝓝 (S t ω)))
    {W : ι → Ω → E'} (hW : StronglyMeasurable (uncurry W))
    {Wn : ℕ → SimpleProcess E' 𝓕} {Y : ι → Ω → H}
    (hWn : Tendsto (fun n ↦ P.controlNormSq (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) τ
      (⇑(Wn n) - W)) atTop (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (Wn n ●[B₁] S) t ω) atTop (𝓝 (Y t ω)))
    {Zn : ℕ → SimpleProcess J 𝓕} {Y' : ι → Ω → H}
    (hZn : Tendsto (fun n ↦ P.controlNormSq A τ (⇑(Zn n) - fun t ω ↦ B₃ (W t ω) (V t ω)))
      atTop (𝓝 0))
    (hY' : ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω →
      Tendsto (fun n ↦ (Zn n ●[B₄] X) t ω) atTop (𝓝 (Y' t ω))) :
    ∀ᵐ ω ∂P, ∀ t : ι, (t : WithTop ι) < τ ω → Y t ω = Y' t ω := by
  have hV' : StronglyMeasurable (uncurry V) :=
    hV.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod
  have h_bilin {U : ι → Ω → E'} (hU : StronglyMeasurable (uncurry U)) :
      StronglyMeasurable (uncurry fun t ω ↦ B₃ (U t ω) (V t ω)) :=
    B₃.continuous₂.comp_stronglyMeasurable (hU.prodMk hV')
  have hW_meas (n : ℕ) : StronglyMeasurable (uncurry (⇑(Wn n) - W)) :=
    (Wn n).stronglyMeasurable_uncurry.sub hW
  -- `Zn n - B₃ (Wn n) V = (Zn n - B₃ W V) - B₃ (Wn n - W) V`, and both terms tend to `0`
  have h_eq (n : ℕ) : (⇑(Zn n) - fun t ω ↦ B₃ (Wn n t ω) (V t ω)) =
      (⇑(Zn n) - fun t ω ↦ B₃ (W t ω) (V t ω)) - fun t ω ↦ B₃ ((⇑(Wn n) - W) t ω) (V t ω) := by
    ext t ω
    simp
  have h_lim : Tendsto (fun n ↦ P.controlNormSq A τ
      (⇑(Zn n) - fun t ω ↦ B₃ (Wn n t ω) (V t ω))) atTop (𝓝 0) := by
    simp only [h_eq]
    refine Measure.tendsto_controlNormSq_sub (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl)
      hA.monotone hA.isRightContinuous hτ.measurable'
      (fun n ↦ (Zn n).stronglyMeasurable_uncurry.sub (h_bilin hW)) (fun n ↦ h_bilin (hW_meas n))
      hZn ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWn (fun _ ↦ zero_le)
      fun n ↦ hV.controlNormSq_bilin_le hc P τ _
  have h_max : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω),
      ‖(Zn n ●[B₄] X) t ω - (Wn n ●[B₁] S) t ω‖ₑ) 2 P) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_nhds_zero_iff two_ne_zero).1 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le) fun n ↦
        hA.eLpNorm_iSup_integral_sub_integral_sq_le hX_rc hX h_assoc hτ hV' hVn hS (Wn n) (Zn n)
  have h_eq := ae_eq_of_tendsto_eLpNorm_iSup_edist (S := fun ω ↦ {t : ι | (t : WithTop ι) < τ ω})
    two_ne_zero (by simpa only [mem_ofPred_eq, eDist_eq_eNorm_sub] using h_max) hY' hY
  exact h_eq.mono fun ω hω t ht ↦ (hω t ht).symm

end ContinuousLinearMap.IsControlProcess

/-! ### Iterated stochastic integrals -/

namespace ContinuousLinearMap.IsControlProcess

variable {ι Ω E E' F G H J : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup J]
  [NormedSpace ℝ J]
  {B₁ : E' →L[ℝ] G →L[ℝ] H} {B₂ : E →L[ℝ] F →L[ℝ] G} {B₃ : E' →L[ℝ] E →L[ℝ] J}
  {B₄ : J →L[ℝ] F →L[ℝ] H} {A : ι → Ω → ℝ} {V : ι → Ω → E} {W : ι → Ω → E'} {X : ι → Ω → F}
  {c : ℝ}

/-- **The control process of the stochastic integral.** Let `A` be a control process of `X`, for
`B₂` and for `B₄`, and let `V` be integrable with respect to `A`. Then `c (A + ∫ ‖V‖² dA)` is a
control process of the stochastic integral `∫ B₂(V, dX)`, for every bound `c` of `‖B₃‖`. -/
protected theorem stochIntegral (hA₂ : B₂.IsControlProcess X A 𝓕 P)
    (hA₄ : B₄.IsControlProcess X A 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hc : ‖B₃‖ ≤ c)
    (hV : IsControlIntegrable 𝓕 A V) :
    B₁.IsControlProcess (B₂.stochIntegral V X 𝓕 P)
      (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) 𝓕 P := by
  obtain ⟨Vn, hVn⟩ := hA₂.exists_isApproxSeq hV
  exact hA₄.of_tendsto_integral hX_rc hX h_assoc hc hV hVn.isStoppingTime_controlTime
    (ae_of_all _ hVn.eventually_lt_controlTime) hVn.tendsto_controlNormSq
    (hVn.ae_tendsto_stochIntegral hX hX_rc)

/-- **Associativity of the stochastic integral.** Let `A` be a control process of `X`, for `B₂` and
for `B₄`, where `B₁ (x, B₂ (y, z)) = B₄ (B₃ (x, y), z)`. Let `V` be integrable with respect to `A`,
and `W` with respect to the control process `c (A + ∫ ‖V‖² dA)` of `∫ B₂(V, dX)`, where `‖B₃‖ ≤ c`.
Then the integral of `W` against `∫ B₂(V, dX)` is the integral of `B₃ (W, V)` against `X`. -/
theorem stochIntegral_stochIntegral [CompleteSpace H] (hA₂ : B₂.IsControlProcess X A 𝓕 P)
    (hA₄ : B₄.IsControlProcess X A 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (h_assoc : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hc : ‖B₃‖ ≤ c)
    (hV : IsControlIntegrable 𝓕 A V)
    (hW : IsControlIntegrable 𝓕 (fun t ω ↦ c * (A t ω + sqNormIntegral A V t ω)) W) :
    B₁.stochIntegral W (B₂.stochIntegral V X 𝓕 P) 𝓕 P ≡ᵐ[P]
      B₄.stochIntegral (fun t ω ↦ B₃ (W t ω) (V t ω)) X 𝓕 P := by
  obtain ⟨Vn, hVn⟩ := hA₂.exists_isApproxSeq hV
  obtain ⟨Wn, hWn⟩ :=
    (hA₂.stochIntegral hA₄ hX hX_rc h_assoc hc hV).exists_isApproxSeq hW
  obtain ⟨Zn, hZn⟩ := hA₄.exists_isApproxSeq (hV.bilin hc hW)
  have hVn_lim := hVn.ae_tendsto_stochIntegral hX hX_rc
  have hWn_lim := hWn.ae_tendsto_stochIntegral (aestronglyMeasurable_stochIntegral hX)
    (ae_isRightContinuous_stochIntegral hX hX_rc)
  have hZn_lim := hZn.ae_tendsto_stochIntegral hX hX_rc
  -- the two integrals agree strictly before the minimum of the three localizing times of level `k`
  have h (k : ℕ) := hA₄.ae_eq_of_tendsto_integral hX_rc hX h_assoc hc
    ((hVn.isStoppingTime_controlTime k).min
      ((hWn.isStoppingTime_controlTime k).min (hZn.isStoppingTime_controlTime k))) hV
    ((hVn.tendsto_controlNormSq k).controlNormSq_of_le (ae_of_all _ fun ω ↦ min_le_left _ _))
    (hVn_lim.mono fun ω hω t _ ↦ hω t)
    (hW.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod)
    ((hWn.tendsto_controlNormSq k).controlNormSq_of_le
      (ae_of_all _ fun ω ↦ (min_le_right _ _).trans (min_le_left _ _)))
    (hWn_lim.mono fun ω hω t _ ↦ hω t)
    ((hZn.tendsto_controlNormSq k).controlNormSq_of_le
      (ae_of_all _ fun ω ↦ (min_le_right _ _).trans (min_le_right _ _)))
    (hZn_lim.mono fun ω hω t _ ↦ hω t)
  filter_upwards [ae_all_iff.2 h] with ω hω t
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := ((hVn.eventually_lt_controlTime ω t).and
    ((hWn.eventually_lt_controlTime ω t).and (hZn.eventually_lt_controlTime ω t))).exists
  exact hω k t (lt_min hk₁ (lt_min hk₂ hk₃))

/-- **Associativity of the stochastic integral, for a real integrand.** Let `A` be a control process
of `X`, let `V` be integrable with respect to `A`, and let the real process `K` be integrable with
respect to `A + ∫ ‖V‖² dA`. Then the integral of `K` against `∫ B(V, dX)` is the integral of `K V`
against `X`. -/
theorem stochIntegral_lsmul_stochIntegral {B : E →L[ℝ] F →L[ℝ] G}
    (hA : B.IsControlProcess X A 𝓕 P) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (hV : IsControlIntegrable 𝓕 A V)
    {K : ι → Ω → ℝ} (hK : IsControlIntegrable 𝓕 (fun t ω ↦ A t ω + sqNormIntegral A V t ω) K) :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).stochIntegral K
        (B.stochIntegral V X 𝓕 P) 𝓕 P ≡ᵐ[P]
      B.stochIntegral (fun t ω ↦ K t ω • V t ω) X 𝓕 P :=
  hA.stochIntegral_stochIntegral (B₃ := ContinuousLinearMap.lsmul ℝ ℝ) hA hX hX_rc
    (fun x y z ↦ by simp) ContinuousLinearMap.opNorm_lsmul_le hV (by simpa only [one_mul] using hK)

end ContinuousLinearMap.IsControlProcess
