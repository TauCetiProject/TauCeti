/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Partial
public import TauCeti.Analysis.Distribution.TemperedDistribution.WavePacket
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding.Schwartz
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Calculus.Deriv.DominatedLinearMap
import TauCeti.Analysis.Calculus.Deriv.ListSum
import TauCeti.Analysis.Normed.Group.ListSum
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# The symbol of an operator from its values on wave packets

Let `T` be a linear operator on the complex Schwartz functions on `ℝⁿ` and let `θ` be a Schwartz
function. The **wave packet symbol** of `T` with amplitude `θ` is

`σ(x, ξ) = exp(-i ⟪x, ξ⟫) · T (exp(i ⟪·, ξ⟫) θ) (x)`

(`LinearMap.wavePacketSymbol`). If every Sobolev norm `‖T u‖_{H^s}` is bounded by some Sobolev
norm of `u`, then `σ` is smooth in `(x, ξ)` and `u ↦ T (θ u)` is the quantization of `σ`
(`TauCeti.contDiff_wavePacketSymbol`, `TauCeti.quantizeSchwartzValue_wavePacketSymbol`), and it is
the only symbol with this quantization (`TauCeti.coefficient_eq_wavePacketSymbol`). So an operator
that only sees its input where `θ = 1`, such as an operator compressed by cutoffs, is a
quantization, with a symbol given by a formula.

The derivatives of the symbol are controlled by Sobolev bounds of the operator. Let every Sobolev
norm of `T u` be bounded by some Sobolev norm of `u`. If moreover `T` is bounded by `C` from `H^t`
to `H^s`, with `s > |α| + n / 2`, then `∂_x^α ∂_ξ^β σ` is bounded, for `x` in a compact set, by a
multiple of `C ⟨ξ⟩ ^ (t + ℓ)`. The exponent `ℓ` depends only on `α`, `β`, `θ` and the compact set,
and not on `T`, `s` or `t` (`TauCeti.exists_norm_mixedDeriv_wavePacketSymbol_le`). In particular an
operator gaining many Sobolev orders has a symbol decaying to a high order. If a family `T z` of
such operators, for `z` near `r`, depends differentiably on the complex parameter `z` in all
Sobolev norms, with a derivative `T'` that is again bounded into every Sobolev space from some
Sobolev space, so does its symbol (`TauCeti.hasDerivAt_mixedDeriv_wavePacketSymbol`).

## The argument

The wave packet of frequency `ξ` is the inverse Fourier transform of a translate of `𝓕 θ`, so
`ξ ↦ L (exp(i ⟪·, ξ⟫) θ)` is, for a continuous linear map `L` on Schwartz space, the convolution of
a tempered distribution with a Schwartz function. Hence it is smooth, its derivative in the
direction `v` is its value for the amplitude `i ⟪·, v⟫ θ`, and integrating it against `𝓕 u` gives
`L (θ u)` (`SchwartzMap.contDiff_apply_cutoffExponential_one`,
`SchwartzMap.fderiv_apply_cutoffExponential_one`,
`SchwartzMap.integral_smul_apply_cutoffExponential_one`).
Differentiating `T (exp(i ⟪·, ξ⟫) θ) (x)` in `x` replaces `T` by a derivative of `T`, so all mixed
derivatives are values of the same form.

## Main declarations

* `LinearMap.wavePacketSymbol`: the wave packet symbol.
* `TauCeti.quantizeSchwartzValue_wavePacketSymbol`: it quantizes to `u ↦ T (θ u)`.
* `TauCeti.coefficient_eq_wavePacketSymbol`: it is the only symbol quantizing to `u ↦ T (θ u)`.
* `TauCeti.exists_norm_mixedDeriv_wavePacketSymbol_le`: symbol bounds from Sobolev bounds.
* `TauCeti.hasDerivAt_mixedDeriv_wavePacketSymbol`: differentiation in a parameter.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, §18.1
  (the symbol of an operator from its values on exponentials).
* M. E. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap TemperedDistribution LineDeriv Real
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace BesselPotentialSpace

namespace SchwartzMap

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- An operator on Schwartz functions bounded from `H^t` to `H^s`, `s > dim E / 2`, is continuous
into the bounded continuous functions with the supremum norm. -/
private theorem exists_clm_apply_eq {T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)} {s t C : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (hT : ∀ u, ‖toBesselPotentialSpaceCLM s 2 (T u)‖ ≤ C * ‖toBesselPotentialSpaceCLM t 2 u‖) :
    ∃ L : 𝓢(E, ℂ) →L[ℂ] (E →ᵇ ℂ), ∀ u x, L u x = T u x := by
  obtain ⟨D, hD0, hD⟩ := exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpaceCLM
    (E := E) (F := ℂ) (s := s) (k := 0) (by simpa using hs)
  let L₀ : 𝓢(E, ℂ) →ₗ[ℂ] (E →ᵇ ℂ) := (toBoundedContinuousFunctionCLM ℂ E ℂ).toLinearMap ∘ₗ T
  refine ⟨⟨L₀, ?_⟩, fun u x ↦ by
    rw [ContinuousLinearMap.coe_mk', LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      toBoundedContinuousFunctionCLM_apply]⟩
  have hb (u : 𝓢(E, ℂ)) : ‖L₀ u‖ ≤ D * |C| * ‖toBesselPotentialSpaceCLM t 2 u‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
    have h := hD (T u) 0 le_rfl x
    rw [norm_iteratedFDeriv_zero] at h
    calc ‖T u x‖ ≤ D * ‖toBesselPotentialSpaceCLM s 2 (T u)‖ := h
      _ ≤ D * (|C| * ‖toBesselPotentialSpaceCLM t 2 u‖) := by
        gcongr
        exact (hT u).trans (by gcongr; exact le_abs_self C)
      _ = _ := by ring
  refine continuous_of_continuousAt_zero L₀ ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hb ?_
  have h : Continuous fun u : 𝓢(E, ℂ) ↦ D * |C| * ‖toBesselPotentialSpaceCLM t 2 u‖ := by fun_prop
  simpa using h.tendsto 0

/-- Every Sobolev norm of `T u` is bounded by some Sobolev norm of `u`. -/
private def SobolevCont (T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)) : Prop :=
  ∀ s : ℝ, ∃ t C : ℝ, ∀ u, ‖toBesselPotentialSpaceCLM s 2 (T u)‖ ≤
    C * ‖toBesselPotentialSpaceCLM t 2 u‖

private theorem SobolevCont.exists_clm {T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)} (hT : SobolevCont T) :
    ∃ L : 𝓢(E, ℂ) →L[ℂ] (E →ᵇ ℂ), ∀ u x, L u x = T u x :=
  let ⟨_, _, hC⟩ := hT (Module.finrank ℝ E + 1)
  exists_clm_apply_eq (by linarith [(Module.finrank ℝ E).cast_nonneg (α := ℝ)]) hC

private theorem SobolevCont.lineDeriv_comp {T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)} (hT : SobolevCont T)
    (v : E) : SobolevCont ((lineDerivOpCLM ℂ 𝓢(E, ℂ) v).toLinearMap ∘ₗ T) := fun s ↦ by
  obtain ⟨t, C, hC⟩ := hT (s + 1)
  let D := BesselPotentialSpace.lineDerivCLM (F := ℂ) (s := s) ENNReal.one_lt_two
    ENNReal.ofNat_ne_top v
  have hD (f : 𝓢(E, ℂ)) : D (toBesselPotentialSpaceCLM (s + 1) 2 f) =
      toBesselPotentialSpaceCLM s 2 (∂_{v} f) :=
    BesselPotentialSpace.ext (by simp [D, lineDerivOp_toTemperedDistributionCLM_eq])
  refine ⟨t, ‖D‖ * C, fun u ↦ ?_⟩
  calc ‖toBesselPotentialSpaceCLM s 2 (∂_{v} (T u))‖
      = ‖D (toBesselPotentialSpaceCLM (s + 1) 2 (T u))‖ := by rw [hD]
    _ ≤ ‖D‖ * ‖toBesselPotentialSpaceCLM (s + 1) 2 (T u)‖ := D.le_opNorm _
    _ ≤ ‖D‖ * (C * ‖toBesselPotentialSpaceCLM t 2 u‖) := by gcongr; exact hC u
    _ = _ := by ring

/-- The value at `x` of `T` applied to the wave packet of frequency `ξ` and amplitude `θ`. -/
private def packetValue (T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)) (θ : 𝓢(E, ℂ)) (p : E × E) : ℂ :=
  T (θ.cutoffExponential 1 p.2 1) p.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem packetValue_apply (T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)) (θ : 𝓢(E, ℂ)) (p : E × E) :
    packetValue T θ p = T (θ.cutoffExponential 1 p.2 1) p.1 := (rfl)

private theorem SobolevCont.continuous_packetValue {T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)}
    (hT : SobolevCont T) (θ : 𝓢(E, ℂ)) : Continuous (packetValue T θ) := by
  obtain ⟨L, hL⟩ := hT.exists_clm
  have h : packetValue T θ = fun p ↦ L (θ.cutoffExponential 1 p.2 (1 : ℂ)) p.1 :=
    funext fun p ↦ by rw [packetValue_apply, hL]
  rw [h]
  exact ((contDiff_apply_cutoffExponential_one L θ).continuous.comp continuous_snd).eval
    continuous_fst

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_packetValue_fst (T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)) (θ : 𝓢(E, ℂ)) (p : E × E) :
    HasFDerivAt (fun x ↦ packetValue T θ (x, p.2))
      (fderiv ℝ (fun x ↦ packetValue T θ (x, p.2)) p.1) p.1 := by
  simp only [packetValue_apply]
  exact (T (θ.cutoffExponential 1 p.2 1)).differentiableAt.hasFDerivAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_packetValue_fst (T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)) (θ : 𝓢(E, ℂ)) (p : E × E)
    (v : E) : fderiv ℝ (fun x ↦ packetValue T θ (x, p.2)) p.1 v =
      packetValue ((lineDerivOpCLM ℂ 𝓢(E, ℂ) v).toLinearMap ∘ₗ T) θ p := by
  simp only [packetValue_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    lineDerivOpCLM_apply, lineDerivOp_apply_eq_fderiv]

private theorem SobolevCont.fderiv_packetValue_snd {T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)}
    (hT : SobolevCont T) (θ : 𝓢(E, ℂ)) (p : E × E) :
    DifferentiableAt ℝ (fun ξ ↦ packetValue T θ (p.1, ξ)) p.2 ∧
    ∀ v, fderiv ℝ (fun ξ ↦ packetValue T θ (p.1, ξ)) p.2 v =
      packetValue T (Complex.I • smulLeftCLM ℂ (⟪·, v⟫) θ) p := by
  obtain ⟨L, hL⟩ := hT.exists_clm
  let L' : 𝓢(E, ℂ) →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ p.1 ∘L L
  have h (θ' : 𝓢(E, ℂ)) (ξ : E) : packetValue T θ' (p.1, ξ) =
      L' (θ'.cutoffExponential 1 ξ (1 : ℂ)) := by
    rw [packetValue_apply, ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply,
      hL]
  simp only [h]
  refine ⟨(contDiff_apply_cutoffExponential_one L' θ).differentiable (by simp) _, fun v ↦ ?_⟩
  rw [fderiv_apply_cutoffExponential_one, ← h]

private theorem SobolevCont.contDiff_packetValue {T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)}
    (hT : SobolevCont T) (θ : 𝓢(E, ℂ)) : ContDiff ℝ ∞ (packetValue T θ) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing T θ with
  | zero => exact contDiff_zero.2 (hT.continuous_packetValue θ)
  | succ k ih =>
    set f₁ : E → E → E →L[ℝ] ℂ := fun x ξ ↦ fderiv ℝ (fun y ↦ packetValue T θ (y, ξ)) x
    set f₂ : E → E → E →L[ℝ] ℂ := fun x ξ ↦ fderiv ℝ (fun η ↦ packetValue T θ (x, η)) ξ
    have h₁ (p : E × E) (v : E) : f₁ p.1 p.2 v =
        packetValue ((lineDerivOpCLM ℂ 𝓢(E, ℂ) v).toLinearMap ∘ₗ T) θ p :=
      fderiv_packetValue_fst T θ p v
    have h₂ (p : E × E) (v : E) : f₂ p.1 p.2 v =
        packetValue T (Complex.I • smulLeftCLM ℂ (⟪·, v⟫) θ) p :=
      (hT.fderiv_packetValue_snd θ p).2 v
    have hc₁ : Continuous ↿f₁ := continuous_clm_apply.2 fun v ↦
      ((hT.lineDeriv_comp v).continuous_packetValue θ).congr fun p ↦ (h₁ p v).symm
    have hc₂ : Continuous ↿f₂ := continuous_clm_apply.2 fun v ↦
      (hT.continuous_packetValue _).congr fun p ↦ (h₂ p v).symm
    have hd (p : E × E) : HasFDerivAt (packetValue T θ)
        ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p :=
      (hasStrictFDerivAt_uncurry_coprod (f := fun x ξ ↦ packetValue T θ (x, ξ)) (f₁ := f₁)
        (f₂ := f₂) (.of_forall fun q ↦ hasFDerivAt_packetValue_fst T θ q)
        (.of_forall fun q ↦ (hT.fderiv_packetValue_snd θ q).1.hasFDerivAt)
        hc₁.continuousAt hc₂.continuousAt).hasFDerivAt
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hd p).differentiableAt, by simp, contDiff_clm_apply_iff.2 fun v ↦ ?_⟩
    have hv : (fun p ↦ fderiv ℝ (packetValue T θ) p v) = fun p ↦
        packetValue ((lineDerivOpCLM ℂ 𝓢(E, ℂ) v.1).toLinearMap ∘ₗ T) θ p +
          packetValue T (Complex.I • smulLeftCLM ℂ (⟪·, v.2⟫) θ) p := funext fun p ↦ by
      rw [(hd p).fderiv, ContinuousLinearMap.coprod_apply, h₁, h₂]
    rw [hv]
    exact (ih (hT.lineDeriv_comp v.1) θ).add (ih hT _)

end SchwartzMap

namespace TauCeti

open SchwartzMap

variable {n : ℕ}

private theorem coordinateDeriv_apply_schwartz (α : List (Fin n)) :
    ∃ D : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ), ∀ f : 𝓢(CoordinateSpace n, ℂ),
      coordinateDeriv α f = D f := by
  induction α with
  | nil => exact ⟨LinearMap.id, fun f ↦ by simp⟩
  | cons j α ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨(lineDerivOpCLM ℂ 𝓢(CoordinateSpace n, ℂ)
      (EuclideanSpace.single j (1 : ℝ))).toLinearMap ∘ₗ D, fun f ↦ funext fun x ↦ ?_⟩
    rw [coordinateDeriv_cons, hD, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      lineDerivOpCLM_apply, lineDerivOp_apply_eq_fderiv]

/-- The mixed derivatives of `(x, ξ) ↦ T (exp(i ⟪·, ξ⟫) θ) (x)` are the position derivatives of `T`
applied to wave packets of another amplitude, which does not depend on `T`. -/
private theorem exists_mixedDeriv_packetValue (α β : List (Fin n)) (θ : 𝓢(CoordinateSpace n, ℂ)) :
    ∃ θ' : 𝓢(CoordinateSpace n, ℂ), ∀ T : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ),
      SobolevCont T → ∀ x ξ, mixedDeriv α β (packetValue T θ) x ξ =
        coordinateDeriv α (T (θ'.cutoffExponential 1 ξ 1)) x := by
  suffices h : ∃ θ' : 𝓢(CoordinateSpace n, ℂ),
      ∀ T : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ), SobolevCont T → ∀ x ξ,
        coordinateDeriv β (fun η ↦ packetValue T θ (x, η)) ξ = packetValue T θ' (x, ξ) by
    obtain ⟨θ', h⟩ := h
    refine ⟨θ', fun T hT x ξ ↦ ?_⟩
    rw [mixedDeriv_def]
    simp only [h T hT]
    simp only [packetValue_apply]
  induction β with
  | nil => exact ⟨θ, fun T _ x ξ ↦ by simp⟩
  | cons j β ih =>
    obtain ⟨θ', h⟩ := ih
    refine ⟨Complex.I • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (EuclideanSpace.single j (1 : ℝ))) θ',
      fun T hT x ξ ↦ ?_⟩
    rw [coordinateDeriv_cons, funext (h T hT x)]
    exact (hT.fderiv_packetValue_snd θ' (x, ξ)).2 _

end TauCeti

namespace LinearMap

open TauCeti

variable {n : ℕ}

/-- The **wave packet symbol** `σ(x, ξ) = exp(-i ⟪x, ξ⟫) T (exp(i ⟪·, ξ⟫) θ) (x)` of an operator `T`
on Schwartz functions, for the amplitude `θ`, as a multiple of the identity of `ℂ`. -/
def wavePacketSymbol (T : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ))
    (θ : 𝓢(CoordinateSpace n, ℂ)) (p : CoordinateSpace n × CoordinateSpace n) : ℂ →L[ℂ] ℂ :=
  (Complex.exp (((-⟪p.1, p.2⟫ : ℝ) : ℂ) * Complex.I) * T (θ.cutoffExponential 1 p.2 1) p.1) •
    ContinuousLinearMap.id ℂ ℂ

variable {θ : 𝓢(CoordinateSpace n, ℂ)}

theorem wavePacketSymbol_apply (T : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ))
    (p : CoordinateSpace n × CoordinateSpace n) :
    T.wavePacketSymbol θ p = (Complex.exp (((-⟪p.1, p.2⟫ : ℝ) : ℂ) * Complex.I) *
      T (θ.cutoffExponential 1 p.2 1) p.1) • ContinuousLinearMap.id ℂ ℂ := (rfl)

/-- The wave packet symbol of the zero operator is zero. -/
@[simp]
theorem wavePacketSymbol_zero :
    (0 : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ)).wavePacketSymbol θ = 0 := by
  ext p
  simp [wavePacketSymbol_apply]

/-- The wave packet symbol of a sum of operators is the sum of their wave packet symbols. -/
theorem wavePacketSymbol_add (T T' : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ)) :
    (T + T').wavePacketSymbol θ = T.wavePacketSymbol θ + T'.wavePacketSymbol θ := by
  ext p
  simp [wavePacketSymbol_apply, mul_add]

/-- The wave packet symbol of a multiple of an operator is the multiple of its wave packet
symbol. -/
theorem wavePacketSymbol_smul (c : ℂ)
    (T : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ)) :
    (c • T).wavePacketSymbol θ = c • T.wavePacketSymbol θ := by
  funext p
  simp [wavePacketSymbol_apply, smul_smul, mul_left_comm]

/-- The wave packet symbol of a difference of operators is the difference of their wave packet
symbols. -/
theorem wavePacketSymbol_sub (T T' : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ)) :
    (T - T').wavePacketSymbol θ = T.wavePacketSymbol θ - T'.wavePacketSymbol θ := by
  ext p
  simp [wavePacketSymbol_apply, mul_sub]

end LinearMap

namespace TauCeti

open SchwartzMap

variable {n : ℕ} {T : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ)}
  {θ : 𝓢(CoordinateSpace n, ℂ)}

private theorem hasTemperateGrowth_phase :
    (fun p : CoordinateSpace n × CoordinateSpace n ↦
      Complex.exp (((-⟪p.1, p.2⟫ : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth := by
  have h := ((innerSL ℝ (E := CoordinateSpace n)).bilinear_hasTemperateGrowth
    (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n)).hasTemperateGrowth
    (ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)).hasTemperateGrowth).neg
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

/-- The bilinear map `(a, b) ↦ (a b) • id`. -/
private def mulId : ℂ →L[ℝ] ℂ →L[ℝ] ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ →L[ℂ] ℂ)
    ((ContinuousLinearMap.toSpanSingleton ℂ (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ)) ∘L
      ContinuousLinearMap.mul ℝ ℂ

private theorem mulId_apply (a b : ℂ) : mulId a b = (a * b) • ContinuousLinearMap.id ℂ ℂ := by
  simp [mulId]

/-- **Wave packet symbols are smooth**, for an operator whose values are bounded in every Sobolev
norm by some Sobolev norm of the argument. -/
theorem contDiff_wavePacketSymbol (hT : ∀ s : ℝ, ∃ t C : ℝ, ∀ u,
      ‖toBesselPotentialSpaceCLM s 2 (T u)‖ ≤ C * ‖toBesselPotentialSpaceCLM t 2 u‖) :
    ContDiff ℝ ∞ (T.wavePacketSymbol θ) := by
  have h : T.wavePacketSymbol θ = fun p ↦ (Complex.exp (((-⟪p.1, p.2⟫ : ℝ) : ℂ) * Complex.I) *
      packetValue T θ p) • ContinuousLinearMap.id ℂ ℂ :=
    funext fun p ↦ by rw [T.wavePacketSymbol_apply, packetValue_apply]
  rw [h]
  exact (hasTemperateGrowth_phase.1.mul (SobolevCont.contDiff_packetValue hT θ)).smul
    contDiff_const

/-- **The wave packet symbol of `T` with amplitude `θ` quantizes to `u ↦ T (θ u)`**, for an operator
whose values are bounded in every Sobolev norm by some Sobolev norm of the argument. -/
theorem quantizeSchwartzValue_wavePacketSymbol (hT : ∀ s : ℝ, ∃ t C : ℝ, ∀ u,
      ‖toBesselPotentialSpaceCLM s 2 (T u)‖ ≤ C * ‖toBesselPotentialSpaceCLM t 2 u‖)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (T.wavePacketSymbol θ) u x =
      T (SchwartzMap.smulLeftCLM ℂ ⇑θ u) x := by
  obtain ⟨L, hL⟩ := SobolevCont.exists_clm hT
  have h := integral_smul_apply_cutoffExponential_one
    (BoundedContinuousFunction.evalCLM ℂ x ∘L L) θ u
  simp only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.evalCLM_apply, hL] at h
  rw [quantizeSchwartzValue_def, ← h]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  have hexp : (𝐞 ⟪ζ, x⟫ : ℂ) * Complex.exp (((-⟪x, (2 * π) • ζ⟫ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Real.fourierChar_apply, ← Complex.exp_add, inner_smul_right, real_inner_comm]
    push_cast
    ring_nf
    simp
  simp only [LinearMap.wavePacketSymbol_apply, Circle.smul_def, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, SchwartzMap.fourier_coe]
  linear_combination (T (θ.cutoffExponential 1 ((2 * π) • ζ) 1) x * 𝓕 (⇑u) ζ) * hexp

/-- The mixed derivatives of the wave packet symbol, by the Leibniz rule: they are finite sums of
derivatives of the phase times position derivatives of `T` applied to wave packets of frequency
`ξ`, whose amplitudes do not depend on `T`. -/
private theorem exists_mixedDeriv_wavePacketSymbol (θ : 𝓢(CoordinateSpace n, ℂ)) :
    ∃ Θ : List (Fin n) → List (Fin n) → 𝓢(CoordinateSpace n, ℂ),
      ∀ T : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ), SobolevCont T →
      ∀ α β x ξ, mixedDeriv α β (T.wavePacketSymbol θ) x ξ =
        (β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦
          mulId (mixedDeriv s.1 t.1 (fun p : CoordinateSpace n × CoordinateSpace n ↦
            Complex.exp (((-⟪p.1, p.2⟫ : ℝ) : ℂ) * Complex.I)) x ξ)
            (coordinateDeriv s.2 (T ((Θ s.2 t.2).cutoffExponential 1 ξ 1)) x)).sum).sum := by
  choose Θ hΘ using fun α β : List (Fin n) ↦ exists_mixedDeriv_packetValue α β θ
  refine ⟨Θ, fun T hT α β x ξ ↦ ?_⟩
  have h : T.wavePacketSymbol θ = fun p ↦
      mulId (Complex.exp (((-⟪p.1, p.2⟫ : ℝ) : ℂ) * Complex.I)) (packetValue T θ p) :=
    funext fun p ↦ by rw [mulId_apply, T.wavePacketSymbol_apply, packetValue_apply]
  rw [h, mulId.mixedDeriv_of_bilinear (hasTemperateGrowth_phase.1.of_le (by simp))
    ((hT.contDiff_packetValue θ).of_le (by simp))]
  simp only [hΘ _ _ T hT]

private theorem exists_norm_coordinateDeriv_le (α : List (Fin n)) {s : ℝ}
    (hs : (n : ℝ) < 2 * (s - α.length)) : ∃ C, 0 ≤ C ∧ ∀ (f : 𝓢(CoordinateSpace n, ℂ)) x,
      ‖coordinateDeriv α f x‖ ≤ C * ‖toBesselPotentialSpaceCLM s 2 f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpaceCLM
    (E := CoordinateSpace n) (F := ℂ) (s := s) (k := α.length) (by simpa using hs)
  exact ⟨C, hC0, fun f x ↦ (norm_coordinateDeriv_le α (f.smooth _).contDiffAt).trans
    (hC f _ le_rfl x)⟩

private theorem exists_norm_mixedDeriv_phase_le (α β : List (Fin n))
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (fun p : CoordinateSpace n × CoordinateSpace n ↦
        Complex.exp (((-⟪p.1, p.2⟫ : ℝ) : ℂ) * Complex.I)) x ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2) := by
  obtain ⟨N, C, hC⟩ := hasTemperateGrowth_phase (n := n).2 (α.length + β.length)
  obtain ⟨B, hB0, hB⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨N, |C| * (2 + B) ^ N, by positivity, fun x hx ξ ↦ ?_⟩
  refine (norm_mixedDeriv_le α β (hasTemperateGrowth_phase.1.of_le (by simp)) x ξ).trans
    ((hC (x, ξ)).trans ?_)
  have h1 : 1 ≤ √(1 + ‖ξ‖ ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖ξ‖])
  have h2 : ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h3 : 1 + ‖(x, ξ)‖ ≤ (2 + B) * √(1 + ‖ξ‖ ^ 2) := by
    have : ‖(x, ξ)‖ ≤ B + ‖ξ‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [hB x hx, norm_nonneg ξ]) (by linarith)
    nlinarith
  calc C * (1 + ‖(x, ξ)‖) ^ N ≤ |C| * ((2 + B) * √(1 + ‖ξ‖ ^ 2)) ^ N := by
        gcongr
        exact le_abs_self C
    _ = _ := by
        rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
        ring_nf

/-- One bound for the values of a function at the finitely many pairs of words that occur in the
Leibniz rule. -/
private theorem exists_forall_mem_revzip_le (ℓ : List (Fin n) → List (Fin n) → ℕ)
    (α β : List (Fin n)) : ∃ N : ℕ, ∀ t ∈ β.sublists'.revzip, ∀ s ∈ α.sublists'.revzip,
      ℓ s.1 t.1 ≤ N :=
  ⟨((β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦ ℓ s.1 t.1).sum).sum),
    fun _ ht _ hs ↦ (List.single_le_sum (by simp) _ (List.mem_map_of_mem hs)).trans
      (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun t ↦
        (α.sublists'.revzip.map fun s ↦ ℓ s.1 t.1).sum) ht))⟩

/-- The Sobolev embedding for all coordinate derivatives of order at most `k`. -/
private theorem exists_forall_norm_coordinateDeriv_le {k : ℕ} {s : ℝ} (hs : (n : ℝ) < 2 * (s - k)) :
    ∃ E : List (Fin n) → ℝ, (∀ q, 0 ≤ E q) ∧ ∀ q, q.length ≤ k →
      ∀ (f : 𝓢(CoordinateSpace n, ℂ)) x,
        ‖coordinateDeriv q f x‖ ≤ E q * ‖toBesselPotentialSpaceCLM s 2 f‖ := by
  have hE (q : List (Fin n)) : ∃ C, 0 ≤ C ∧ (q.length ≤ k →
      ∀ (f : 𝓢(CoordinateSpace n, ℂ)) x,
        ‖coordinateDeriv q f x‖ ≤ C * ‖toBesselPotentialSpaceCLM s 2 f‖) := by
    by_cases hq : q.length ≤ k
    · obtain ⟨C, hC0, hC⟩ := exists_norm_coordinateDeriv_le (s := s) q (by
        have : (q.length : ℝ) ≤ k := mod_cast hq
        linarith)
      exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hq⟩
  choose E hE0 hE using hE
  exact ⟨E, hE0, hE⟩

/-- The `H^t` norm of a wave packet of frequency `ξ` is at most of order `t` in `ξ`. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_cutoffExponential_le (t : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ (Θ : 𝓢(CoordinateSpace n, ℂ)) (ξ : CoordinateSpace n),
      ‖toBesselPotentialSpaceCLM t 2 (Θ.cutoffExponential 1 ξ (1 : ℂ))‖ ≤
        2 ^ (|t| / 2) * (c * (1 + ‖ξ‖ ^ 2) ^ (t / 2)) * ‖toBesselPotentialSpaceCLM |t| 2 Θ‖ := by
  obtain ⟨c, hc⟩ := exists_one_add_norm_smul_sq_rpow_le (E := CoordinateSpace n)
    (c := (2 * π)⁻¹) (by positivity) (t / 2)
  refine ⟨max c 0, le_max_right _ _, fun Θ ξ ↦ ?_⟩
  have h := norm_toBesselPotentialSpaceCLM_cutoffExponential_one_le t Θ ξ (1 : ℂ)
  rw [norm_one, mul_one] at h
  have hct : (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ (t / 2) ≤ max c 0 * (1 + ‖ξ‖ ^ 2) ^ (t / 2) :=
    (hc ξ).trans (by gcongr; exact le_max_left _ _)
  exact h.trans (by gcongr)

/-- **Symbol bounds from Sobolev bounds.** For all words `α`, `β` and every compact set `K` of
positions there is an exponent `ℓ` with the following property. For all real `s`, `t` with
`s > |α| + n / 2` there is a constant `D` with the following property. Let `T` be an operator whose
values are bounded in every Sobolev norm by some Sobolev norm of the argument, and which is bounded
by `C` from `H^t` to `H^s`. Then `‖∂_x^α ∂_ξ^β σ(x, ξ)‖ ≤ D C (1 + ‖ξ‖²) ^ ((t + ℓ) / 2)` for
`x ∈ K`, where `σ` is its wave packet symbol. -/
theorem exists_norm_mixedDeriv_wavePacketSymbol_le (θ : 𝓢(CoordinateSpace n, ℂ))
    (α β : List (Fin n)) {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ s t : ℝ, n < 2 * (s - α.length) → ∃ D, 0 ≤ D ∧
      ∀ T : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ),
        (∀ s : ℝ, ∃ t C : ℝ, ∀ u,
          ‖toBesselPotentialSpaceCLM s 2 (T u)‖ ≤ C * ‖toBesselPotentialSpaceCLM t 2 u‖) →
        ∀ C : ℝ, 0 ≤ C → (∀ u, ‖toBesselPotentialSpaceCLM s 2 (T u)‖ ≤
          C * ‖toBesselPotentialSpaceCLM t 2 u‖) →
        ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (T.wavePacketSymbol θ) x ξ‖ ≤
          D * C * (1 + ‖ξ‖ ^ 2) ^ ((t + ℓ) / 2) := by
  obtain ⟨Θ, hΘ⟩ := exists_mixedDeriv_wavePacketSymbol θ
  choose! ℓ D₁ hD₁0 hD₁ using fun (s t : List (Fin n)) ↦ exists_norm_mixedDeriv_phase_le s t hK
  -- One exponent for the finitely many derivatives of the phase that occur.
  obtain ⟨N, hN⟩ := exists_forall_mem_revzip_le ℓ α β
  refine ⟨N, by positivity, fun s t hs ↦ ?_⟩
  obtain ⟨c, hc0, hc⟩ := exists_norm_toBesselPotentialSpaceCLM_cutoffExponential_le (n := n) t
  obtain ⟨E, hE0, hE⟩ := exists_forall_norm_coordinateDeriv_le hs
  have hlen : ∀ q ∈ α.sublists'.revzip, q.2.length ≤ α.length := fun q hq ↦ by
    have h := (List.revzip_sublists' _ _ _ hq).length_eq
    simp only [List.length_append] at h
    omega
  -- The constant of one term of the Leibniz rule.
  set A : List (Fin n) → List (Fin n) → ℝ := fun a b ↦
    2 ^ (|t| / 2) * c * ‖toBesselPotentialSpaceCLM |t| 2 (Θ a b)‖
  set B : List (Fin n) × List (Fin n) → List (Fin n) × List (Fin n) → ℝ := fun s t ↦
    D₁ s.1 t.1 * (E s.2 * A s.2 t.2)
  have hB (s t) : 0 ≤ B s t :=
    mul_nonneg (hD₁0 _ _) (mul_nonneg (hE0 _) (by positivity))
  refine ⟨(β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦ B s t).sum).sum,
    List.sum_nonneg fun _ h ↦ ?_, fun T hT C hC0 hC x hx ξ ↦ ?_⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
    exact List.sum_nonneg fun _ h ↦ by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
      exact hB s t
  rw [hΘ T hT, mul_assoc]
  refine norm_list_sum_map_le fun q hq ↦ norm_list_sum_map_le fun p hp ↦ ?_
  have hw : 1 ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖ξ‖)
  rw [mulId_apply, norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_mul]
  calc _ ≤ (D₁ p.1 q.1 * (1 + ‖ξ‖ ^ 2) ^ ((ℓ p.1 q.1 : ℝ) / 2)) *
        (E p.2 * (C * (2 ^ (|t| / 2) * (c * (1 + ‖ξ‖ ^ 2) ^ (t / 2)) *
          ‖toBesselPotentialSpaceCLM |t| 2 (Θ p.2 q.2)‖))) := by
        have h1 := hD₁0 p.1 q.1
        have h2 := hE0 p.2
        gcongr
        · exact hD₁ _ _ x hx ξ
        · refine (hE p.2 (hlen p hp) _ x).trans ?_
          gcongr
          exact (hC _).trans (mul_le_mul_of_nonneg_left (hc _ ξ) hC0)
    _ ≤ (D₁ p.1 q.1 * (1 + ‖ξ‖ ^ 2) ^ ((N : ℝ) / 2)) *
        (E p.2 * (C * (2 ^ (|t| / 2) * (c * (1 + ‖ξ‖ ^ 2) ^ (t / 2)) *
          ‖toBesselPotentialSpaceCLM |t| 2 (Θ p.2 q.2)‖))) := by
        have h1 := hD₁0 p.1 q.1
        have h2 := hE0 p.2
        gcongr
        exact hN q hq p hp
    _ = B p q * (C * (1 + ‖ξ‖ ^ 2) ^ ((t + N) / 2)) := by
        rw [add_div, Real.rpow_add (by positivity)]
        ring

/-- **Wave packet symbols of a differentiable family.** Let the operators `T z`, for `z` near `r`,
and `T'` have values bounded in every Sobolev norm by some Sobolev norm of the argument. If
`z ↦ T z u` is differentiable at `r` in every Sobolev norm, with derivative `T' u`, then every
derivative `∂_x^α ∂_ξ^β` of the wave packet symbol of `T z` is differentiable at `r`, and its
derivative is that of the symbol of `T'`. -/
theorem hasDerivAt_mixedDeriv_wavePacketSymbol {T : ℂ → 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ]
      𝓢(CoordinateSpace n, ℂ)} {T' : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ)} {r : ℂ}
    (hT : ∀ᶠ z in nhds r, ∀ s : ℝ, ∃ t C : ℝ, ∀ u,
      ‖toBesselPotentialSpaceCLM s 2 (T z u)‖ ≤ C * ‖toBesselPotentialSpaceCLM t 2 u‖)
    (hT' : ∀ s : ℝ, ∃ t C : ℝ, ∀ u,
      ‖toBesselPotentialSpaceCLM s 2 (T' u)‖ ≤ C * ‖toBesselPotentialSpaceCLM t 2 u‖)
    (h : ∀ (s : ℝ) u, HasDerivAt (fun z ↦ toBesselPotentialSpaceCLM s 2 (T z u))
      (toBesselPotentialSpaceCLM s 2 (T' u)) r)
    (θ : 𝓢(CoordinateSpace n, ℂ)) (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun z ↦ mixedDeriv α β ((T z).wavePacketSymbol θ) x ξ)
      (mixedDeriv α β (T'.wavePacketSymbol θ) x ξ) r := by
  obtain ⟨Θ, hΘ⟩ := exists_mixedDeriv_wavePacketSymbol θ
  rw [hΘ T' hT']
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hT.mono fun z hz ↦ hΘ (T z) hz α β x ξ)
  refine HasDerivAt.list_sum fun q _ ↦ HasDerivAt.list_sum fun p _ ↦ ?_
  simp only [mulId_apply]
  suffices hd : HasDerivAt (fun z ↦ coordinateDeriv p.2
      (T z ((Θ p.2 q.2).cutoffExponential 1 ξ 1)) x)
      (coordinateDeriv p.2 (T' ((Θ p.2 q.2).cutoffExponential 1 ξ 1)) x) r from
    (hd.const_mul _).smul_const (ContinuousLinearMap.id ℂ ℂ)
  -- Point evaluations of derivatives are bounded by Sobolev norms.
  set u := (Θ p.2 q.2).cutoffExponential 1 ξ (1 : ℂ)
  obtain ⟨C, -, hC⟩ := exists_norm_coordinateDeriv_le (n := n) (s := n + p.2.length + 1) p.2
    (by linarith [n.cast_nonneg (α := ℝ)])
  obtain ⟨D, hD⟩ := coordinateDeriv_apply_schwartz p.2
  let Φ : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] ℂ := ((BoundedContinuousFunction.evalCLM ℂ x).comp
    (toBoundedContinuousFunctionCLM ℂ (CoordinateSpace n) ℂ)).toLinearMap ∘ₗ D
  have hΦ (w : 𝓢(CoordinateSpace n, ℂ)) : Φ w = coordinateDeriv p.2 w x := by
    simp [Φ, hD]
  simp only [← hΦ]
  exact HasDerivAt.linearMap_of_norm_le (Ψ := (toBesselPotentialSpaceCLM _ 2).toLinearMap)
    (fun w ↦ (hΦ w).symm ▸ hC w x) (h (n + p.2.length + 1) u)

/-- **The wave packet symbol is the only symbol quantizing to `u ↦ T (θ u)`**, for an operator whose
values are bounded in every Sobolev norm by some Sobolev norm of the argument. -/
theorem coefficient_eq_wavePacketSymbol {m : ℝ} {b : Symbol n ℂ ℂ m}
    (hT : ∀ s : ℝ, ∃ t C : ℝ, ∀ u,
      ‖toBesselPotentialSpaceCLM s 2 (T u)‖ ≤ C * ‖toBesselPotentialSpaceCLM t 2 u‖)
    (hb : ∀ u x, quantizeSchwartzValue b.coefficient u x = T (smulLeftCLM ℂ ⇑θ u) x) :
    b.coefficient = T.wavePacketSymbol θ := by
  funext ⟨x, ξ⟩
  obtain ⟨C, -, hC⟩ := b.exists_bound {x} isCompact_singleton [] []
  obtain ⟨ℓ, -, hℓ⟩ := exists_norm_mixedDeriv_wavePacketSymbol_le θ [] []
    (isCompact_singleton (x := x))
  obtain ⟨t, C', hC'⟩ := hT (n + 1)
  obtain ⟨D, -, hD⟩ := hℓ (n + 1) t (by simp; linarith [n.cast_nonneg (α := ℝ)])
  refine eq_of_forall_quantizeSchwartzValue_eq
    (b.contDiff_coefficient.continuous.comp (by fun_prop))
    ((contDiff_wavePacketSymbol hT).continuous.comp (by fun_prop))
    (C := C) (m := m) (C' := D * |C'|) (m' := t + ℓ)
    (fun η ↦ by simpa using hC x rfl η)
    (fun η ↦ by
      have := hD _ hT _ (abs_nonneg C') (fun u ↦ (hC' u).trans (by gcongr; exact le_abs_self C'))
        x rfl η
      simpa using this) (fun u _ ↦ ?_) ξ
  rw [hb, quantizeSchwartzValue_wavePacketSymbol hT]

end TauCeti
