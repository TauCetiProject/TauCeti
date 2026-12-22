/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Fourier
public import TauCeti.Analysis.Fourier.PhaseGroup

/-!
# Unitary groups of real Fourier multipliers on `\dot H^1(E)`

Let `ω : E → ℝ` be continuous. On `L²(E; ℂ)` the operators `exp(itω(D))`, the Fourier multipliers
with the unimodular symbols `ξ ↦ exp(i t ω(ξ))`, form a strongly continuous unitary group
(`TauCeti.phaseGroup`). They commute with `D = √(-Δ)`, so they preserve the gradient norm
`‖∇f‖₂ = ‖D f‖₂`, and they act on the homogeneous energy space `\dot H^1(E)` as well. This file
constructs that action, `TauCeti.HomogeneousH1.phasePropagator`, by conjugating with the isometry
`D⁻¹ : L² ≃ \dot H^1` of `TauCeti.HomogeneousH1.invSqrtNegLaplacian`:

`exp(itω(D)) f = D⁻¹ (exp(itω(D)) (D f))`.

On the Fourier side it is again multiplication by `exp(i t ω(ξ))`, both of the weighted transform
`2π ‖ξ‖ 𝓕 f` and of the Fourier representative of `f`. The group law, unitarity and strong
continuity carry over from `L²`, and `TauCeti.HomogeneousH1.phaseGroup` bundles them as a strongly
continuous unitary group on `\dot H^1(E)`.

For `d = dim E ≥ 3` the action extends the one on `L²`, through the Sobolev realization
`TauCeti.HomogeneousH1.sobolevEmbeddingL` with `q = 2d/(d-2)`: if `f ∈ \dot H^1(E)` represents a
function `F ∈ L²`, that is `f ∈ \dot H^1 ∩ L² = H¹`, then `exp(itω(D)) f` represents the `L²`
function `exp(itω(D)) F` (`TauCeti.HomogeneousH1.sobolevEmbeddingL_phasePropagator_ae_eq`). So in
these dimensions the groups below extend the free propagators from `H¹` to the energy space.

The free dispersive groups are the special cases:

* `TauCeti.HomogeneousH1.schrodingerPropagator`: the Schrödinger group `exp(itΔ)`, the multiplier
  `exp(-4π² i t ‖ξ‖²)`, extending `TauCeti.schrodingerPropagator` for `d ≥ 3`;
* `TauCeti.HomogeneousH1.halfWavePropagator`: the half-wave group `exp(itD)`, the multiplier
  `exp(2π i t ‖ξ‖)`, extending `TauCeti.halfWavePropagator` for `d ≥ 3`; the group `exp(-itD)` is
  its value at `-t`.

## Main declarations

* `TauCeti.HomogeneousH1.phasePropagator`: the operator `exp(itω(D))` on `\dot H^1(E)`.
* `TauCeti.HomogeneousH1.coeFn_sqrtNegLaplacianFourierEquiv_phasePropagator`,
  `TauCeti.HomogeneousH1.fourierRep_phasePropagator`: its action on the Fourier side.
* `TauCeti.HomogeneousH1.phasePropagator_add`, `TauCeti.HomogeneousH1.inner_phasePropagator_apply`,
  `TauCeti.HomogeneousH1.adjoint_phasePropagator`: the group law and unitarity.
* `TauCeti.HomogeneousH1.phaseGroup`, `TauCeti.HomogeneousH1.isUnitary_phaseGroup`: the strongly
  continuous unitary group.
* `TauCeti.HomogeneousH1.sobolevEmbeddingL_phasePropagator_ae_eq`: agreement with the `L²` group
  on `\dot H^1 ∩ L²`, for `dim E ≥ 3`.

## References

* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical, focusing, non-linear Schrödinger equation in the radial case*, Invent. Math.
  166 (2006), 645–675, for the free Schrödinger group on `\dot H^1(ℝ^d)`.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Sections 2.1 and 2.2.
-/

public section

noncomputable section

open FourierTransform MeasureTheory Module
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

namespace TauCeti.HomogeneousH1

variable (ω : C(E, ℝ))

/-- The unitary operator `exp(itω(D))` on `\dot H^1(E)`, for a continuous real phase `ω`: the
`L²` operator `TauCeti.phasePropagator` conjugated by the isometry `D⁻¹ : L² ≃ \dot H^1`. On the
Fourier side it multiplies by `exp(i t ω(ξ))`
(`TauCeti.HomogeneousH1.coeFn_sqrtNegLaplacianFourierEquiv_phasePropagator`). -/
def phasePropagator (t : ℝ) : HomogeneousH1 E →L[ℂ] HomogeneousH1 E :=
  (invSqrtNegLaplacian (E := E)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    TauCeti.phasePropagator ℂ ω t ∘L
      (invSqrtNegLaplacian (E := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- `D` intertwines the propagators on `\dot H^1` and on `L²`:
`D (exp(itω(D)) f) = exp(itω(D)) (D f)`. -/
@[simp]
theorem invSqrtNegLaplacian_symm_phasePropagator (t : ℝ) (f : HomogeneousH1 E) :
    invSqrtNegLaplacian.symm (phasePropagator ω t f) =
      TauCeti.phasePropagator ℂ ω t (invSqrtNegLaplacian.symm f) := by
  simp [phasePropagator]

/-- `D⁻¹` intertwines the propagators on `L²` and on `\dot H^1`:
`exp(itω(D)) (D⁻¹ g) = D⁻¹ (exp(itω(D)) g)`. -/
@[simp]
theorem phasePropagator_invSqrtNegLaplacian (t : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
    phasePropagator ω t (invSqrtNegLaplacian g) =
      invSqrtNegLaplacian (TauCeti.phasePropagator ℂ ω t g) := by
  simp [phasePropagator]

/-- On the Fourier side, `exp(itω(D))` multiplies the weighted transform `2π ‖ξ‖ 𝓕 f` by
`exp(i t ω(ξ))`. -/
theorem coeFn_sqrtNegLaplacianFourierEquiv_phasePropagator (t : ℝ) (f : HomogeneousH1 E) :
    sqrtNegLaplacianFourierEquiv E (phasePropagator ω t f) =ᵐ[volume]
      fun ξ ↦ phaseSymbol ω t ξ • sqrtNegLaplacianFourierEquiv E f ξ := by
  rw [← fourier_invSqrtNegLaplacian_symm, ← fourier_invSqrtNegLaplacian_symm,
    invSqrtNegLaplacian_symm_phasePropagator]
  exact coeFn_fourier_phasePropagator ω t _

/-- On the Fourier side, `exp(itω(D))` multiplies the Fourier representative by
`exp(i t ω(ξ))`. -/
theorem fourierRep_phasePropagator (t : ℝ) (f : HomogeneousH1 E) :
    fourierRep (phasePropagator ω t f) =ᵐ[volume]
      fun ξ ↦ phaseSymbol ω t ξ • fourierRep f ξ := by
  rw [fourierRep_ae_eq_iff]
  filter_upwards [coeFn_sqrtNegLaplacianFourierEquiv_phasePropagator ω t f,
    coeFn_sqrtNegLaplacianFourierEquiv f] with ξ h₁ h₂
  rw [h₁, h₂, smul_comm]

/-- `exp(i0ω(D))` is the identity. -/
@[simp]
theorem phasePropagator_zero :
    phasePropagator ω 0 = ContinuousLinearMap.id ℂ (HomogeneousH1 E) := by
  ext1 f
  simp [phasePropagator]

/-- **The group law** `exp(i(s + t)ω(D)) = exp(isω(D)) exp(itω(D))` on `\dot H^1`. -/
theorem phasePropagator_add (s t : ℝ) :
    phasePropagator ω (s + t) = (phasePropagator ω s).comp (phasePropagator (E := E) ω t) := by
  ext1 f
  simp [phasePropagator, TauCeti.phasePropagator_add_apply]

theorem phasePropagator_add_apply (s t : ℝ) (f : HomogeneousH1 E) :
    phasePropagator ω (s + t) f = phasePropagator ω s (phasePropagator ω t f) := by
  rw [phasePropagator_add, ContinuousLinearMap.comp_apply]

@[simp]
theorem phasePropagator_neg_apply_phasePropagator_apply (t : ℝ) (f : HomogeneousH1 E) :
    phasePropagator ω (-t) (phasePropagator ω t f) = f := by
  rw [← phasePropagator_add_apply, neg_add_cancel, phasePropagator_zero,
    ContinuousLinearMap.id_apply]

@[simp]
theorem phasePropagator_apply_phasePropagator_neg_apply (t : ℝ) (f : HomogeneousH1 E) :
    phasePropagator ω t (phasePropagator ω (-t) f) = f := by
  simpa using phasePropagator_neg_apply_phasePropagator_apply ω (-t) f

/-- **Conservation of the energy norm**: `‖∇(exp(itω(D)) f)‖₂ = ‖∇f‖₂`. -/
@[simp]
theorem norm_phasePropagator_apply (t : ℝ) (f : HomogeneousH1 E) :
    ‖phasePropagator ω t f‖ = ‖f‖ := by
  simp [phasePropagator]

/-- `exp(itω(D))` preserves the inner product `⟪f, g⟫ = ∫ ⟪∇f, ∇g⟫` of `\dot H^1`. -/
@[simp]
theorem inner_phasePropagator_apply (t : ℝ) (f g : HomogeneousH1 E) :
    ⟪phasePropagator ω t f, phasePropagator ω t g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map invSqrtNegLaplacian.symm,
    invSqrtNegLaplacian_symm_phasePropagator, invSqrtNegLaplacian_symm_phasePropagator,
    TauCeti.inner_phasePropagator_apply, LinearIsometryEquiv.inner_map_map]

/-- The adjoint of `exp(itω(D))` on `\dot H^1` is `exp(i(-t)ω(D))`. -/
theorem adjoint_phasePropagator (t : ℝ) :
    ContinuousLinearMap.adjoint (phasePropagator (E := E) ω t) = phasePropagator ω (-t) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (phasePropagator ω (-t))
    (phasePropagator (E := E) ω t)).2 fun f g ↦ ?_).symm
  rw [← inner_phasePropagator_apply ω t, phasePropagator_apply_phasePropagator_neg_apply]

/-- **Strong continuity**: `t ↦ exp(itω(D)) f` is continuous for every `f ∈ \dot H^1`. -/
theorem continuous_phasePropagator_apply (f : HomogeneousH1 E) :
    Continuous fun t ↦ phasePropagator ω t f :=
  invSqrtNegLaplacian.continuous.comp
    (TauCeti.continuous_phasePropagator_apply ω (invSqrtNegLaplacian.symm f))

variable (E) in
/-- The operators `t ↦ exp(itω(D))` as a strongly continuous one-parameter group on
`\dot H^1(E)`. -/
def phaseGroup : Semigroups.StronglyContinuousGroup (HomogeneousH1 E) where
  toFun t := (phasePropagator ω t).restrictScalars ℝ
  map_zero' := by
    ext1 f
    simp
  map_add' s t := by
    ext1 f
    simp [phasePropagator_add_apply]
  continuousAt_zero' f := (continuous_phasePropagator_apply ω f).continuousAt

@[simp]
theorem phaseGroup_apply (t : ℝ) (f : HomogeneousH1 E) :
    phaseGroup E ω t f = phasePropagator ω t f :=
  (rfl)

/-- The group generated by a real Fourier multiplier on `\dot H^1` is unitary. -/
theorem isUnitary_phaseGroup : (phaseGroup E ω).IsUnitary :=
  Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t f g ↦
    inner_phasePropagator_apply ω t f g

/-- **Joint strong continuity**: `(t, f) ↦ exp(itω(D)) f` is continuous on `ℝ × \dot H^1`. -/
theorem continuous_phasePropagator_uncurry :
    Continuous fun p : ℝ × HomogeneousH1 E ↦ phasePropagator ω p.1 p.2 := by
  simpa only [phaseGroup_apply] using (phaseGroup E ω).continuous_uncurry

/-! ### Agreement with the group on `L²` -/

variable {q : ℝ≥0∞}

/-- **The propagator on `\dot H^1` extends the propagator on `L²`**, for `d = dim E ≥ 3` (through
the Sobolev realization `TauCeti.HomogeneousH1.sobolevEmbeddingL` with `q = 2d/(d-2)`). If
`f ∈ \dot H^1` represents an `L²` function `F`, then `exp(itω(D)) f` represents
`exp(itω(D)) F`. -/
theorem sobolevEmbeddingL_phasePropagator_ae_eq (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (t : ℝ) {f : HomogeneousH1 E}
    {F : Lp ℂ 2 (volume : Measure E)} (h : sobolevEmbeddingL hexp f =ᵐ[volume] F) :
    sobolevEmbeddingL hexp (phasePropagator ω t f) =ᵐ[volume] TauCeti.phasePropagator ℂ ω t F := by
  rw [sobolevEmbeddingL_ae_eq_iff_fourierRep hq] at h ⊢
  filter_upwards [fourierRep_phasePropagator ω t f, h,
    coeFn_fourier_phasePropagator ω t F] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-! ### The Schrödinger and half-wave groups -/

/-- The **Schrödinger group** `exp(itΔ)` on `\dot H^1(E)`: the Fourier multiplier with symbol
`exp(-4π² i t ‖ξ‖²)`. For `dim E ≥ 3` it extends `TauCeti.schrodingerPropagator` from
`\dot H^1 ∩ L²` (`TauCeti.HomogeneousH1.sobolevEmbeddingL_phasePropagator_ae_eq`). -/
abbrev schrodingerPropagator (t : ℝ) : HomogeneousH1 E →L[ℂ] HomogeneousH1 E :=
  phasePropagator laplacianSymbol t

theorem schrodingerPropagator_def (t : ℝ) :
    schrodingerPropagator (E := E) t = phasePropagator laplacianSymbol t :=
  (rfl)

/-- The **half-wave group** `exp(itD)` on `\dot H^1(E)`, `D = √(-Δ)`: the Fourier multiplier with
symbol `exp(2π i t ‖ξ‖)`. For `dim E ≥ 3` it extends `TauCeti.halfWavePropagator` from
`\dot H^1 ∩ L²` (`TauCeti.HomogeneousH1.sobolevEmbeddingL_phasePropagator_ae_eq`), and `exp(-itD)`
is its value at `-t`. -/
abbrev halfWavePropagator (t : ℝ) : HomogeneousH1 E →L[ℂ] HomogeneousH1 E :=
  phasePropagator sqrtNegLaplacianSymbol t

theorem halfWavePropagator_def (t : ℝ) :
    halfWavePropagator (E := E) t = phasePropagator sqrtNegLaplacianSymbol t :=
  (rfl)

end TauCeti.HomogeneousH1
