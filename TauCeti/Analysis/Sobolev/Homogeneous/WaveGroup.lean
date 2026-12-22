/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Fourier
public import TauCeti.Analysis.PDE.Wave.Propagator

/-!
# The free wave group on `\dot H^1(E) × L²(E)`

The free wave equation `∂ₜ²u - Δu = 0` with data `u(0) = f`, `∂ₜu(0) = g` has the solution
`u(t) = cos(tD) f + D⁻¹ sin(tD) g`, `D = √(-Δ)`, and `∂ₜu(t) = -D sin(tD) f + cos(tD) g`. Its
energy `‖∇u(t)‖₂² + ‖∂ₜu(t)‖₂²` is conserved, and the natural space of data is the energy space
`\dot H^1(E) × L²(E)`, a Hilbert space with the squared norm `‖∇f‖₂² + ‖g‖₂²`. This file
constructs the free wave propagator `S(t) (f, g) = (u(t), ∂ₜu(t))` on all of the energy space
(`TauCeti.HomogeneousH1.wavePropagator`) and proves that it is a strongly continuous unitary group
(`TauCeti.HomogeneousH1.waveGroup`). The energy-critical wave equation is posed in this space, and
its profile decompositions are taken along this group.

The construction diagonalizes the wave equation by the half-wave group `W(t) = exp(itD)` on `L²`
(`TauCeti.halfWavePropagator`). Through the isometry `D : \dot H^1 ≃ L²`, the data `(f, g)` become
the pair `(D f, g)` of `L²` functions, and the two half-wave profiles `D f - i g` and `D f + i g`
evolve by `W(t)` and by `W(-t)`, which are unitary. The profiles determine the data, and the
parallelogram law turns the conservation of their norms into the conservation of energy.

On the Fourier side `S(t)` is the rotation by the angle `2π t ‖ξ‖` of the pair of the weighted
transform `2π ‖ξ‖ 𝓕 f` of the displacement and the transform `𝓕 g` of the velocity
(`TauCeti.HomogeneousH1.coeFn_sqrtNegLaplacianFourierEquiv_fst_wavePropagator`,
`TauCeti.HomogeneousH1.coeFn_fourier_snd_wavePropagator`). When `f` is also in `L²` the
displacement of `S(t) (f, g)` is the free wave `cos(tD) f + D⁻¹ sin(tD) g` of
`TauCeti.waveCosPropagator` and `TauCeti.waveSinPropagator`
(`TauCeti.HomogeneousH1.sobolevEmbeddingL_fst_wavePropagator_ae_eq`).

## Main declarations

* `TauCeti.HomogeneousH1.wavePropagator`: the propagator `S(t)` on `\dot H^1 × L²`.
* `TauCeti.HomogeneousH1.wavePropagator_add_apply`, `TauCeti.HomogeneousH1.wavePropagator_zero`:
  the group law.
* `TauCeti.HomogeneousH1.norm_wavePropagator_apply`,
  `TauCeti.HomogeneousH1.inner_wavePropagator_apply`,
  `TauCeti.HomogeneousH1.adjoint_wavePropagator`: conservation of energy and unitarity.
* `TauCeti.HomogeneousH1.waveGroup`, `TauCeti.HomogeneousH1.isUnitary_waveGroup`: the strongly
  continuous unitary group.
* `TauCeti.HomogeneousH1.coeFn_sqrtNegLaplacianFourierEquiv_fst_wavePropagator`,
  `TauCeti.HomogeneousH1.coeFn_fourier_snd_wavePropagator`: the Fourier-side formulas.
* `TauCeti.HomogeneousH1.sobolevEmbeddingL_fst_wavePropagator_ae_eq`: agreement with the free
  wave on `L²` data.

## References

* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical focusing non-linear wave equation*, Acta Math. 201 (2008), 147–212, for the
  free wave group on `\dot H^1 × L²`.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2.
-/

public section

noncomputable section

open FourierTransform MeasureTheory Module Complex
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

namespace TauCeti.HomogeneousH1

/-- The outgoing half-wave profile `D f - i g` of wave data `(f, g)`. -/
private def profilePlus :
    WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E)) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (invSqrtNegLaplacian (E := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      WithLp.fstL 2 ℂ _ _ - I • WithLp.sndL 2 ℂ _ _

/-- The incoming half-wave profile `D f + i g` of wave data `(f, g)`. -/
private def profileMinus :
    WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E)) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (invSqrtNegLaplacian (E := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      WithLp.fstL 2 ℂ _ _ + I • WithLp.sndL 2 ℂ _ _

private theorem profilePlus_apply (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    profilePlus x = invSqrtNegLaplacian.symm x.fst - I • x.snd :=
  (rfl)

private theorem profileMinus_apply (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    profileMinus x = invSqrtNegLaplacian.symm x.fst + I • x.snd :=
  (rfl)

/-- The **free wave propagator** `S(t)` on the energy space `\dot H^1(E) × L²(E)`: for data
`(f, g)` it is the pair `(u(t), ∂ₜu(t))` of the free wave `u(t) = cos(tD) f + D⁻¹ sin(tD) g`, with
`∂ₜu(t) = -D sin(tD) f + cos(tD) g`
(`TauCeti.HomogeneousH1.coeFn_sqrtNegLaplacianFourierEquiv_fst_wavePropagator`,
`TauCeti.HomogeneousH1.coeFn_fourier_snd_wavePropagator`). It is built from the half-wave group
`W(t) = exp(itD)`: the profiles `D f ∓ i g` evolve by `W(±t)`, and
`D u(t) = (W(t) (D f - i g) + W(-t) (D f + i g)) / 2`,
`∂ₜu(t) = i (W(t) (D f - i g) - W(-t) (D f + i g)) / 2`. -/
def wavePropagator (t : ℝ) :
    WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E)) →L[ℂ]
      WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (HomogeneousH1 E)
      (Lp ℂ 2 (volume : Measure E))).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.prod
      ((invSqrtNegLaplacian (E := E)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        ((2 : ℂ)⁻¹ • (TauCeti.halfWavePropagator ℂ t ∘L profilePlus (E := E) +
          TauCeti.halfWavePropagator ℂ (-t) ∘L profileMinus (E := E))))
      (((2 : ℂ)⁻¹ * I) • (TauCeti.halfWavePropagator ℂ t ∘L profilePlus (E := E) -
          TauCeti.halfWavePropagator ℂ (-t) ∘L profileMinus (E := E)))

private theorem invSqrtNegLaplacian_symm_fst_wavePropagator (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    invSqrtNegLaplacian.symm (wavePropagator t x).fst =
      (2 : ℂ)⁻¹ • (TauCeti.halfWavePropagator ℂ t (profilePlus x) +
        TauCeti.halfWavePropagator ℂ (-t) (profileMinus x)) := by
  simp [wavePropagator]

private theorem snd_wavePropagator (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    (wavePropagator t x).snd =
      ((2 : ℂ)⁻¹ * I) • (TauCeti.halfWavePropagator ℂ t (profilePlus x) -
        TauCeti.halfWavePropagator ℂ (-t) (profileMinus x)) := by
  simp [wavePropagator]

/-- The outgoing profile evolves by the half-wave group `W(t)`. -/
private theorem profilePlus_wavePropagator (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    profilePlus (wavePropagator t x) = TauCeti.halfWavePropagator ℂ t (profilePlus x) := by
  rw [profilePlus_apply, invSqrtNegLaplacian_symm_fst_wavePropagator, snd_wavePropagator,
    smul_smul, mul_left_comm, I_mul_I]
  module

/-- The incoming profile evolves by the half-wave group `W(-t)`. -/
private theorem profileMinus_wavePropagator (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    profileMinus (wavePropagator t x) = TauCeti.halfWavePropagator ℂ (-t) (profileMinus x) := by
  rw [profileMinus_apply, invSqrtNegLaplacian_symm_fst_wavePropagator, snd_wavePropagator,
    smul_smul, mul_left_comm, I_mul_I]
  module

/-- Wave data are determined by `D f` and `g`. -/
private theorem ext_of_invSqrtNegLaplacian_symm
    {x y : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))}
    (h₁ : invSqrtNegLaplacian.symm x.fst = invSqrtNegLaplacian.symm y.fst) (h₂ : x.snd = y.snd) :
    x = y :=
  WithLp.ofLp_injective 2 (Prod.ext (invSqrtNegLaplacian.symm.injective h₁) h₂)

/-- At time `0` the wave propagator is the identity. -/
@[simp]
theorem wavePropagator_zero :
    wavePropagator 0 =
      ContinuousLinearMap.id ℂ (WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) := by
  ext1 x
  refine ext_of_invSqrtNegLaplacian_symm ?_ ?_
  · rw [invSqrtNegLaplacian_symm_fst_wavePropagator, neg_zero]
    simp only [TauCeti.phasePropagator_zero, ContinuousLinearMap.id_apply, profilePlus_apply,
      profileMinus_apply]
    module
  · rw [snd_wavePropagator, neg_zero]
    simp only [TauCeti.phasePropagator_zero, ContinuousLinearMap.id_apply, profilePlus_apply,
      profileMinus_apply]
    match_scalars
    · ring
    · linear_combination -I_sq

/-- **The group law** `S(s + t) = S(s) S(t)` of the free wave propagator. -/
theorem wavePropagator_add_apply (s t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    wavePropagator (s + t) x = wavePropagator s (wavePropagator t x) := by
  refine ext_of_invSqrtNegLaplacian_symm ?_ ?_
  · rw [invSqrtNegLaplacian_symm_fst_wavePropagator, invSqrtNegLaplacian_symm_fst_wavePropagator,
      profilePlus_wavePropagator, profileMinus_wavePropagator, neg_add,
      TauCeti.halfWavePropagator_add_apply, TauCeti.halfWavePropagator_add_apply]
  · rw [snd_wavePropagator, snd_wavePropagator, profilePlus_wavePropagator,
      profileMinus_wavePropagator, neg_add, TauCeti.halfWavePropagator_add_apply,
      TauCeti.halfWavePropagator_add_apply]

/-- **The group law** `S(s + t) = S(s) S(t)` of the free wave propagator. -/
theorem wavePropagator_add (s t : ℝ) :
    wavePropagator (s + t) = (wavePropagator s).comp (wavePropagator (E := E) t) := by
  ext1 x
  exact wavePropagator_add_apply s t x

@[simp]
theorem wavePropagator_neg_apply_wavePropagator_apply (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    wavePropagator (-t) (wavePropagator t x) = x := by
  rw [← wavePropagator_add_apply, neg_add_cancel, wavePropagator_zero,
    ContinuousLinearMap.id_apply]

@[simp]
theorem wavePropagator_apply_wavePropagator_neg_apply (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    wavePropagator t (wavePropagator (-t) x) = x := by
  simpa using wavePropagator_neg_apply_wavePropagator_apply (-t) x

/-- **Conservation of energy** for the free wave:
`‖∇u(t)‖₂² + ‖∂ₜu(t)‖₂² = ‖∇f‖₂² + ‖g‖₂²`. -/
@[simp]
theorem norm_wavePropagator_apply (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    ‖wavePropagator t x‖ = ‖x‖ := by
  have hX := parallelogram_law_with_norm ℂ (TauCeti.halfWavePropagator ℂ t (profilePlus x))
    (TauCeti.halfWavePropagator ℂ (-t) (profileMinus x))
  have hP := parallelogram_law_with_norm ℂ (invSqrtNegLaplacian.symm x.fst) (I • x.snd)
  rw [TauCeti.norm_phasePropagator_apply, TauCeti.norm_phasePropagator_apply] at hX
  rw [← profilePlus_apply, ← profileMinus_apply, norm_smul, norm_I, one_mul,
    LinearIsometryEquiv.norm_map] at hP
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, ← LinearIsometryEquiv.norm_map invSqrtNegLaplacian.symm,
    invSqrtNegLaplacian_symm_fst_wavePropagator, snd_wavePropagator, norm_smul, norm_smul,
    norm_mul, norm_I, mul_one, norm_inv, Complex.norm_ofNat, mul_pow, mul_pow]
  linarith

/-- The free wave propagator preserves the inner product of `\dot H^1 × L²`. -/
theorem inner_wavePropagator_apply (t : ℝ)
    (x y : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    ⟪wavePropagator t x, wavePropagator t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (wavePropagator (E := E) t)).1
    (norm_wavePropagator_apply t) x y

/-- The adjoint of `S(t)` on `\dot H^1 × L²` is `S(-t)`. -/
theorem adjoint_wavePropagator (t : ℝ) :
    ContinuousLinearMap.adjoint (wavePropagator (E := E) t) = wavePropagator (-t) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (wavePropagator (-t))
    (wavePropagator (E := E) t)).2 fun x y ↦ ?_).symm
  rw [← inner_wavePropagator_apply t, wavePropagator_apply_wavePropagator_neg_apply]

/-- **Strong continuity**: `t ↦ S(t) x` is continuous for all wave data `x ∈ \dot H^1 × L²`. -/
theorem continuous_wavePropagator_apply
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    Continuous fun t ↦ wavePropagator t x := by
  have hW (y : Lp ℂ 2 (volume : Measure E)) :
      Continuous fun t ↦ TauCeti.halfWavePropagator ℂ t y :=
    TauCeti.continuous_phasePropagator_apply _ y
  have hW' (y : Lp ℂ 2 (volume : Measure E)) :
      Continuous fun t ↦ TauCeti.halfWavePropagator ℂ (-t) y :=
    (hW y).comp continuous_neg
  have h₁ : Continuous fun t ↦ (wavePropagator t x).fst := by
    have h := invSqrtNegLaplacian.continuous.comp
      ((continuous_const (y := (2 : ℂ)⁻¹)).smul
        ((hW (profilePlus x)).add (hW' (profileMinus x))))
    refine h.congr fun t ↦ ?_
    simp only [Function.comp_apply, Pi.smul_apply', Pi.add_apply]
    rw [← invSqrtNegLaplacian_symm_fst_wavePropagator, LinearIsometryEquiv.apply_symm_apply]
  have h₂ : Continuous fun t ↦ (wavePropagator t x).snd := by
    refine ((continuous_const (y := (2 : ℂ)⁻¹ * I)).smul
      ((hW (profilePlus x)).sub (hW' (profileMinus x)))).congr
      fun t ↦ ?_
    simp only [Pi.smul_apply', Pi.sub_apply]
    rw [snd_wavePropagator]
  exact (WithLp.homeomorphProd 2 _ _).symm.continuous.comp (h₁.prodMk h₂)

variable (E) in
/-- The free wave propagators `t ↦ S(t)` as a strongly continuous one-parameter group on the
energy space `\dot H^1(E) × L²(E)`. -/
def waveGroup :
    Semigroups.StronglyContinuousGroup (WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E)))
    where
  toFun t := (wavePropagator (E := E) t).restrictScalars ℝ
  map_zero' := by
    ext1 x
    simp
  map_add' s t := by
    ext1 x
    simp [wavePropagator_add_apply]
  continuousAt_zero' x := (continuous_wavePropagator_apply x).continuousAt

@[simp]
theorem waveGroup_apply (t : ℝ) (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    waveGroup E t x = wavePropagator t x :=
  (rfl)

/-- The free wave group on `\dot H^1 × L²` is unitary. -/
theorem isUnitary_waveGroup : (waveGroup E).IsUnitary :=
  Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t x y ↦
    inner_wavePropagator_apply t x y

/-! #### The wave propagator on the Fourier side -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
/-- `sin x = i (e^{-ix} - e^{ix}) / 2` for the half-wave phases `x = ±2π t ‖ξ‖`. -/
private theorem ofReal_sin_eq_phaseSymbol (t : ℝ) (ξ : E) :
    (Real.sin (t * sqrtNegLaplacianSymbol ξ) : ℂ) = 2⁻¹ * I *
      (phaseSymbol sqrtNegLaplacianSymbol (-t) ξ - phaseSymbol sqrtNegLaplacianSymbol t ξ) := by
  rw [phaseSymbol_apply, phaseSymbol_apply, Complex.ofReal_sin, Complex.sin]
  push_cast
  ring_nf

/-- The half-wave profiles on the Fourier side. -/
private theorem coeFn_fourier_profilePlus
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    𝓕 (profilePlus x) =ᵐ[volume]
      fun ξ ↦ sqrtNegLaplacianFourierEquiv E x.fst ξ - I • 𝓕 x.snd ξ := by
  rw [profilePlus_apply, FourierTransform.fourier_sub, FourierSMul.fourier_smul,
    fourier_invSqrtNegLaplacian_symm]
  filter_upwards [Lp.coeFn_sub (sqrtNegLaplacianFourierEquiv E x.fst) (I • 𝓕 x.snd),
    Lp.coeFn_smul I (𝓕 x.snd)] with ξ h₁ h₂
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply]

private theorem coeFn_fourier_profileMinus
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    𝓕 (profileMinus x) =ᵐ[volume]
      fun ξ ↦ sqrtNegLaplacianFourierEquiv E x.fst ξ + I • 𝓕 x.snd ξ := by
  rw [profileMinus_apply, FourierAdd.fourier_add, FourierSMul.fourier_smul,
    fourier_invSqrtNegLaplacian_symm]
  filter_upwards [Lp.coeFn_add (sqrtNegLaplacianFourierEquiv E x.fst) (I • 𝓕 x.snd),
    Lp.coeFn_smul I (𝓕 x.snd)] with ξ h₁ h₂
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply]

/-- On the Fourier side the displacement of the free wave is
`D u(t) = cos(tD) D f + sin(tD) g`: the weighted transform `2π ‖ξ‖ 𝓕 u(t)` is
`cos(2π t ‖ξ‖) 2π ‖ξ‖ 𝓕 f + sin(2π t ‖ξ‖) 𝓕 g`. -/
theorem coeFn_sqrtNegLaplacianFourierEquiv_fst_wavePropagator (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    sqrtNegLaplacianFourierEquiv E (wavePropagator t x).fst =ᵐ[volume] fun ξ ↦
      (Real.cos (t * sqrtNegLaplacianSymbol ξ) : ℂ) • sqrtNegLaplacianFourierEquiv E x.fst ξ +
        (Real.sin (t * sqrtNegLaplacianSymbol ξ) : ℂ) • 𝓕 x.snd ξ := by
  rw [← fourier_invSqrtNegLaplacian_symm, invSqrtNegLaplacian_symm_fst_wavePropagator,
    FourierSMul.fourier_smul, FourierAdd.fourier_add]
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (𝓕 (TauCeti.halfWavePropagator ℂ t (profilePlus x)) +
      𝓕 (TauCeti.halfWavePropagator ℂ (-t) (profileMinus x))),
    Lp.coeFn_add (𝓕 (TauCeti.halfWavePropagator ℂ t (profilePlus x)))
      (𝓕 (TauCeti.halfWavePropagator ℂ (-t) (profileMinus x))),
    coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol t (profilePlus x),
    coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol (-t) (profileMinus x),
    coeFn_fourier_profilePlus x, coeFn_fourier_profileMinus x] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.smul_apply, h₂, Pi.add_apply, h₃, h₄, h₅, h₆, ofReal_sin_eq_phaseSymbol,
    ← waveCosSymbol_apply, waveCosSymbol_eq_phaseSymbol]
  simp only [smul_eq_mul]
  ring

/-- On the Fourier side the velocity of the free wave is
`∂ₜu(t) = -sin(tD) D f + cos(tD) g`: its transform is
`-sin(2π t ‖ξ‖) 2π ‖ξ‖ 𝓕 f + cos(2π t ‖ξ‖) 𝓕 g`. -/
theorem coeFn_fourier_snd_wavePropagator (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    𝓕 (wavePropagator t x).snd =ᵐ[volume] fun ξ ↦
      -(Real.sin (t * sqrtNegLaplacianSymbol ξ) : ℂ) • sqrtNegLaplacianFourierEquiv E x.fst ξ +
        (Real.cos (t * sqrtNegLaplacianSymbol ξ) : ℂ) • 𝓕 x.snd ξ := by
  rw [snd_wavePropagator, FourierSMul.fourier_smul, fourier_sub]
  filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹ * I)
      (𝓕 (TauCeti.halfWavePropagator ℂ t (profilePlus x)) -
        𝓕 (TauCeti.halfWavePropagator ℂ (-t) (profileMinus x))),
    Lp.coeFn_sub (𝓕 (TauCeti.halfWavePropagator ℂ t (profilePlus x)))
      (𝓕 (TauCeti.halfWavePropagator ℂ (-t) (profileMinus x))),
    coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol t (profilePlus x),
    coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol (-t) (profileMinus x),
    coeFn_fourier_profilePlus x, coeFn_fourier_profileMinus x] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, h₅, h₆, ofReal_sin_eq_phaseSymbol,
    ← waveCosSymbol_apply, waveCosSymbol_eq_phaseSymbol]
  simp only [smul_eq_mul]
  linear_combination (-(2 : ℂ)⁻¹ * (phaseSymbol sqrtNegLaplacianSymbol t ξ +
    phaseSymbol sqrtNegLaplacianSymbol (-t) ξ) * 𝓕 x.snd ξ) * I_sq

/-- **The wave propagator on `\dot H^1 × L²` extends the free wave on `H¹ × L²`.** If the
displacement `f ∈ \dot H^1` represents an `L²` function `F`, then the displacement of `S(t) (f, g)`
represents `u(t) = cos(tD) F + D⁻¹ sin(tD) g` (`TauCeti.waveCosPropagator`,
`TauCeti.waveSinPropagator`). -/
theorem sobolevEmbeddingL_fst_wavePropagator_ae_eq {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (t : ℝ)
    {x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))}
    {F : Lp ℂ 2 (volume : Measure E)} (h : sobolevEmbeddingL hexp x.fst =ᵐ[volume] F) :
    sobolevEmbeddingL hexp (wavePropagator t x).fst =ᵐ[volume]
      (waveCosPropagator ℂ t F + waveSinPropagator ℂ t x.snd : Lp ℂ 2 (volume : Measure E)) := by
  rw [sobolevEmbeddingL_ae_eq_iff_fourierRep hq, fourierRep_ae_eq_iff] at h ⊢
  rw [FourierAdd.fourier_add]
  filter_upwards [coeFn_sqrtNegLaplacianFourierEquiv_fst_wavePropagator t x, h,
    Lp.coeFn_add (𝓕 (waveCosPropagator ℂ t F)) (𝓕 (waveSinPropagator ℂ t x.snd)),
    coeFn_fourier_waveCosPropagator t F, coeFn_fourier_waveSinPropagator t x.snd]
    with ξ h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, Pi.add_apply, h₄, h₅, ← sqrtNegLaplacianSymbol_mul_waveSinSymbol,
    waveCosSymbol_apply]
  simp only [Complex.real_smul, smul_eq_mul]
  ring

end TauCeti.HomogeneousH1
