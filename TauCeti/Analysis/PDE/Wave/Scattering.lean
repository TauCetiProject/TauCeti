/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Sobolev.EnergyGroup
import TauCeti.Analysis.Sobolev.Homogeneous.Basic

/-!
# Fourier profiles and scattering for the wave equation

The sign-parameterized `waveProfile` takes the `L²` Fourier data `D f̂` and `ĝ`, where
`sqrtNegLaplacianSymbol ξ = 2π ‖ξ‖` is the symbol of `D`: for `s = ±1` the profile at time `t` is
`exp(2π i s t ‖ξ‖) (D f̂(ξ) + i s ĝ(ξ))`. The identity
`norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq` gives the combined squared norm of the
two profiles. Its Schwartz specialization uses `SchwartzMap.norm_sqrtNegLaplacianFourierToLp_sq`
to identify the displacement term with gradient energy via the homogeneous Sobolev norm.

For data `x = (f, g)` in the energy space `\dot H^1 × L²` the Fourier data are
`D f̂ = TauCeti.HomogeneousH1.sqrtNegLaplacianFourierEquiv E f` and `ĝ = 𝓕 g`. The free wave
`S(t) x` of `TauCeti.HomogeneousH1.wavePropagator` is diagonalized by the half-wave groups
`exp(∓itD)`, which the phases of the profiles undo: the profiles of `S(t) x` at time `t` are those
of `x` at time `0`. A curve in the energy space therefore **scatters**, in the sense that both of
its profiles converge in `L²`, exactly when it approaches a free wave in the energy norm, and the
asymptotic free wave is unique. This is the notion of scattering in `\dot H^1 × L²` used for
solutions of semilinear wave equations.

## Main declarations

* `TauCeti.waveProfile s t a b`: the profile of Fourier data `(a, b)`; it is linear in the pair
  (`TauCeti.waveProfile_zero`, `TauCeti.waveProfile_add`, `TauCeti.waveProfile_neg`,
  `TauCeti.waveProfile_sub`, `TauCeti.waveProfile_smul`), and on
  Fourier transforms it is a half-wave evolution (`TauCeti.waveProfile_fourier`).
* `TauCeti.HomogeneousH1.waveProfile_wavePropagator`,
  `TauCeti.HomogeneousH1.waveProfile_wavePropagator_self`: the profiles of a free wave are
  constant in time.
* `TauCeti.HomogeneousH1.exists_waveProfile_time_zero_eq`: every pair of `L²` profiles is
  attained at time `0` by energy data.
* `TauCeti.HomogeneousH1.norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq`: the two profiles
  of energy data `x` have combined squared norm `2 ‖x‖²`.
* `TauCeti.HomogeneousH1.ScattersInEnergySpace l x`: the curve `x` in `\dot H^1 × L²` scatters
  along the filter `l`, for instance `atTop`.
* `TauCeti.HomogeneousH1.scattersInEnergySpace_iff_exists_tendsto_sub_wavePropagator`: `x`
  scatters along `l` if and only if `x(t) - S(t) w → 0` along `l` for some energy data `w`, which
  is unique (`TauCeti.HomogeneousH1.eq_of_tendsto_sub_wavePropagator`) and whose profiles at time
  `0` are the limits of those of `x(t)`
  (`TauCeti.HomogeneousH1.tendsto_waveProfile_of_tendsto_sub_wavePropagator`).

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, equations (3.12)–(3.14).
* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical focusing non-linear wave equation*, Acta Math. 201 (2008), 147–212, for
  scattering in `\dot H^1 × L²` as convergence to a free wave.
-/

public section

noncomputable section

open scoped FourierTransform SchwartzMap LineDeriv
open MeasureTheory FourierTransform Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Fourier profile with phase parameter `s` for weighted displacement `a = D f̂` and
Fourier-transformed velocity `b = ĝ` in `L²`. The two wave profiles use `s = 1` and `s = -1`. -/
def waveProfile (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  𝓕 (halfWavePropagator ℂ (s * t) (𝓕⁻ (a + ((s : ℂ) * Complex.I) • b)))

/-- The wave profile is the Fourier conjugate of the half-wave propagator applied to the
signed combination of the Fourier data. -/
theorem waveProfile_def (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t a b = 𝓕 (halfWavePropagator ℂ (s * t) (𝓕⁻ (a + ((s : ℂ) * Complex.I) • b))) :=
  (rfl)

/-- At time zero, the profile is the signed combination of the Fourier data. -/
@[simp]
theorem waveProfile_time_zero (s : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s 0 a b = a + ((s : ℂ) * Complex.I) • b := by
  -- The phase is the identity at time zero, leaving only Fourier inversion.
  rw [waveProfile_def, mul_zero, halfWavePropagator_def, phasePropagator_zero,
    ContinuousLinearMap.id_apply, fourier_fourierInv_eq]

/-- The profile is represented by its pointwise Fourier formula almost everywhere. -/
theorem coeFn_waveProfile (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t a b =ᵐ[volume] fun ξ ↦
      phaseSymbol sqrtNegLaplacianSymbol (s * t) ξ * (a ξ + (s : ℂ) * Complex.I * b ξ) := by
  rw [waveProfile_def]
  set c := (s : ℂ) * Complex.I
  have hp := coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol (s * t) (𝓕⁻ (a + c • b))
  rw [fourier_fourierInv_eq] at hp
  filter_upwards [hp, Lp.coeFn_add a (c • b), Lp.coeFn_smul c b] with ξ hphase hadd hsmul
  simp only [hphase, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]

/-- For Schwartz data, the profile weights the displacement Fourier transform by
`sqrtNegLaplacianSymbol` and combines it with the velocity Fourier transform. -/
theorem coeFn_waveProfile_schwartz (s t : ℝ) (f g : 𝓢(E, ℂ)) :
    waveProfile s t (SchwartzMap.sqrtNegLaplacianFourierToLp f) ((𝓕 g).toLp 2) =ᵐ[volume] fun ξ ↦
      phaseSymbol sqrtNegLaplacianSymbol (s * t) ξ *
        ((sqrtNegLaplacianSymbol ξ : ℂ) * 𝓕 f ξ + (s : ℂ) * Complex.I * 𝓕 g ξ) := by
  filter_upwards [coeFn_waveProfile s t (SchwartzMap.sqrtNegLaplacianFourierToLp f) ((𝓕 g).toLp 2),
    f.coeFn_sqrtNegLaplacianFourierToLp, (𝓕 g).coeFn_toLp two_ne_zero volume] with ξ hp hf hg
  rw [hp, hf, hg, Complex.real_smul]

/-- The half-wave phase preserves the norm of the signed combination of the Fourier data. -/
@[simp]
theorem norm_waveProfile (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    ‖waveProfile s t a b‖ = ‖a + ((s : ℂ) * Complex.I) • b‖ := by
  rw [waveProfile_def, Lp.norm_fourier_eq (E := E), norm_phasePropagator_apply,
    ← Lp.norm_fourier_eq (𝓕⁻ (a + ((s : ℂ) * Complex.I) • b)), fourier_fourierInv_eq]

/-- The two wave profiles have combined squared norm twice the squared energy-data norm. -/
theorem norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq
    (t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    ‖waveProfile 1 t a b‖ ^ 2 + ‖waveProfile (-1) t a b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hI : ‖Complex.I • b‖ = ‖b‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  simp only [norm_waveProfile, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul,
    neg_smul, ← sub_eq_add_neg, parallelogram_law_with_norm ℂ, hI]

/-- For Schwartz displacement and velocity, the combined squared profile norm is twice the sum
of the squared gradient norm (summed over an orthonormal basis) and squared velocity norm. -/
theorem norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq_schwartz
    {ι : Type*} [Fintype ι] (f g : 𝓢(E, ℂ)) (e : OrthonormalBasis ι ℝ E) (t : ℝ) :
    ‖waveProfile 1 t (SchwartzMap.sqrtNegLaplacianFourierToLp f) ((𝓕 g).toLp 2)‖ ^ 2 +
    ‖waveProfile (-1) t (SchwartzMap.sqrtNegLaplacianFourierToLp f) ((𝓕 g).toLp 2)‖ ^ 2 =
      2 * ((∑ i, ‖(∂_{e i} f).toLp 2‖ ^ 2) + ‖g.toLp 2‖ ^ 2) := by
  rw [norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq, SchwartzMap.norm_fourier_toL2_eq,
    f.norm_sqrtNegLaplacianFourierToLp_sq e]

/-! ### Linearity -/

/-- The wave profile is additive in the pair of Fourier data. -/
@[simp]
theorem waveProfile_add (s t : ℝ) (a b a' b' : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t (a + a') (b + b') = waveProfile s t a b + waveProfile s t a' b' := by
  simp only [waveProfile_def, smul_add, add_add_add_comm, FourierTransform.fourierInv_add, map_add,
    FourierTransform.fourier_add]

/-- The wave profile commutes with subtraction of the pairs of Fourier data. -/
@[simp]
theorem waveProfile_sub (s t : ℝ) (a b a' b' : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t (a - a') (b - b') = waveProfile s t a b - waveProfile s t a' b' := by
  simp only [waveProfile_def, smul_sub, sub_add_sub_comm, FourierTransform.fourierInv_sub, map_sub,
    FourierTransform.fourier_sub]

/-- The wave profile of the zero pair of Fourier data is zero. -/
@[simp]
theorem waveProfile_zero (s t : ℝ) : waveProfile s t (0 : Lp ℂ 2 (volume : Measure E)) 0 = 0 := by
  simp only [waveProfile_def, smul_zero, add_zero, FourierTransform.fourierInv_zero, map_zero,
    FourierTransform.fourier_zero]

/-- The wave profile commutes with negation of the pair of Fourier data. -/
@[simp]
theorem waveProfile_neg (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t (-a) (-b) = -waveProfile s t a b := by
  simp only [waveProfile_def, smul_neg, ← neg_add, FourierTransform.fourierInv_neg, map_neg,
    FourierTransform.fourier_neg]

/-- The wave profile is complex homogeneous in the pair of Fourier data. -/
@[simp]
theorem waveProfile_smul (s t : ℝ) (c : ℂ) (a b : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t (c • a) (c • b) = c • waveProfile s t a b := by
  simp only [waveProfile_def, smul_comm _ c b, ← smul_add, FourierTransform.fourierInv_smul,
    map_smul, FourierTransform.fourier_smul]

/-- On Fourier-transformed data `(𝓕 f, 𝓕 g)` the wave profile is the Fourier transform of the
half-wave evolution `exp(istD) (f + i s g)`. -/
theorem waveProfile_fourier (s t : ℝ) (f g : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t (𝓕 f) (𝓕 g) =
      𝓕 (halfWavePropagator ℂ (s * t) (f + ((s : ℂ) * Complex.I) • g)) := by
  rw [waveProfile_def, ← FourierTransform.fourier_smul, ← FourierTransform.fourier_add,
    fourierInv_fourier_eq]

/-! ### Profiles of energy data and scattering -/

namespace HomogeneousH1

variable [Nontrivial E]

/-- **The profiles along a free wave.** For `s = ±1`, the profile at time `t` of the free wave
`S(τ) x` with data `x ∈ \dot H^1 × L²` is the profile of `x` at time `t - τ`. -/
@[simp]
theorem waveProfile_wavePropagator {s : ℝ} (hs : s = 1 ∨ s = -1) (t τ : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    waveProfile s t (sqrtNegLaplacianFourierEquiv E (wavePropagator τ x).fst)
        (𝓕 (wavePropagator τ x).snd) =
      waveProfile s (t - τ) (sqrtNegLaplacianFourierEquiv E x.fst) (𝓕 x.snd) := by
  simp only [← fourier_invSqrtNegLaplacian_symm, waveProfile_fourier]
  rcases hs with rfl | rfl
  · simp only [Complex.ofReal_one, one_mul, ← halfWavePropagator_add_apply, ← sub_eq_add_neg,
      invSqrtNegLaplacian_symm_fst_add_I_smul_snd_wavePropagator]
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_smul,
      ← sub_eq_add_neg, invSqrtNegLaplacian_symm_fst_sub_I_smul_snd_wavePropagator,
      ← halfWavePropagator_add_apply]
    congr 3
    ring

/-- **The profiles of a free wave are constant in time.** For `s = ±1`, the profile at time `t`
of the free wave `S(t) x` is the profile of its data `x` at time `0`, which is
`2π ‖ξ‖ 𝓕 f + i s 𝓕 g` for `x = (f, g)` (`TauCeti.waveProfile_time_zero`). -/
theorem waveProfile_wavePropagator_self {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    waveProfile s t (sqrtNegLaplacianFourierEquiv E (wavePropagator t x).fst)
        (𝓕 (wavePropagator t x).snd) =
      waveProfile s 0 (sqrtNegLaplacianFourierEquiv E x.fst) (𝓕 x.snd) := by
  rw [waveProfile_wavePropagator hs, sub_self]

/-- The two wave profiles of energy data `x ∈ \dot H^1 × L²` have combined squared norm twice
the squared energy norm `‖x‖² = ‖∇f‖₂² + ‖g‖₂²`. -/
theorem norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    ‖waveProfile 1 t (sqrtNegLaplacianFourierEquiv E x.fst) (𝓕 x.snd)‖ ^ 2 +
      ‖waveProfile (-1) t (sqrtNegLaplacianFourierEquiv E x.fst) (𝓕 x.snd)‖ ^ 2 =
        2 * ‖x‖ ^ 2 := by
  rw [TauCeti.norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq,
    LinearIsometryEquiv.norm_map, Lp.norm_fourier_eq, WithLp.prod_norm_sq_eq_of_L2]

/-- The profile of the difference of two energy data is the difference of their profiles. -/
private theorem waveProfile_sub_energy (s t : ℝ)
    (x y : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    waveProfile s t (sqrtNegLaplacianFourierEquiv E (x - y).fst) (𝓕 (x - y).snd) =
      waveProfile s t (sqrtNegLaplacianFourierEquiv E x.fst) (𝓕 x.snd) -
        waveProfile s t (sqrtNegLaplacianFourierEquiv E y.fst) (𝓕 y.snd) := by
  rw [WithLp.sub_fst, WithLp.sub_snd, map_sub, fourier_sub, waveProfile_sub]

/-- Each wave profile of energy data is bounded by twice the energy norm. -/
private theorem norm_waveProfile_le {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    ‖waveProfile s t (sqrtNegLaplacianFourierEquiv E x.fst) (𝓕 x.snd)‖ ≤ 2 * ‖x‖ := by
  have h := norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq t x
  rcases hs with rfl | rfl <;>
    nlinarith [norm_nonneg x, norm_nonneg (waveProfile 1 t (sqrtNegLaplacianFourierEquiv E x.fst)
      (𝓕 x.snd)), norm_nonneg (waveProfile (-1) t (sqrtNegLaplacianFourierEquiv E x.fst)
      (𝓕 x.snd))]

/-- The energy norm is bounded by the sum of the norms of the two wave profiles. -/
private theorem norm_le_norm_waveProfile_add_norm_waveProfile (t : ℝ)
    (x : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    ‖x‖ ≤ ‖waveProfile 1 t (sqrtNegLaplacianFourierEquiv E x.fst) (𝓕 x.snd)‖ +
      ‖waveProfile (-1) t (sqrtNegLaplacianFourierEquiv E x.fst) (𝓕 x.snd)‖ := by
  have h := norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq t x
  nlinarith [norm_nonneg x, norm_nonneg (waveProfile 1 t (sqrtNegLaplacianFourierEquiv E x.fst)
    (𝓕 x.snd)), norm_nonneg (waveProfile (-1) t (sqrtNegLaplacianFourierEquiv E x.fst)
    (𝓕 x.snd))]

/-- A curve `x` in the energy space `\dot H^1 × L²` **scatters along** the filter `l` on time when
both of its wave profiles `exp(± 2π i t ‖ξ‖) (2π ‖ξ‖ 𝓕 f(t) ± i 𝓕 g(t))`, for `x t = (f(t), g(t))`,
converge in `L²` along `l`. Scattering as `t → ∞` is the case `l = atTop`, and as `t → -∞` the
case `l = atBot`. Since the profiles of a free wave are constant
(`TauCeti.HomogeneousH1.waveProfile_wavePropagator_self`), `x` scatters exactly when it approaches
a free wave in the energy norm
(`TauCeti.HomogeneousH1.scattersInEnergySpace_iff_exists_tendsto_sub_wavePropagator`). -/
def ScattersInEnergySpace (l : Filter ℝ)
    (x : ℝ → WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) : Prop :=
  ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ φ : Lp ℂ 2 (volume : Measure E),
    Tendsto (fun t ↦ waveProfile s t (sqrtNegLaplacianFourierEquiv E (x t).fst) (𝓕 (x t).snd)) l
      (𝓝 φ)

/-- The defining property of `TauCeti.HomogeneousH1.ScattersInEnergySpace`: both wave profiles
converge in `L²` along `l`. -/
theorem scattersInEnergySpace_def (l : Filter ℝ)
    (x : ℝ → WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    ScattersInEnergySpace l x ↔ ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ φ : Lp ℂ 2 (volume : Measure E),
      Tendsto (fun t ↦ waveProfile s t (sqrtNegLaplacianFourierEquiv E (x t).fst) (𝓕 (x t).snd))
        l (𝓝 φ) :=
  Iff.rfl

variable {l : Filter ℝ} {x : ℝ → WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))}
  {w w' : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))}

/-- If `x(t)` approaches the free wave `S(t) w` in the energy norm along `l`, then each wave
profile of `x(t)` converges along `l` to the corresponding profile of `w` at time `0`. -/
theorem tendsto_waveProfile_of_tendsto_sub_wavePropagator {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : Tendsto (fun t ↦ x t - wavePropagator t w) l (𝓝 0)) :
    Tendsto (fun t ↦ waveProfile s t (sqrtNegLaplacianFourierEquiv E (x t).fst) (𝓕 (x t).snd)) l
      (𝓝 (waveProfile s 0 (sqrtNegLaplacianFourierEquiv E w.fst) (𝓕 w.snd))) := by
  -- The profile of `x(t)` is that of `x(t) - S(t) w`, which tends to `0`, plus that of `w`.
  have hd : Tendsto (fun t ↦ waveProfile s t (sqrtNegLaplacianFourierEquiv E
      (x t - wavePropagator t w).fst) (𝓕 (x t - wavePropagator t w).snd)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ norm_waveProfile_le hs t _) ?_
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 h).const_mul 2
  simp only [waveProfile_sub_energy, waveProfile_wavePropagator_self hs] at hd
  simpa only [sub_add_cancel, zero_add] using
    hd.add_const (waveProfile s 0 (sqrtNegLaplacianFourierEquiv E w.fst) (𝓕 w.snd))

/-- **Every pair of `L²` profiles is attained.** There are energy data `w = (f, g)` with
prescribed wave profiles `φ` (for `s = 1`) and `φ'` (for `s = -1`) at time `0`, namely
`2π ‖ξ‖ 𝓕 f = (φ + φ') / 2` and `𝓕 g = i (φ' - φ) / 2`. With
`TauCeti.HomogeneousH1.waveProfile_wavePropagator` this gives the free wave `S(t) w` with
prescribed constant profiles. -/
theorem exists_waveProfile_time_zero_eq (φ φ' : Lp ℂ 2 (volume : Measure E)) :
    ∃ w : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E)),
      waveProfile 1 0 (sqrtNegLaplacianFourierEquiv E w.fst) (𝓕 w.snd) = φ ∧
        waveProfile (-1) 0 (sqrtNegLaplacianFourierEquiv E w.fst) (𝓕 w.snd) = φ' := by
  have hI : Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = -2⁻¹ := by
    rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
  refine ⟨WithLp.toLp 2 ((sqrtNegLaplacianFourierEquiv E).symm ((2 : ℂ)⁻¹ • (φ + φ')),
    𝓕⁻ (((2 : ℂ)⁻¹ * Complex.I) • (φ' - φ))), ?_, ?_⟩ <;>
  · simp only [waveProfile_time_zero, WithLp.toLp_fst, WithLp.toLp_snd,
      LinearIsometryEquiv.apply_symm_apply, fourier_fourierInv_eq, smul_smul, Complex.ofReal_one,
      Complex.ofReal_neg, one_mul, neg_mul, hI, neg_neg]
    module

/-- **Scattering is convergence to a free wave.** A curve `x` in `\dot H^1 × L²` scatters along
`l` exactly when there are energy data `w` with `‖x(t) - S(t) w‖ → 0` along `l`, where `S(t)` is
the free wave propagator. -/
theorem scattersInEnergySpace_iff_exists_tendsto_sub_wavePropagator :
    ScattersInEnergySpace l x ↔ ∃ w, Tendsto (fun t ↦ x t - wavePropagator t w) l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨w, h⟩ s hs ↦ ⟨_, tendsto_waveProfile_of_tendsto_sub_wavePropagator hs h⟩⟩
  obtain ⟨φ, hφ⟩ := h 1 (.inl rfl)
  obtain ⟨φ', hφ'⟩ := h (-1) (.inr rfl)
  obtain ⟨w, hw, hw'⟩ := exists_waveProfile_time_zero_eq φ φ'
  refine ⟨w, tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_le_norm_waveProfile_add_norm_waveProfile t _)
      ?_⟩
  -- The profiles of `x(t) - S(t) w` are those of `x(t)` minus the limits `φ` and `φ'`.
  simp only [waveProfile_sub_energy, waveProfile_wavePropagator_self (.inl rfl),
    waveProfile_wavePropagator_self (.inr rfl), hw, hw']
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hφ).add
    (tendsto_iff_norm_sub_tendsto_zero.1 hφ'))

/-- **Free waves scatter**: the free wave `S(t) w` scatters along every filter. -/
theorem scattersInEnergySpace_wavePropagator (l : Filter ℝ)
    (w : WithLp 2 (HomogeneousH1 E × Lp ℂ 2 (volume : Measure E))) :
    ScattersInEnergySpace l fun t ↦ wavePropagator t w :=
  scattersInEnergySpace_iff_exists_tendsto_sub_wavePropagator.2
    ⟨w, by simpa using tendsto_const_nhds⟩

/-- **Uniqueness of the asymptotic free wave.** If `x(t)` approaches both `S(t) w` and
`S(t) w'` in the energy norm along a nontrivial filter, then `w = w'`. -/
theorem eq_of_tendsto_sub_wavePropagator [l.NeBot]
    (hx : Tendsto (fun t ↦ x t - wavePropagator t w) l (𝓝 0))
    (hy : Tendsto (fun t ↦ x t - wavePropagator t w') l (𝓝 0)) : w = w' := by
  -- `S(t) (w - w')` tends to `0`, while its norm is the constant `‖w - w'‖`.
  have h := (hy.sub hx).norm
  simp only [sub_sub_sub_cancel_left, ← map_sub, norm_wavePropagator_apply, sub_zero,
    norm_zero] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_const_nhds_iff.1 h))

end HomogeneousH1

end TauCeti
