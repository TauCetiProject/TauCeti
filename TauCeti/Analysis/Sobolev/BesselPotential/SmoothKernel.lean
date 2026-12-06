/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.LpSpace.Modulation
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Operators gaining every Sobolev order have smooth kernels

Let `E` be a finite-dimensional real inner product space and `T` a linear operator on the complex
Schwartz functions on `E` that gains every Sobolev order: for every real `s` there is a constant
`C` with

`‖T u‖_{H^s} ≤ C ‖u‖_{H^{-s}}`.

Then `T` is the integral operator of a smooth kernel: there is a `C^∞` function `K` on `E × E` with
`T u (x) = ∫ K(x, y) u(y) dy` for every Schwartz function `u` and every `x`
(`LinearMap.exists_contDiff_apply_eq_integral_of_forall_norm_le`). This is the regularity half of
the description of the operators of order `-∞`: an operator that maps `H^{-s}` to `H^s` for every
`s` has a smooth Schwartz kernel. It is how one shows that an operator known only through Sobolev
estimates, such as the difference between a spectral power of an elliptic operator and the
quantization of an asymptotic expansion of its symbol, is smoothing.

## The argument

Fix `s > dim E / 2` and write `⟨ζ⟩ = (1 + ‖ζ‖²) ^ (1/2)`. The `L²` function
`m_y(ζ) = 𝐞 (-⟪ζ, y⟫) ⟨ζ⟩ ^ (-s)` is the weighted Fourier transform `⟨ζ⟩ ^ (-s) 𝓕 δ_y` of the point
mass at `y`, an element of `H^{-s}`. Through the Fourier transform, which carries `H^r`
isometrically onto `L²` with the weight `⟨ζ⟩ ^ r`, the estimate makes `T` a bounded operator `A`
on `L²` with
`A (⟨ζ⟩ ^ (-s) 𝓕 u) = ⟨ζ⟩ ^ s 𝓕 (T u)`. Two identities follow from Fourier inversion: for a
Schwartz function `φ`, `φ x = ⟪m_x, ⟨ζ⟩ ^ s 𝓕 φ⟫`, and `⟨ζ⟩ ^ (-s) 𝓕 u` is the Bochner integral
`∫ u(y) m_y dy` in `L²`. Hence

`T u (x) = ⟪m_x, A (∫ u(y) m_y dy)⟫ = ∫ ⟪m_x, A m_y⟫ u(y) dy`,

and `K(x, y) = ⟪m_x, A m_y⟫` is the kernel. The family `y ↦ m_y` is `C^j` in `L²` as soon as
`2 (s - j) > dim E`, because `ζ ↦ ‖ζ‖ ^ k ⟨ζ⟩ ^ (-s)` is square integrable for `k ≤ j`
(`MeasureTheory.Lp.contDiff_of_ae_eq_fourierChar_inner_smul`), so `K` is `C^j`. The kernels
obtained from the different orders `s` induce the same operator, hence agree
(`IsOpen.eqOn_of_integral_clm_apply_eq`), and the kernel is `C^∞`.

## Main results

* `LinearMap.exists_contDiff_apply_eq_integral_of_forall_norm_le`: an operator on Schwartz functions
  that gains every Sobolev order is the integral operator of a smooth kernel.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, §5.2
  (operators with smooth kernels).
* M. E. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §2
  (operators of order `-∞`).
-/

public section

open MeasureTheory Real FourierTransform
open scoped ContDiff SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace LinearMap

/-! ### The point masses in `H^{-s}`, on the Fourier side -/

/-- The weight `⟨ζ⟩ ^ (-s) = (1 + ‖ζ‖²) ^ (-s / 2)`, with complex values. -/
private noncomputable def weight (s : ℝ) (ζ : E) : ℂ := (((1 + ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_weight (s : ℝ) : Continuous (weight s : E → ℂ) :=
  Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun ζ : E ↦ 1 + ‖ζ‖ ^ 2).rpow_const
    fun ζ ↦ Or.inl (by positivity))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The complex-valued function `ζ ↦ (1 + ‖ζ‖²) ^ r` has temperate growth. -/
private theorem hasTemperateGrowth_ofReal_one_add_norm_sq_rpow (r : ℝ) :
    (fun ζ : E ↦ (((1 + ‖ζ‖ ^ 2) ^ r : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow E _)

/-- The moments `‖ζ‖ ^ k ⟨ζ⟩ ^ (-s)` of the weight are square integrable for `2 (s - k) > dim E`. -/
private theorem memLp_weight_moment {s : ℝ} {k : ℕ}
    (hk : (Module.finrank ℝ E : ℝ) < 2 * (s - k)) :
    MemLp (fun ζ : E ↦ ‖ζ‖ ^ k • weight s ζ) 2 volume := by
  have h := TauCeti.memLp_two_one_add_norm_sq_rpow_smul_of_norm_le (volume : Measure E)
    (f := fun ζ : E ↦ ((‖ζ‖ ^ k : ℝ) : ℂ)) (C := 1) (k := k) (s := -s)
    (Complex.continuous_ofReal.comp (continuous_norm.pow k)).aestronglyMeasurable
    (.of_forall fun ζ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg ζ) (by linarith) k) (by linarith)
  refine h.congr_norm ((continuous_norm.pow k).smul (continuous_weight s)).aestronglyMeasurable
    (.of_forall fun ζ ↦ ?_)
  simp [weight, mul_comm]

/-- The weight `⟨ζ⟩ ^ (-s)` is square integrable for `2 s > dim E`. -/
private theorem memLp_weight {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    MemLp (weight s : E → ℂ) 2 volume := by
  simpa using memLp_weight_moment (k := 0) (by simpa using hs)

/-- The element `ζ ↦ 𝐞 ⟪ζ, y⟫ ⟨ζ⟩ ^ (-s)` of `L²`; for `y = -x` it is the weighted Fourier
transform of the point mass at `x`. -/
private noncomputable def planeWave {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (y : E) :
    Lp ℂ 2 (volume : Measure E) :=
  ((memLp_weight hs).fourierChar_inner_smul y).toLp _

private theorem planeWave_ae {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (y : E) :
    planeWave hs y =ᵐ[volume] fun ζ ↦ (𝐞 ⟪ζ, y⟫ : ℂ) • weight s ζ :=
  MemLp.coeFn_toLp _

/-- The family `planeWave` is `C^j` for `2 (s - j) > dim E`. -/
private theorem contDiff_planeWave {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) {j : ℕ}
    (hj : (Module.finrank ℝ E : ℝ) < 2 * (s - j)) : ContDiff ℝ j (planeWave hs) :=
  Lp.contDiff_of_ae_eq_fourierChar_inner_smul
    (fun k hk ↦ memLp_weight_moment (by have : (k : ℝ) ≤ j := mod_cast hk; linarith))
    (planeWave_ae hs)

private theorem norm_planeWave {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (y : E) :
    ‖planeWave hs y‖ = ‖(memLp_weight hs).toLp _‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [planeWave_ae hs y, (memLp_weight hs).coeFn_toLp] with ζ h1 h2
  rw [h1, h2, norm_smul, Circle.norm_coe, one_mul]

/-- **Point evaluation on the Fourier side.** A Schwartz function `φ` takes at `x` the value
`⟪m_x, ⟨ζ⟩ ^ s 𝓕 φ⟫`, by Fourier inversion. -/
private theorem apply_eq_inner {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (φ : 𝓢(E, ℂ))
    (x : E) :
    φ x = ⟪planeWave hs (-x), 𝓕 (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ).toLp⟫_ℂ := by
  rw [SchwartzMap.fourier_toLp_toBesselPotentialSpaceCLM, MeasureTheory.L2.inner_def]
  have hφ := φ.continuous.fourierInv_fourier_eq φ.integrable (𝓕 φ).integrable
  conv_lhs => rw [← hφ]
  rw [Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [planeWave_ae hs (-x), SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 φ)) 2 volume] with ζ h1 h2
  rw [h1, h2,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _)]
  have hc : (starRingEnd ℂ) (𝐞 ⟪ζ, -x⟫ : ℂ) = 𝐞 ⟪ζ, x⟫ := by
    rw [inner_neg_right, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
  have hw : (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (((1 + ‖ζ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_comm, TauCeti.one_add_norm_sq_rpow_neg_mul_rpow,
      Complex.ofReal_one]
  simp only [RCLike.inner_apply, smul_eq_mul, map_mul, hc, weight, Complex.conj_ofReal,
    Circle.smul_def, SchwartzMap.fourier_coe]
  linear_combination (-(𝓕 (⇑φ) ζ * (𝐞 ⟪ζ, x⟫ : ℂ))) * hw

private theorem continuous_planeWave {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    Continuous (planeWave hs : E → Lp ℂ 2 (volume : Measure E)) :=
  (contDiff_planeWave hs (j := 0) (by simpa using hs)).continuous

private theorem integrable_smul_planeWave {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : 𝓢(E, ℂ)) : Integrable (fun y ↦ u y • planeWave hs (-y)) volume := by
  refine Integrable.smul_of_top_left u.integrable (memLp_top_of_bound
    ((continuous_planeWave hs).comp continuous_neg).aestronglyMeasurable
    ‖(memLp_weight hs).toLp _‖ (.of_forall fun y ↦ (norm_planeWave hs (-y)).le))

/-- **A Schwartz function as a superposition of point masses.** The weighted Fourier transform
`⟨ζ⟩ ^ (-s) 𝓕 u` of a Schwartz function `u` is the Bochner integral `∫ u(y) m_y dy` in `L²`. -/
private theorem fourier_toLp_eq_integral {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : 𝓢(E, ℂ)) :
    𝓕 (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 u).toLp = ∫ y, u y • planeWave hs (-y) := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [← integral_inner (integrable_smul_planeWave hs u) g,
    SchwartzMap.fourier_toLp_toBesselPotentialSpaceCLM, L2.inner_def]
  -- Both sides are integrals of `conj (g ζ) * w(ζ) * 𝐞(-⟪y, ζ⟫) * u(y)`, in two orders.
  set G : E → E → ℂ := fun y ζ ↦ u y * ((starRingEnd ℂ) (g ζ) * ((𝐞 ⟪ζ, -y⟫ : ℂ) * weight s ζ))
    with hG
  have hgw : Integrable (fun ζ ↦ (starRingEnd ℂ) (g ζ) * weight s ζ) volume :=
    ((Lp.memLp g).star.integrable_mul (memLp_weight hs) : _)
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (u.integrable.mul_prod hgw).mono ?_ (.of_forall fun p ↦ ?_)
    · exact u.continuous.aestronglyMeasurable.comp_fst.mul
        ((Complex.continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable g)).comp_snd.mul
          ((continuous_subtypeVal.comp (continuous_fourierChar.comp
            (continuous_snd.inner continuous_fst.neg))).mul
            ((continuous_weight s).comp continuous_snd)).aestronglyMeasurable)
    · rcases p with ⟨y, ζ⟩
      simp [hG]
  have hR : ∀ y, ⟪g, u y • planeWave hs (-y)⟫_ℂ = ∫ ζ, G y ζ := fun y ↦ by
    rw [inner_smul_right, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [planeWave_ae hs (-y)] with ζ h
    rw [h, hG, RCLike.inner_apply, smul_eq_mul]
    beta_reduce
    ring
  simp_rw [hR]
  rw [integral_integral_swap hint]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) (𝓕 u)) 2 volume] with ζ h
  rw [h, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _),
    RCLike.inner_apply, SchwartzMap.fourier_coe,
    Real.fourier_eq, smul_eq_mul, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [hG, weight, Circle.smul_def, smul_eq_mul, inner_neg_right, real_inner_comm y ζ]
  ring

/-- The map `u ↦ ⟨ζ⟩ ^ s 𝓕 u`, an isometry from the `H^s` norm to `L²`. -/
private noncomputable def fourierBessel (s : ℝ) : 𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toLinearMap ∘ₗ
    (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).toLinearIsometry.toLinearMap ∘ₗ
      (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap

private theorem fourierBessel_apply (s : ℝ) (u : 𝓢(E, ℂ)) :
    fourierBessel s u = 𝓕 (SchwartzMap.toBesselPotentialSpaceCLM s 2 u).toLp := by
  simp only [fourierBessel, LinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ContinuousLinearMap.coe_coe, BesselPotentialSpace.toLpₗᵢ_apply, Lp.fourierTransformₗᵢ_apply]

private theorem norm_fourierBessel (s : ℝ) (u : 𝓢(E, ℂ)) :
    ‖fourierBessel s u‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  rw [fourierBessel_apply, Lp.norm_fourier_eq, BesselPotentialSpace.norm_toLp_eq]

private theorem denseRange_fourierBessel (s : ℝ) :
    DenseRange (fourierBessel s : 𝓢(E, ℂ) → _) := by
  have hg := ((Lp.fourierTransformₗᵢ E ℂ).surjective.comp
    (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).surjective).denseRange
  exact hg.comp (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s ENNReal.ofNat_ne_top)
    ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).continuous)

/-! ### The kernel -/

/-- **A kernel of finite regularity.** If `T` maps `H^{-s}` to `H^s` for one `s > dim E / 2`, then
`T` is the integral operator of the `C^j` kernel `K(x, y) = ⟪m_x, A m_y⟫` for every `j` with
`2 (s - j) > dim E`. -/
private theorem exists_kernel (T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ)) {s C : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (hC : ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (T u)‖ ≤
      C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 u‖) {j : ℕ}
    (hj : (Module.finrank ℝ E : ℝ) < 2 * (s - j)) :
    ∃ K : E × E → ℂ, ContDiff ℝ j K ∧ ∀ u x, T u x = ∫ y, K (x, y) * u y := by
  -- The estimate makes `T`, read on the Fourier side, a bounded operator `A` on `L²`.
  set A := (fourierBessel s ∘ₗ T).extendOfNorm (fourierBessel (-s))
  have hAe (u : 𝓢(E, ℂ)) : A (fourierBessel (-s) u) = fourierBessel s (T u) :=
    LinearMap.extendOfNorm_eq (denseRange_fourierBessel (-s))
      ⟨C, fun u ↦ by simpa only [LinearMap.comp_apply, norm_fourierBessel] using hC u⟩ u
  have hpw := contDiff_planeWave hs hj
  refine ⟨fun p ↦ ⟪planeWave hs (-p.1), A (planeWave hs (-p.2))⟫_ℂ,
    (hpw.comp contDiff_fst.neg).inner ℂ ((A.restrictScalars ℝ).contDiff.comp
      (hpw.comp contDiff_snd.neg)), fun u x ↦ ?_⟩
  rw [apply_eq_inner hs (T u) x, ← fourierBessel_apply, ← hAe, fourierBessel_apply,
    fourier_toLp_eq_integral hs u]
  have h := ((innerSL ℂ (planeWave hs (-x))).comp A).integral_comp_comm
    (integrable_smul_planeWave hs u)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul] at h
  rw [← h]
  exact integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)

/-- **Operators gaining every Sobolev order have smooth kernels.** Let `T` be a linear operator on
the complex Schwartz functions on a finite-dimensional real inner product space `E` such that for
every real `s` there is a constant `C` with `‖T u‖_{H^s} ≤ C ‖u‖_{H^{-s}}`. Then there is a `C^∞`
function `K` on `E × E` with `T u (x) = ∫ K(x, y) u(y) dy` for every Schwartz function `u` and every
`x`. -/
theorem exists_contDiff_apply_eq_integral_of_forall_norm_le (T : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ))
    (hT : ∀ s : ℝ, ∃ C, ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (T u)‖ ≤
      C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 u‖) :
    ∃ K : E × E → ℂ, ContDiff ℝ ∞ K ∧ ∀ u x, T u x = ∫ y, K (x, y) * u y := by
  -- For every `j`, a `C^j` kernel comes from the estimate of order `s = dim E / 2 + j + 1`.
  have key (j : ℕ) : ∃ K : E × E → ℂ, ContDiff ℝ j K ∧ ∀ u x, T u x = ∫ y, K (x, y) * u y := by
    obtain ⟨C, hC⟩ := hT (Module.finrank ℝ E / 2 + j + 1)
    exact exists_kernel T (by linarith [Nat.cast_nonneg (α := ℝ) j]) hC (by linarith)
  choose K hK hKT using key
  refine ⟨K 0, contDiff_infty.2 fun j ↦ ?_, hKT 0⟩
  -- The kernels induce the same operator, so they agree.
  suffices K j = K 0 from this ▸ hK j
  funext ⟨x, y⟩
  have hc (i : ℕ) : Continuous fun y ↦ ContinuousLinearMap.mul ℂ ℂ (K i (x, y)) :=
    (ContinuousLinearMap.mul ℂ ℂ).continuous.comp
      ((hK i).continuous.comp (continuous_const.prodMk continuous_id))
  have h := isOpen_univ.eqOn_of_integral_clm_apply_eq (μ := volume) (hc j).continuousOn
    (hc 0).continuousOn ?_ (Set.mem_univ y)
  · simpa using congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) h
  · intro u _ _
    simp only [ContinuousLinearMap.mul_apply']
    rw [← hKT j u x, ← hKT 0 u x]

end LinearMap
