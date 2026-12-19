/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ContinuousApproximation
public import TauCeti.MeasureTheory.Integral.ContinuousMap
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

/-!
# The Riesz representation of the dual of `C(X, 𝕜)`

Let `X` be a compact Hausdorff space with its Borel σ-algebra and let `𝕜` be `ℝ` or `ℂ`. Every
continuous linear functional `φ` on `C(X, 𝕜)` is integration against a unique scalar measure `μ`
of regular variation, `φ f = ∫ f dμ`, and `‖φ‖ = |μ|(X)`. In other words, the integration map
`M(X) → C(X, 𝕜)*` from the scalar measures of regular variation normed by total variation
(`MeasureTheory.VectorMeasure.regularSubmodule`) is an isometric isomorphism. In particular `M(X)`
is a Banach space.

## The argument

The measure is built from the real and imaginary parts of `φ` on real-valued functions. A bounded
functional on `C(X, ℝ)` is order bounded, so by the signed Riesz–Markov–Kakutani theorem it is the
difference of the integrals against two finite regular measures. For the norm, the polar
decomposition `μ = h • |μ|` with `‖h‖ = 1` almost everywhere gives `|μ|(X) = ∫ conj h dμ`, and
`conj h` is approximated in `L¹(|μ|)` by continuous functions bounded by one.

## Main results

* `MeasureTheory.VectorMeasure.norm_integralContinuousMap`: the functional `f ↦ ∫ f dμ` has norm
  `|μ|(X)` when `|μ|` is weakly regular and `X` is compact and normal.
* `StrongDual.exists_unique_vectorMeasure_regular`: every `φ ∈ C(X, 𝕜)*` is
  `f ↦ ∫ f dμ` for a unique scalar measure `μ` of regular variation.
* `MeasureTheory.VectorMeasure.regularSubmodule.norm_toDual`: the integration map
  `M(X) → C(X, 𝕜)*` is isometric.
* `MeasureTheory.VectorMeasure.regularSubmodule.dualEquiv`: the linear isometric equivalence
  `M(X) ≃ₗᵢ[𝕜] C(X, 𝕜)*`.
* `MeasureTheory.VectorMeasure.regularSubmodule.instCompleteSpace`: `M(X)` is complete.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill (1987), Theorem 6.19.
* J. van Neerven, *Functional Analysis*, Cambridge University Press (2022), Theorem 4.2.
-/

public section

noncomputable section

open ContinuousLinearMap Set

namespace MeasureTheory.VectorMeasure

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [RCLike 𝕜]

/-! ### The norm of the integration functional -/

section Norm

variable [NormalSpace X]

/-- On a compact normal space, the functional `f ↦ ∫ f dμ` of a scalar measure `μ` with weakly
regular variation has norm `|μ|(X)`. -/
theorem norm_integralContinuousMap (μ : VectorMeasure X 𝕜) [μ.variation.WeaklyRegular] :
    ‖μ.integralContinuousMap‖ = μ.variation.real univ := by
  refine le_antisymm (norm_integralContinuousMap_le μ) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set ν := μ.variation
  set h := scalarRNDeriv μ ν
  have hh : Integrable h ν := integrable_scalarRNDeriv μ ν
  have hh1 : ∀ᵐ x ∂ν, ‖h x‖ = 1 := ae_norm_scalarRNDeriv_variation_eq_one μ
  -- `u` is the conjugate phase `conj h`, truncated to the closed unit ball off a null set.
  set u : X → 𝕜 := fun x ↦ TauCeti.radialRetraction 1 (starRingEnd 𝕜 (h x))
  have hu1 (x : X) : ‖u x‖ ≤ 1 :=
    (TauCeti.norm_radialRetraction zero_le_one _).trans_le (min_le_right _ _)
  have hum : AEStronglyMeasurable u ν :=
    ((TauCeti.lipschitzWith_radialRetraction zero_le_one).continuous.comp
      RCLike.continuous_conj).comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hui : Integrable u ν := .of_bound hum 1 (.of_forall hu1)
  obtain ⟨g, hg1, -, hgi, hgu⟩ := exists_continuous_norm_le_support_subset_integral_norm_sub_le
    hui hu1 isClosed_univ isOpen_univ subset_rfl (subset_univ _) hε
  -- Pairing with `h` turns `u` into `|h|² = 1` and `g` into `∫ g dμ`.
  have hu : ∫ x, u x * h x ∂ν = (ν.real univ : 𝕜) := by
    calc ∫ x, u x * h x ∂ν = ∫ _, (1 : 𝕜) ∂ν :=
          MeasureTheory.integral_congr_ae (hh1.mono fun x hx ↦ by
            simp only [u]
            rw [TauCeti.radialRetraction_of_norm_le (by rw [RCLike.norm_conj, hx]),
              RCLike.conj_mul, hx]
            simp)
      _ = (ν.real univ : 𝕜) := by
        rw [MeasureTheory.integral_const, RCLike.real_smul_eq_coe_mul, mul_one]
  have hg : ∫ x, g x * h x ∂ν = μ.integralContinuousMap g := by
    rw [integralContinuousMap_apply, ← integral_mul_withDensityᵥ hh,
      withDensityᵥ_scalarRNDeriv μ ν .rfl]
  have hgh : Integrable (fun x ↦ g x * h x) ν := hh.bdd_mul hgi.1 (.of_forall fun x ↦ hg1 x)
  have huh : Integrable (fun x ↦ u x * h x) ν := hh.bdd_mul hum (.of_forall hu1)
  have hdiff : ‖∫ x, u x * h x ∂ν - ∫ x, g x * h x ∂ν‖ ≤ ε := by
    rw [← MeasureTheory.integral_sub huh hgh]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono_ae (huh.sub hgh).norm (hui.sub hgi).norm
        (hh1.mono fun x hx ↦ ?_)).trans hgu)
    simp [← sub_mul, hx]
  have hgnorm : ‖g‖ ≤ 1 := (ContinuousMap.norm_le g zero_le_one).2 hg1
  calc ν.real univ = ‖∫ x, u x * h x ∂ν‖ := by
        rw [hu, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg]
    _ ≤ ‖∫ x, g x * h x ∂ν‖ + ε := by
      linarith [norm_le_norm_add_norm_sub' (∫ x, u x * h x ∂ν) (∫ x, g x * h x ∂ν)]
    _ ≤ ‖μ.integralContinuousMap‖ + ε := by
      gcongr
      rw [hg]
      exact (μ.integralContinuousMap.le_opNorm g).trans
        (mul_le_of_le_one_right (norm_nonneg _) hgnorm)

end Norm

/-! ### Existence of the representing measure -/

section Existence

variable [T2Space X]

/-- A continuous linear functional on `C(X, ℝ)` is integration against a signed measure of
regular variation. -/
private theorem exists_signedMeasure_regular_integral_eq (Λ : StrongDual ℝ C(X, ℝ)) :
    ∃ σ : SignedMeasure X, σ.variation.Regular ∧
      ∀ g : C(X, ℝ), ∫ᵛ x, g x ∂[mul ℝ ℝ; σ] = Λ g := by
  -- `Λ` as a linear functional on compactly supported (here: all) continuous functions.
  let Λc : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ :=
    { toFun f := Λ f.toContinuousMap
      map_add' f₁ f₂ := _root_.map_add Λ f₁.toContinuousMap f₂.toContinuousMap
      map_smul' c f := _root_.map_smul Λ c f.toContinuousMap }
  -- A bounded functional is order bounded: `Λ g ≤ ‖Λ‖ ‖f‖` whenever `0 ≤ g ≤ f`.
  have hΛ (f : CompactlySupportedContinuousMap X ℝ) : BddAbove (Λc '' Icc 0 f) := by
    refine ⟨‖Λ‖ * ‖f.toContinuousMap‖, ?_⟩
    rintro _ ⟨g, ⟨hg, hgf⟩, rfl⟩
    have hgf' : ‖g.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ by
        have h0 : 0 ≤ g x := hg x
        have h1 : g x ≤ f x := hgf x
        rw [CompactlySupportedContinuousMap.coe_toContinuousMap, Real.norm_of_nonneg h0]
        exact h1.trans ((le_abs_self _).trans (f.toContinuousMap.norm_coe_le_norm x))
    exact (le_abs_self _).trans ((Λ.le_opNorm _).trans (by gcongr))
  obtain ⟨μ, ν, hμ, hν, hΛμν⟩ :=
    (TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular Λc).1 hΛ
  refine ⟨μ.toSignedMeasure - ν.toSignedMeasure, inferInstance, fun g ↦ ?_⟩
  rw [integral_mul_toSignedMeasure_sub (g.integrable μ) (g.integrable ν)]
  simpa [Λc, ← CompactlySupportedContinuousMap.continuousMapEquiv_symm_apply] using
    (hΛμν (CompactlySupportedContinuousMap.continuousMapEquiv g)).symm

/-- On a compact Hausdorff space, every continuous linear functional on `C(X, 𝕜)` is integration
against a scalar measure of regular variation. -/
private theorem exists_regular_integral_eq (φ : StrongDual 𝕜 C(X, 𝕜)) :
    ∃ μ : VectorMeasure X 𝕜, μ.variation.Regular ∧
      ∀ f : C(X, 𝕜), ∫ᵛ x, f x ∂[mul ℝ 𝕜; μ] = φ f := by
  -- The real-linear functional `g ↦ φ g` on real-valued continuous functions.
  let φℝ : C(X, ℝ) →L[ℝ] 𝕜 :=
    (φ.restrictScalars ℝ).comp (ContinuousLinearMap.compLeftContinuous ℝ X RCLike.ofRealCLM)
  have hφℝ (g : C(X, ℝ)) : φℝ g = φ (g.realToRCLike 𝕜) := by
    simp only [φℝ, comp_apply, coe_restrictScalars']
    exact congrArg φ (ContinuousMap.ext fun x ↦ by simp)
  obtain ⟨σre, hre, hσre⟩ := exists_signedMeasure_regular_integral_eq (RCLike.reCLM.comp φℝ)
  obtain ⟨σim, him, hσim⟩ := exists_signedMeasure_regular_integral_eq (RCLike.imCLM.comp φℝ)
  set μ : VectorMeasure X 𝕜 :=
    scalarMeasureOfReal σre + (RCLike.I : 𝕜) • scalarMeasureOfReal σim
  -- On real-valued functions, `∫ g dμ = ∫ g dσre + I ∫ g dσim = re φ g + I im φ g`.
  have hreal (g : C(X, ℝ)) :
      μ.integralContinuousMap (g.realToRCLike 𝕜) = φ (g.realToRCLike 𝕜) := by
    rw [integralContinuousMap_apply,
      integral_add_vectorMeasure ((g.realToRCLike 𝕜).integrable _)
        ((g.realToRCLike 𝕜).integrable _), integral_smul_vectorMeasure_mul]
    simp only [ContinuousMap.realToRCLike_apply, integral_ofReal_scalarMeasureOfReal, hσre,
      hσim, comp_apply, RCLike.reCLM_apply, RCLike.imCLM_apply, hφℝ]
    rw [mul_comm, RCLike.re_add_im]
  refine ⟨μ, inferInstance, fun f ↦ ?_⟩
  -- Split `f` into its real and imaginary parts and use linearity of both sides.
  let v : C(X, ℝ) := ⟨fun x ↦ RCLike.im (f x), by fun_prop⟩
  have hf : f = f.rclikeToReal.realToRCLike 𝕜 + (RCLike.I : 𝕜) • v.realToRCLike 𝕜 := by
    ext x
    simp [v, mul_comm RCLike.I]
  rw [← integralContinuousMap_apply, hf, _root_.map_add, _root_.map_smul, _root_.map_add,
    _root_.map_smul, hreal, hreal]

end Existence

end MeasureTheory.VectorMeasure

/-! ### The Riesz representation theorem -/

namespace StrongDual

open MeasureTheory VectorMeasure

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [RCLike 𝕜]

/-- **Riesz representation theorem** for `C(X, 𝕜)*`. On a compact Hausdorff space, every
continuous linear functional on `C(X, 𝕜)` is integration against a unique scalar measure of
regular variation. Its norm is the total variation of that measure
(`MeasureTheory.VectorMeasure.norm_integralContinuousMap`). -/
theorem exists_unique_vectorMeasure_regular (φ : StrongDual 𝕜 C(X, 𝕜)) :
    ∃! μ : VectorMeasure X 𝕜, μ.variation.Regular ∧
      ∀ f : C(X, 𝕜), ∫ᵛ x, f x ∂[mul ℝ 𝕜; μ] = φ f := by
  obtain ⟨μ, hμ, hφ⟩ := exists_regular_integral_eq φ
  refine ⟨μ, ⟨hμ, hφ⟩, fun ν ⟨hν, hνφ⟩ ↦ ext_of_integral_eq_on_continuousMap fun f ↦ ?_⟩
  rw [hνφ, hφ]

end StrongDual

namespace MeasureTheory.VectorMeasure.regularSubmodule

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [RCLike 𝕜]

section Isometry

variable [R1Space X]

/-- The integration map `M(X) → C(X, 𝕜)*` preserves norms: the functional of a scalar measure of
regular variation has norm its total variation. -/
@[simp]
theorem norm_toDual (μ : regularSubmodule X 𝕜) : ‖toDual X 𝕜 μ‖ = ‖μ‖ := by
  rw [toDual_eq_integralContinuousMap, norm_def, norm_integralContinuousMap]

end Isometry

variable [T2Space X]

/-- Every continuous linear functional on `C(X, 𝕜)` is the functional of a scalar measure of
regular variation. -/
theorem toDual_surjective : Function.Surjective (toDual X 𝕜) := fun φ ↦ by
  obtain ⟨μ, ⟨hμ, hφ⟩, -⟩ := StrongDual.exists_unique_vectorMeasure_regular φ
  exact ⟨⟨μ, mem_regularSubmodule.2 hμ⟩, ContinuousLinearMap.ext fun f ↦ by simpa using hφ f⟩

variable (X 𝕜) in
/-- **Riesz representation theorem.** On a compact Hausdorff space, integration is a linear
isometric equivalence between the scalar measures of regular variation, normed by total variation,
and the dual of `C(X, 𝕜)`. -/
def dualEquiv : regularSubmodule X 𝕜 ≃ₗᵢ[𝕜] StrongDual 𝕜 C(X, 𝕜) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (toDual X 𝕜).toLinearMap
      norm_map' := norm_toDual }
    toDual_surjective

/-- The Riesz equivalence sends a measure to its integration functional. -/
@[simp]
theorem dualEquiv_apply (μ : regularSubmodule X 𝕜) : dualEquiv X 𝕜 μ = toDual X 𝕜 μ :=
  (rfl)

/-- The measure representing a functional `φ` on `C(X, 𝕜)` has `φ` as its integration
functional. -/
@[simp]
theorem toDual_dualEquiv_symm_apply (φ : StrongDual 𝕜 C(X, 𝕜)) :
    toDual X 𝕜 ((dualEquiv X 𝕜).symm φ) = φ :=
  (dualEquiv X 𝕜).apply_symm_apply φ

/-- The measure representing a functional `φ` on `C(X, 𝕜)` integrates each continuous function
`f` to `φ f`. -/
@[simp]
theorem integral_dualEquiv_symm (φ : StrongDual 𝕜 C(X, 𝕜)) (f : C(X, 𝕜)) :
    ∫ᵛ x, f x ∂[mul ℝ 𝕜; ((dualEquiv X 𝕜).symm φ : VectorMeasure X 𝕜)] = φ f := by
  rw [← toDual_apply, toDual_dualEquiv_symm_apply]

/-- The measure representing evaluation at `x` is the Dirac measure `δₓ`. -/
@[simp]
theorem dualEquiv_symm_evalCLM (x : X) :
    (dualEquiv X 𝕜).symm (ContinuousMap.evalCLM 𝕜 x) = dirac x :=
  (dualEquiv X 𝕜).symm_apply_eq.2 (toDual_dirac x).symm

/-- The scalar measures of regular variation on a compact Hausdorff space form a Banach space for
the total-variation norm, being isometric to the dual of `C(X, 𝕜)`. -/
instance instCompleteSpace : CompleteSpace (regularSubmodule X 𝕜) :=
  (dualEquiv X 𝕜).toIsometryEquiv.completeSpace

end MeasureTheory.VectorMeasure.regularSubmodule
