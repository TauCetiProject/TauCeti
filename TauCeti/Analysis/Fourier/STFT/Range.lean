/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Moyal
public import Mathlib.Analysis.InnerProductSpace.Reproducing
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# The STFT range and its reproducing kernel

The range of `analysis g` inherits its norm from phase space. Its elements have
canonical continuous representatives, given at each point by pairing against the
corresponding kernel column. We allow the zero window, with zero range and kernel.

The orthogonal projection onto the range is `analysis g` after its adjoint, divided by `‖g‖²`.
The continuous representative of a projected class is given at every point by the absolutely
convergent integral of the class against `stftKernel g`. A class lies in the range exactly when
this integral reproduces it almost everywhere or, for a continuous representative, at every point.

Compare Abreu–Gröchenig–Romero, *On accumulated spectrograms*, (10) and (12),
p. 8, for unit windows. We use the inner product linear in the second variable
and derive the phase from `stft_shift`.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

/-- The STFT range with its inherited phase-space inner product. -/
def stftRange (g : H) : Submodule ℂ K := (analysis g).range

theorem stftRange_def (g : H) : stftRange g = (analysis g).range := by rfl

/-- An L² class lies in the STFT range exactly when it agrees almost everywhere with the STFT of
some signal, taken with the window `g`. -/
theorem mem_stftRange_iff (g : H) (F : K) :
    F ∈ stftRange g ↔ ∃ f : H, ⇑F =ᵐ[volume] stft g f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, coeFn_analysis g f⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Lp.ext ((coeFn_analysis g f).trans hf.symm)⟩

/-- The analysis of every signal lies in the STFT range. -/
@[simp] theorem analysis_mem_stftRange (g f : H) : analysis g f ∈ stftRange g := ⟨f, rfl⟩

@[simp] theorem stftRange_zero : stftRange (0 : H) = ⊥ := by
  simp [stftRange]

/-- The analysis range is closed even for the zero window. -/
theorem isClosed_stftRange (g : H) : IsClosed (stftRange g : Set K) := by
  by_cases hg : g = 0
  · simp [hg]
  have h : AntilipschitzWith ‖g‖₊⁻¹ (analysis g) := by
    apply (analysis g).antilipschitz_of_bound
    intro f
    simp [hg]
  exact h.isClosed_range (analysis g).uniformContinuous

instance (g : H) : CompleteSpace (stftRange g) :=
  (isClosed_stftRange g).completeSpace_coe

/-- Normalized analysis is unitary onto the range for a nonzero window. -/
def analysisUnitary (g : H) (hg : g ≠ 0) : H ≃ₗᵢ[ℂ] stftRange g :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (‖g‖ : ℂ)⁻¹ • (analysis g).rangeRestrict.toLinearMap
      norm_map' := by
        intro f
        -- Unpack the range restriction to compute its inherited L² norm.
        change ‖(‖g‖ : ℂ)⁻¹ • analysis g f‖ = ‖f‖
        simp [norm_smul, hg] }
    (by
      rintro ⟨_, f, rfl⟩
      refine ⟨(‖g‖ : ℂ) • f, Subtype.ext ?_⟩
      -- The inverse scaling is performed in the ambient space after subtype extensionality.
      change (‖g‖ : ℂ)⁻¹ • analysis g ((‖g‖ : ℂ) • f) = analysis g f
      rw [map_smul, inv_smul_smul₀ (by simp [hg])])

@[simp] theorem coe_analysisUnitary (g : H) (hg : g ≠ 0) (f : H) :
    (analysisUnitary g hg f : K) = (‖g‖ : ℂ)⁻¹ • analysis g f := by rfl

/-- The kernel column at `w`: the analysis of `shift w g` divided by `‖g‖²`. Pairing with it in
the first argument evaluates range elements at `w`. -/
def stftColumn (g : H) (w : E × E) : stftRange g :=
  ⟨(⟪g, g⟫_ℂ)⁻¹ • analysis g (shift w g), (stftRange g).smul_mem _ ⟨_, rfl⟩⟩

theorem coe_stftColumn (g : H) (w : E × E) :
    (stftColumn g w : K) = (⟪g, g⟫_ℂ)⁻¹ • analysis g (shift w g) := by rfl

/-- Pairing with a kernel column gives the continuous STFT representative. -/
@[simp] theorem inner_stftColumn_analysis (g f : H) (w : E × E) :
    ⟪(stftColumn g w : K), analysis g f⟫_ℂ = stft g f w := by
  rw [coe_stftColumn]
  by_cases hg : g = 0
  · simp [hg]
  simp only [inner_smul_left, inner_analysis, map_inv₀, inner_conj_symm, stft_apply]
  rw [mul_comm, mul_inv_cancel_right₀ (inner_self_ne_zero.mpr hg)]

/-- Pointwise evaluation on the range recovers its underlying L² class. -/
private theorem ae_eq_inner_stftColumn (g : H) (F : stftRange g) :
    ⇑(F : K) =ᵐ[volume] fun w ↦ ⟪stftColumn g w, F⟫_ℂ := by
  simp_rw [Submodule.coe_inner]
  obtain ⟨f, hf⟩ : ∃ f, analysis g f = (F : K) := F.property
  simp_rw [← hf, inner_stftColumn_analysis]
  exact coeFn_analysis g f

/-- The STFT range is a reproducing kernel Hilbert space on phase space, each element being
evaluated through its continuous representative. -/
instance (g : H) : RKHS ℂ (stftRange g) (E × E) ℂ where
  coeCLM := ContinuousLinearMap.pi fun w ↦ innerSL ℂ (stftColumn g w)
  coeCLM_injective := by
    intro F G h
    apply Subtype.ext
    apply Lp.ext
    exact (ae_eq_inner_stftColumn g F).trans
      ((Filter.EventuallyEq.of_eq h).trans (ae_eq_inner_stftColumn g G).symm)

-- This rule must fire before `Submodule.coe_inner` and before
-- `Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left`, which has priority `high`. Both would
-- replace the inner product on the range by the ambient one.
/-- The kernel columns reproduce the range functions. -/
@[simp high + 1] theorem inner_stftColumn (g : H) (w : E × E) (F : stftRange g) :
    ⟪stftColumn g w, F⟫_ℂ = F w := by rfl

/-- Pairing with a kernel column in the ambient L² space also evaluates range elements. -/
@[simp] theorem inner_coe_stftColumn_coe (g : H) (w : E × E) (F : stftRange g) :
    ⟪(stftColumn g w : K), (F : K)⟫_ℂ = F w := by
  rw [← Submodule.coe_inner, inner_stftColumn]

/-- As an element of the range, the analysis of `f` evaluates at every point to the STFT of `f`. -/
@[simp] theorem mk_analysis_apply (g f : H) (h : analysis g f ∈ stftRange g) (w : E × E) :
    (⟨analysis g f, h⟩ : stftRange g) w = stft g f w := by
  rw [← inner_stftColumn, Submodule.coe_inner, inner_stftColumn_analysis]

/-- For a nonzero window, normalized analysis evaluates at every point to the STFT divided by the
window norm. -/
@[simp] theorem analysisUnitary_apply_apply (g : H) (hg : g ≠ 0) (f : H) (z : E × E) :
    analysisUnitary g hg f z = (‖g‖ : ℂ)⁻¹ * stft g f z := by
  rw [← inner_stftColumn, Submodule.coe_inner, coe_analysisUnitary, inner_smul_right,
    inner_stftColumn_analysis]

/-- The pointwise representative agrees almost everywhere with the L² class. -/
theorem coeFn_stftRange {g : H} (F : stftRange g) : ⇑(F : K) =ᵐ[volume] ⇑F :=
  ae_eq_inner_stftColumn g F

/-- Every element of the STFT range is continuous as a function on phase space. -/
theorem continuous_stftRange {g : H} (F : stftRange g) : Continuous (⇑F) := by
  obtain ⟨_, f, rfl⟩ := F
  exact (continuous_stft g f).congr fun w ↦ (mk_analysis_apply g f _ w).symm

/-- Every continuous representative of a range element is its RKHS function. -/
theorem eq_stftRange_of_ae_eq {g : H} (F : stftRange g) {φ : E × E → ℂ}
    (hc : Continuous φ) (he : φ =ᵐ[volume] ⇑(F : K)) : φ = ⇑F :=
  (hc.ae_eq_iff_eq volume (continuous_stftRange F)).mp (he.trans (coeFn_stftRange F))

/-- The reproducing kernel `⟪π(z)g, π(w)g⟫ / ‖g‖²` of the STFT range, where `π` is `shift`. It is
zero for the zero window. -/
def stftKernel (g : H) (z w : E × E) : ℂ :=
  ⟪shift z g, shift w g⟫_ℂ / (‖g‖ : ℂ) ^ 2

theorem stftKernel_def (g : H) (z w : E × E) :
    stftKernel g z w = ⟪shift z g, shift w g⟫_ℂ / (‖g‖ : ℂ) ^ 2 := by rfl

/-- The kernel is the STFT of the window at `z - w`, divided by the squared window norm, times
a phase: the Fourier character at the negative pairing of the translation coordinate of `w` with
the frequency difference `(z - w).2`. -/
theorem stftKernel_eq_stft (g : H) (z w : E × E) :
    stftKernel g z w =
      (Real.fourierChar (-⟪w.1, (z - w).2⟫_ℝ) : ℂ) *
        stft g g (z - w) / (‖g‖ : ℂ) ^ 2 := by
  rw [← stft_shift, stftKernel, stft_apply]

@[simp] theorem stftKernel_zero (z w : E × E) : stftKernel (0 : H) z w = 0 := by
  simp [stftKernel]

@[simp] theorem stftKernel_self {g : H} (hg : g ≠ 0) (z : E × E) :
    stftKernel g z z = 1 := by
  simp [stftKernel, inner_self_eq_norm_sq_to_K, hg]

@[simp] theorem stftKernel_smul {c : ℂ} (hc : c ≠ 0) (g : H) (z w : E × E) :
    stftKernel (c • g) z w = stftKernel g z w := by
  simp only [stftKernel, map_smul, inner_smul_left, inner_smul_right, norm_smul,
    Complex.ofReal_mul, mul_pow, ← mul_assoc]
  rw [mul_comm c, Complex.conj_mul']
  exact mul_div_mul_left _ _ (by simp [hc])

/-- The STFT kernel is jointly continuous in its two phase-space variables. -/
theorem continuous_stftKernel (g : H) :
    Continuous fun p : (E × E) × (E × E) ↦ stftKernel g p.1 p.2 :=
  (((continuous_shift g).comp continuous_fst).inner
    ((continuous_shift g).comp continuous_snd)).div_const _

@[simp] theorem conj_stftKernel (g : H) (z w : E × E) :
    conj (stftKernel g z w) = stftKernel g w z := by
  simp [stftKernel, inner_conj_symm]

@[simp] theorem stftColumn_apply (g : H) (w z : E × E) :
    stftColumn g w z = stftKernel g z w := by
  rw [← inner_stftColumn, Submodule.coe_inner, coe_stftColumn g w, inner_smul_right,
    inner_stftColumn_analysis]
  simp only [stft_apply, stftKernel, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, div_eq_mul_inv, mul_comm]

/-- The scalar STFT kernel is positive semidefinite. -/
theorem posSemidef_stftKernel (g : H) : (Matrix.of (stftKernel g)).PosSemidef := by
  convert Matrix.posSemidef_gram ℂ (stftColumn g) using 1
  ext z w
  exact ((inner_stftColumn g z (stftColumn g w)).trans (stftColumn_apply g w z)).symm

/-- The kernel function at `w` sends a scalar `c` to `c` times the kernel column at `w`. -/
theorem kerFun_stftRange (g : H) (w : E × E) (c : ℂ) :
    RKHS.kerFun (stftRange g) w c = c • stftColumn g w := by
  have h : RKHS.eval (stftRange g) w = innerSL ℂ (stftColumn g w) := by
    ext F
    rw [RKHS.eval_apply, innerSL_apply_apply, inner_stftColumn]
  rw [RKHS.kerFun_eq_adjoint_eval, h, ContinuousLinearMap.adjoint_innerSL_apply,
    ContinuousLinearMap.toSpanSingleton_apply]

/-- The operator-valued kernel acts by scalar multiplication. -/
@[simp] theorem kernel_stftRange (g : H) (z w : E × E) (c : ℂ) :
    RKHS.kernel (stftRange g) z w c = stftKernel g z w * c := by
  rw [← RKHS.kerFun_apply, kerFun_stftRange]
  -- `simp` does not unify the general rule with the scalar action on a submodule of L².
  simp [RKHS.coe_smul (stftColumn g w) c, mul_comm]

/-- The kernel columns span a dense subspace of the STFT range. -/
theorem topologicalClosure_span_stftColumn (g : H) :
    (Submodule.span ℂ (Set.range (stftColumn g))).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← RKHS.kerFun_dense (stftRange g)]
  apply Submodule.topologicalClosure_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, c, rfl⟩
  rw [kerFun_stftRange]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

/-- Orthogonal projection onto the STFT range is analysis after synthesis, scaled by the inverse
of the squared window norm. -/
theorem starProjection_stftRange (g : H) :
    (stftRange g).starProjection =
      ((‖g‖ : ℂ) ^ 2)⁻¹ • (analysis g).comp (analysis g).adjoint := by
  by_cases hg : g = 0
  · simp [hg]
  have h : (analysis g).adjoint ∘L analysis g ∘L
      (((‖g‖ : ℂ) ^ 2)⁻¹ • ContinuousLinearMap.id ℂ H) ∘L (analysis g).adjoint =
        (analysis g).adjoint := by
    ext F : 1
    simp [adjoint_analysis_analysis, inner_self_eq_norm_sq_to_K, smul_smul, hg]
  simp only [stftRange_def]
  rw [ContinuousLinearMap.starProjection_range_eq_comp_comp_adjoint h]
  simp

private theorem ae_eq_stftKernel_mul (g : H) (F : K) (z : E × E) :
    (fun w ↦ stftKernel g z w * F w) =ᵐ[volume]
      fun w ↦ ⟪(stftColumn g z : K) w, F w⟫_ℂ := by
  filter_upwards [coeFn_stftRange (stftColumn g z)] with w hw
  rw [RCLike.inner_apply, hw, stftColumn_apply, conj_stftKernel, mul_comm]

/-- The projection integral converges absolutely for every L² input at every point. -/
theorem integrable_stftKernel_mul (g : H) (F : K) (z : E × E) :
    Integrable (fun w ↦ stftKernel g z w * F w) :=
  (L2.integrable_inner (𝕜 := ℂ) (stftColumn g z : K) F).congr (ae_eq_stftKernel_mul g F z).symm

/-- The continuous representative of the projection is given by the kernel integral. -/
theorem orthogonalProjectionOnto_stftRange_apply (g : H) (F : K) (z : E × E) :
    (stftRange g).orthogonalProjectionOnto F z = ∫ w, stftKernel g z w * F w := by
  rw [← inner_stftColumn, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    L2.inner_def]
  exact integral_congr_ae (ae_eq_stftKernel_mul g F z).symm

/-- The kernel integral at `z` of any almost-everywhere representative of `F` is the value at `z`
of the projection of `F` onto the range. -/
theorem integral_stftKernel_mul_eq (g : H) (F : K) {φ : E × E → ℂ}
    (hφ : φ =ᵐ[volume] ⇑F) (z : E × E) :
    (∫ w, stftKernel g z w * φ w) = (stftRange g).orthogonalProjectionOnto F z := by
  rw [orthogonalProjectionOnto_stftRange_apply]
  exact integral_congr_ae (hφ.mono fun w hw ↦ congrArg (stftKernel g z w * ·) hw)

/-- Composing the kernel with itself leaves it unchanged. -/
theorem integral_stftKernel_mul_stftKernel (g : H) (z w : E × E) :
    (∫ u, stftKernel g z u * stftKernel g u w) = stftKernel g z w := by
  have h : (fun u ↦ stftKernel g u w) =ᵐ[volume] ⇑(stftColumn g w : K) := by
    simpa only [← stftColumn_apply] using (coeFn_stftRange (stftColumn g w)).symm
  rw [integral_stftKernel_mul_eq g _ h, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    stftColumn_apply]

/-- Membership in the STFT range is equivalent to reproduction almost everywhere. -/
theorem mem_stftRange_iff_ae_eq_integral (g : H) (F : K) :
    F ∈ stftRange g ↔ ⇑F =ᵐ[volume] fun z ↦ ∫ w, stftKernel g z w * F w := by
  simp_rw [← orthogonalProjectionOnto_stftRange_apply]
  have he := coeFn_stftRange ((stftRange g).orthogonalProjectionOnto F)
  rw [← Submodule.starProjection_eq_self_iff]
  exact ⟨fun h ↦ (Filter.EventuallyEq.of_eq (congrArg (fun A : K ↦ ⇑A) h.symm)).trans he,
    fun h ↦ Lp.ext (he.trans h.symm)⟩

/-- An L² class with a continuous representative `φ` lies in the STFT range exactly when the
kernel integral reproduces `φ` at every point. -/
theorem mem_stftRange_iff_eq_integral (g : H) (F : K) {φ : E × E → ℂ}
    (hc : Continuous φ) (hφ : φ =ᵐ[volume] ⇑F) :
    F ∈ stftRange g ↔ ∀ z, φ z = ∫ w, stftKernel g z w * φ w := by
  rw [mem_stftRange_iff_ae_eq_integral]
  simp_rw [integral_stftKernel_mul_eq g F hφ, ← orthogonalProjectionOnto_stftRange_apply]
  rw [← funext_iff, ← hc.ae_eq_iff_eq volume (continuous_stftRange _)]
  exact ⟨hφ.trans, fun h ↦ hφ.symm.trans h⟩

/-- There is an orthogonal projection on phase-space L² whose fixed points are exactly the classes
represented by an STFT with window `g`. It is given almost everywhere by integration against
`stftKernel g`, and the integral converges absolutely at every point. -/
theorem stft_projection (g : H) :
    ∃ P : K →L[ℂ] K, P.adjoint = P ∧ P.comp P = P ∧
      (∀ F : K, P F = F ↔ ∃ f : H, ⇑F =ᵐ[volume] stft g f) ∧
      ∀ F : K, (∀ z, Integrable (fun w ↦ stftKernel g z w * F w)) ∧
        ⇑(P F) =ᵐ[volume] fun z ↦ ∫ w, stftKernel g z w * F w := by
  refine ⟨(stftRange g).starProjection, isSelfAdjoint_starProjection _,
    (stftRange g).isIdempotentElem_starProjection,
    fun F ↦ Submodule.starProjection_eq_self_iff.trans (mem_stftRange_iff g F),
    fun F ↦ ⟨integrable_stftKernel_mul g F, ?_⟩⟩
  simp_rw [← orthogonalProjectionOnto_stftRange_apply]
  exact coeFn_stftRange ((stftRange g).orthogonalProjectionOnto F)

end TauCeti.TimeFrequencyAnalysis
