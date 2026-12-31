/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PaleyWiener
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Paley–Wiener space

A square-integrable density on `(-t,t]` determines an entire Paley–Wiener transform.
Its real restriction gives an `L²` class, whose norm is `√(2π)` times the density norm.
Consequently the real restrictions form a closed linear subspace of `L²(ℝ)`.

On the real line the members of the space tend to `0` at `±∞`
(`TauCeti.tendsto_cocompact_of_mem_paleyWienerSpace`), and point evaluations at `z : ℂ` are bounded
by `√(t / π) e^{t |Im z|}` times the norm of `L²(ℝ)`
(`TauCeti.norm_apply_le_of_mem_paleyWienerSpace`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex
open scoped ComplexConjugate Interval NNReal Real Topology

namespace TauCeti

variable {t : ℝ}

/-- The Paley–Wiener transform of an `L²` density as an entire function. -/
def paleyWienerTransform (t : ℝ) (ht : 0 ≤ t) :
    Lp ℂ 2 (volume.restrict (Ioc (-t) t)) →ₗ[ℂ] (ℂ → ℂ) where
  toFun f := paleyWienerFunction t f
  map_add' f g := by
    rw [paleyWienerFunction_congr_ae_restrict ht (Lp.coeFn_add f g)]
    have hi (φ : Lp ℂ 2 (volume.restrict (Ioc (-t) t))) :
        IntervalIntegrable φ volume (-t) t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self ht)).mpr
        ((Lp.memLp φ).integrable one_le_two)
    exact paleyWienerFunction_add (hi f) (hi g)
  map_smul' c f := by
    rw [paleyWienerFunction_congr_ae_restrict ht (Lp.coeFn_smul c f)]
    exact paleyWienerFunction_smul c t f

/-- The transform acts by the integral defining the Paley–Wiener function. -/
theorem paleyWienerTransform_apply (ht : 0 ≤ t) (f : Lp ℂ 2 (volume.restrict (Ioc (-t) t))) :
    paleyWienerTransform t ht f = paleyWienerFunction t f := (rfl)

/-- The subspace of entire Paley–Wiener functions of bandwidth at most `t`. -/
def paleyWienerSpace (t : ℝ) (ht : 0 ≤ t) : Submodule ℂ (ℂ → ℂ) :=
  (paleyWienerTransform t ht).range

/-- Paley–Wiener space membership is representation by a square-integrable density. -/
theorem mem_paleyWienerSpace_iff (ht : 0 ≤ t) {F : ℂ → ℂ} :
    F ∈ paleyWienerSpace t ht ↔
      ∃ φ : ℝ → ℂ, MemLp φ 2 (volume.restrict (Ioc (-t) t)) ∧ paleyWienerFunction t φ = F := by
  rw [paleyWienerSpace, LinearMap.mem_range]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, Lp.memLp φ, (paleyWienerTransform_apply ht φ).symm.trans hφ⟩
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨hφ.toLp φ, ?_⟩
    rw [paleyWienerTransform_apply, paleyWienerFunction_congr_ae_restrict ht hφ.coeFn_toLp]

/-- Every member of the Paley–Wiener space is entire. -/
theorem differentiable_of_mem_paleyWienerSpace (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : F ∈ paleyWienerSpace t ht) : Differentiable ℂ F := by
  obtain ⟨φ, _, rfl⟩ := (mem_paleyWienerSpace_iff ht).mp hF
  exact differentiable_paleyWienerFunction t φ

/-- The restriction to the real line of a member of the Paley–Wiener space is square integrable. -/
theorem memLp_of_mem_paleyWienerSpace (ht : 0 ≤ t) {F : ℂ → ℂ} (hF : F ∈ paleyWienerSpace t ht) :
    MemLp (fun x : ℝ ↦ F x) 2 := by
  obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerSpace_iff ht).mp hF
  exact memLp_paleyWienerFunction ht hφ

/-- **Riemann–Lebesgue.** The restriction to the real line of a member of the Paley–Wiener space
tends to `0` at `±∞`. -/
theorem tendsto_cocompact_of_mem_paleyWienerSpace (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : F ∈ paleyWienerSpace t ht) : Tendsto (fun x : ℝ ↦ F x) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨φ, -, rfl⟩ := (mem_paleyWienerSpace_iff ht).mp hF
  simp_rw [paleyWienerFunction_ofReal_eq_fourier ht]
  exact (Real.zero_at_infty_fourier _).comp (Homeomorph.mulLeft₀ _
    (neg_ne_zero.2 (inv_ne_zero Real.two_pi_pos.ne'))).isClosedEmbedding.tendsto_cocompact

/-- **Point evaluations are bounded on the Paley–Wiener space**, for the norm of `L²(ℝ)`:
`|F(z)| ≤ √(t / π) ‖F‖_{L²(ℝ)} e^{t |Im z|}`. -/
theorem norm_apply_le_of_mem_paleyWienerSpace (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : F ∈ paleyWienerSpace t ht) (z : ℂ) :
    ‖F z‖ ≤ √(t / π) * (eLpNorm (fun x : ℝ ↦ F x) 2 volume).toReal * Real.exp (t * |z.im|) := by
  obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerSpace_iff ht).mp hF
  refine (norm_paleyWienerFunction_le_sqrt ht hφ z).trans_eq ?_
  have h := integral_norm_paleyWienerFunction_sq ht hφ
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq
    (memLp_paleyWienerFunction ht hφ).aestronglyMeasurable] at h
  congr 1
  rw [← Real.sqrt_sq ENNReal.toReal_nonneg, h, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- The Paley–Wiener transform followed by restriction to the real line as an `L²` class. -/
def paleyWienerBoundary (t : ℝ) (ht : 0 ≤ t) :
    Lp ℂ 2 (volume.restrict (Ioc (-t) t)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (memLp_paleyWienerFunction ht (Lp.memLp f)).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_paleyWienerFunction ht (Lp.memLp (f + g))).coeFn_toLp,
      (memLp_paleyWienerFunction ht (Lp.memLp f)).coeFn_toLp,
      (memLp_paleyWienerFunction ht (Lp.memLp g)).coeFn_toLp, Lp.coeFn_add
        ((memLp_paleyWienerFunction ht (Lp.memLp f)).toLp _)
        ((memLp_paleyWienerFunction ht (Lp.memLp g)).toLp _)] with x hfg hf hg hadd
    rw [hfg, hadd, Pi.add_apply, hf, hg, ← paleyWienerTransform_apply ht,
      map_add, Pi.add_apply, paleyWienerTransform_apply, paleyWienerTransform_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_paleyWienerFunction ht (Lp.memLp (c • f))).coeFn_toLp,
      (memLp_paleyWienerFunction ht (Lp.memLp f)).coeFn_toLp, Lp.coeFn_smul c
        ((memLp_paleyWienerFunction ht (Lp.memLp f)).toLp _)] with x hcf hf hsmul
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, ← paleyWienerTransform_apply ht,
      map_smul, Pi.smul_apply, paleyWienerTransform_apply]

/-- The boundary map is represented almost everywhere by the real restriction. -/
theorem paleyWienerBoundary_ae_eq (ht : 0 ≤ t) (f : Lp ℂ 2 (volume.restrict (Ioc (-t) t))) :
    paleyWienerBoundary t ht f =ᵐ[(volume : Measure ℝ)] fun x : ℝ ↦ paleyWienerFunction t f x :=
  (memLp_paleyWienerFunction ht (Lp.memLp f)).coeFn_toLp

/-- The squared norm of the boundary map is `2π` times the squared density norm. -/
theorem norm_paleyWienerBoundary_sq (ht : 0 ≤ t)
    (f : Lp ℂ 2 (volume.restrict (Ioc (-t) t))) :
    ‖paleyWienerBoundary t ht f‖ ^ 2 = 2 * π * ‖f‖ ^ 2 := by
  -- Unfold the boundary class to apply the integral formula for its squared norm.
  change ‖(memLp_paleyWienerFunction ht (Lp.memLp f)).toLp _‖ ^ 2 = _
  rw [MemLp.norm_toLp_sq, integral_norm_paleyWienerFunction_sq ht (Lp.memLp f),
    intervalIntegral.integral_of_le (neg_le_self ht), Lp.integral_norm_sq_eq_norm_sq]

/-- The boundary map scales norms by `√(2π)`. -/
theorem norm_paleyWienerBoundary (ht : 0 ≤ t) (f : Lp ℂ 2 (volume.restrict (Ioc (-t) t))) :
    ‖paleyWienerBoundary t ht f‖ = Real.sqrt (2 * π) * ‖f‖ := by
  have h := congrArg Real.sqrt (norm_paleyWienerBoundary_sq ht f)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul Real.two_pi_pos.le,
    Real.sqrt_sq (norm_nonneg _)] at h

/-- Paley–Wiener densities with the same transform agree almost everywhere on their interval. -/
theorem ae_eq_of_paleyWienerFunction_eq (ht : 0 ≤ t) {φ ψ : ℝ → ℂ}
    (hφ : MemLp φ 2 (volume.restrict (Ioc (-t) t)))
    (hψ : MemLp ψ 2 (volume.restrict (Ioc (-t) t)))
    (h : paleyWienerFunction t φ = paleyWienerFunction t ψ) :
    φ =ᵐ[volume.restrict (Ioc (-t) t)] ψ := by
  let f := hφ.toLp φ
  let g := hψ.toLp ψ
  have hb : paleyWienerBoundary t ht f = paleyWienerBoundary t ht g := by
    apply Lp.ext
    have h1 := paleyWienerFunction_congr_ae_restrict ht hφ.coeFn_toLp
    have h2 := paleyWienerFunction_congr_ae_restrict ht hψ.coeFn_toLp
    exact (paleyWienerBoundary_ae_eq ht f).trans
      ((h1.trans (h.trans h2.symm)) ▸ (paleyWienerBoundary_ae_eq ht g).symm)
  have hn := norm_paleyWienerBoundary ht (f - g)
  rw [map_sub, hb, sub_self, norm_zero] at hn
  have hfg : f = g := sub_eq_zero.mp (norm_eq_zero.mp
    ((mul_eq_zero.mp hn.symm).resolve_left (Real.sqrt_pos.2 Real.two_pi_pos).ne'))
  have hf : f =ᵐ[volume.restrict (Ioc (-t) t)] φ := hφ.coeFn_toLp
  rw [hfg] at hf
  exact hf.symm.trans hψ.coeFn_toLp

/-- The boundary map is continuous for the two `L²` norms. -/
theorem continuous_paleyWienerBoundary (ht : 0 ≤ t) :
    Continuous (paleyWienerBoundary t ht) :=
  AddMonoidHomClass.continuous_of_bound _ (Real.sqrt (2 * π)) fun f ↦
    (norm_paleyWienerBoundary ht f).le

/-- The real boundary values of the Paley–Wiener space as a subspace of `L²(ℝ)`. -/
def paleyWienerBoundarySpace (t : ℝ) (ht : 0 ≤ t) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (paleyWienerBoundary t ht).range

/-- The boundary space is the range of the Paley–Wiener boundary map. -/
theorem paleyWienerBoundarySpace_eq_range (ht : 0 ≤ t) :
    paleyWienerBoundarySpace t ht = (paleyWienerBoundary t ht).range := (rfl)

/-- The Paley–Wiener boundary subspace is closed in `L²(ℝ)`. -/
theorem isClosed_paleyWienerBoundarySpace (ht : 0 ≤ t) :
    IsClosed (paleyWienerBoundarySpace t ht : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  let C : ℝ≥0 := ⟨Real.sqrt (2 * π), Real.sqrt_nonneg _⟩
  have hCval : (C : ℝ) = Real.sqrt (2 * π) := rfl
  have hC : (C : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.two_pi_pos).ne'
  have hanti : AntilipschitzWith C⁻¹ (paleyWienerBoundary t ht) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro f g
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_paleyWienerBoundary,
      NNReal.coe_inv, ← hCval, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  have hlip : LipschitzWith C (paleyWienerBoundary t ht) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_paleyWienerBoundary, hCval]
  exact hanti.isClosed_range hlip.uniformContinuous

/-- An `L²` class belongs to the boundary space exactly when represented by the real
restriction of an entire Paley–Wiener function. -/
theorem mem_paleyWienerBoundarySpace_iff (ht : 0 ≤ t)
    {G : Lp ℂ 2 (volume : Measure ℝ)} :
    G ∈ paleyWienerBoundarySpace t ht ↔
      ∃ F ∈ paleyWienerSpace t ht, G =ᵐ[(volume : Measure ℝ)] fun x : ℝ ↦ F x := by
  rw [paleyWienerBoundarySpace_eq_range, LinearMap.mem_range]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨paleyWienerTransform t ht f, ⟨f, rfl⟩, ?_⟩
    simp only [paleyWienerTransform_apply]
    exact paleyWienerBoundary_ae_eq ht f
  · rintro ⟨F, ⟨f, rfl⟩, hF⟩
    exact ⟨f, Lp.ext ((paleyWienerBoundary_ae_eq ht f).trans (by
      simpa only [paleyWienerTransform_apply] using hF.symm))⟩

/-- Paley–Wiener spaces are nested with increasing bandwidth. -/
theorem paleyWienerSpace_mono {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s ≤ t) :
    paleyWienerSpace s hs ≤ paleyWienerSpace t ht := by
  intro F hF
  obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerSpace_iff hs).mp hF
  refine (mem_paleyWienerSpace_iff ht).mpr ⟨(Ioc (-s) s).indicator φ, ?_, ?_⟩
  · exact ((memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hφ).restrict _
  · exact (paleyWienerFunction_eq_paleyWienerFunction_indicator hs h φ).symm

/-- The real boundary subspaces are nested with increasing bandwidth. -/
theorem paleyWienerBoundarySpace_mono {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s ≤ t) :
    paleyWienerBoundarySpace s hs ≤ paleyWienerBoundarySpace t ht := by
  intro G hG
  obtain ⟨F, hF, hFG⟩ := (mem_paleyWienerBoundarySpace_iff hs).mp hG
  exact (mem_paleyWienerBoundarySpace_iff ht).mpr ⟨F, paleyWienerSpace_mono hs ht h hF, hFG⟩

/-- Paley–Wiener spaces are preserved by conjugation across the real line. -/
theorem conj_mem_paleyWienerSpace (ht : 0 ≤ t) {F : ℂ → ℂ} (hF : F ∈ paleyWienerSpace t ht) :
    (fun z ↦ conj (F (conj z))) ∈ paleyWienerSpace t ht := by
  obtain ⟨φ, hφ, rfl⟩ := (mem_paleyWienerSpace_iff ht).mp hF
  refine (mem_paleyWienerSpace_iff ht).mpr ⟨fun s ↦ conj (φ (-s)), ?_, ?_⟩
  · rw [restrict_Ioc_eq_restrict_Icc] at hφ ⊢
    have hpre : (fun s : ℝ ↦ -s) ⁻¹' Icc (-t) t = Icc (-t) t := by
      ext s
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro hs <;> exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Icc (-t) t) measurableSet_Icc
    rw [hpre] at hneg
    exact hφ.star.comp_measurePreserving hneg
  · funext z
    exact (conj_paleyWienerFunction_conj t φ z).symm

/-- The bandwidth-zero Paley–Wiener space is trivial. -/
@[simp] theorem paleyWienerSpace_zero : paleyWienerSpace 0 le_rfl = ⊥ := by
  ext F
  simp [mem_paleyWienerSpace_iff, paleyWienerFunction_zero_left, eq_comm]

/-- Every Paley–Wiener reproducing kernel belongs to the corresponding space. -/
theorem paleyWienerKernel_mem_paleyWienerSpace (ht : 0 ≤ t) (w : ℂ) :
    paleyWienerKernel t w ∈ paleyWienerSpace t ht :=
  (mem_paleyWienerSpace_iff ht).mpr
    ⟨_, memLp_paleyWienerKernel_density t w, funext (paleyWienerKernel_def t w) |>.symm⟩

/-- The boundary subspace of bandwidth zero is trivial. -/
@[simp] theorem paleyWienerBoundarySpace_zero : paleyWienerBoundarySpace 0 le_rfl = ⊥ := by
  ext G
  rw [mem_paleyWienerBoundarySpace_iff]
  simp only [paleyWienerSpace_zero, Submodule.mem_bot]
  have hzero := Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  constructor
  · rintro ⟨F, rfl, hg⟩
    exact Lp.ext (hg.trans hzero.symm)
  · rintro rfl
    exact ⟨0, rfl, hzero⟩

end TauCeti
