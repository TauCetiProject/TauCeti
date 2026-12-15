/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Mellin transforms under Fourier bounds, and strip functions of mean representations

The Mellin transform `mellin f s = ∫ t ^ s f(t) dt / t` on the vertical line `re s = σ` is a
Fourier transform in the logarithmic variable. So a Fourier bound `A` for a complex normed space `X`
at the exponents `(p, q)` on the line (`TauCeti.FourierBound`) bounds Mellin transforms of
`X`-valued functions on vertical lines:

`‖s ↦ mellin f (σ + s i)‖_{L^q(ℝ)} ≤ (2π) ^ (1 / q) A ‖t ↦ t ^ σ f(t)‖_{Lᵖ(dt / t)}`

(`TauCeti.FourierBound.eLpNorm_mellin_le`). The factor `(2π) ^ (1 / q)` comes from the
normalization `exp(-2πi x ξ)` of the Fourier integral.

This feeds Peetre's embedding of the real interpolation space into the complex one. Let
`(X₀, X₁)` be a compatible couple of complex Banach spaces and let `u : ℝ → X₀ ∩ X₁` be a mean
representation of `x ∈ X₀ + X₁`, `x = ∫ u(t) dt / t`
(`TauCeti.CompatibleCouple.IsMeanRepresentation`), which vanishes outside an interval `[a, b]`
with `0 < a`, as a truncated representation does. Its Mellin transform shifted by `θ`,

`F z = ∫ t ^ (z - θ) u(t) dt / t`,

is an entire function with `F θ = x`, bounded on the strip `0 ≤ re z ≤ 1`, whose values on the
two boundary lines lie in `X₀` and `X₁`: it is a bounded-boundary strip function of the couple
(`TauCeti.CompatibleCouple.IsMeanRepresentation.exists_isBoundedStripFunction_mellin`). Its
boundary traces are the Mellin transforms of `u` on the lines `re s = -θ` and `re s = 1 - θ`, so
if `Xⱼ` has the Fourier bound `Aⱼ` at `(pⱼ, qⱼ)`, the trace on `re z = j` lies in `L^{qⱼ}(ℝ; Xⱼ)`
with norm at most `(2π) ^ (1 / qⱼ) Aⱼ` times the `j`-th weighted norm of `u`,
`‖t ^ (j - θ) u‖_{L^{pⱼ}(dt / t; Xⱼ)}`
(`TauCeti.CompatibleCouple.IsMeanRepresentation.exists_isBoundedStripFunction_eLpNorm_le`). An
estimate of the complex interpolation norm of `F θ` by the `L^{qⱼ}` norms of the traces of `F`
then bounds `‖x‖_θ` by the second mean of `x`.

## Main declarations

* `TauCeti.FourierBound.eLpNorm_mellin_le`: Fourier bounds bound Mellin transforms on vertical
  lines.
* `TauCeti.CompatibleCouple.IsMeanRepresentation.exists_isBoundedStripFunction_mellin`: the Mellin
  strip function of a mean representation vanishing outside `[a, b]`, `0 < a`.
* `TauCeti.CompatibleCouple.IsMeanRepresentation.exists_isBoundedStripFunction_eLpNorm_le`: under
  Fourier bounds for `X₀` and `X₁`, its traces are in `L^{q₀}` and `L^{q₁}` with norms controlled
  by the two weighted norms of the representation.

## References

* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend. Sem.
  Mat. Univ. Padova 42 (1969), 15–26, Théorème 3.1.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I (the second mean).
-/

public section

open MeasureTheory Set Complex
open scoped BoundedContinuousFunction ENNReal NNReal FourierTransform Real

namespace TauCeti

/-! ### Mellin transforms on vertical lines -/

section FourierBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ≥0}

/-- **Mellin transforms under a Fourier bound.** If `X` has the Fourier bound `A` at the exponents
`(p, q)` on the line, then for `t ↦ t ^ σ f(t)` integrable and in `Lᵖ` for `dt / t`, the Mellin
transform of `f` on the vertical line `re s = σ` satisfies
`‖s ↦ mellin f (σ + s i)‖_{L^q} ≤ (2π) ^ (1 / q) A ‖t ↦ t ^ σ f(t)‖_{Lᵖ(dt / t)}`. -/
theorem FourierBound.eLpNorm_mellin_le (h : FourierBound X ℝ p q A) {f : ℝ → X} {σ : ℝ}
    (hf : Integrable (fun t ↦ t ^ σ • f t) multHaar)
    (hfp : MemLp (fun t ↦ t ^ σ • f t) p multHaar) :
    eLpNorm (fun s : ℝ ↦ mellin f (σ + s * I)) q volume ≤
      ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)) * A *
        eLpNorm (fun t ↦ t ^ σ • f t) p multHaar := by
  -- In the variable `u = -log t`, the Mellin transform is the Fourier transform of `G`.
  set G : ℝ → X := fun u ↦ Real.exp (-u) ^ σ • f (Real.exp (-u))
  have hmellin (s : ℝ) : mellin f (σ + s * I) = 𝓕 G ((2 * π)⁻¹ • s) := by
    have hG' : (fun u : ℝ ↦ Real.exp (-(σ + s * I).re * u) • f (Real.exp (-u))) = G := by
      ext u
      simp only [G, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, ← Real.exp_mul, neg_mul, mul_comm σ u]
    rw [mellin_eq_fourier, hG', smul_eq_mul, inv_mul_eq_div]
    simp
  have hemb : MeasurableEmbedding fun u : ℝ ↦ Real.exp (-u) :=
    (Real.continuous_exp.measurableEmbedding Real.exp_injective).comp
      (Homeomorph.neg ℝ).measurableEmbedding
  have hGp : eLpNorm G p volume = eLpNorm (fun t ↦ t ^ σ • f t) p multHaar := by
    rw [← map_volume_exp_neg, hemb.eLpNorm_map_measure, Function.comp_def]
  have hGi : Integrable G volume := by
    rwa [← map_volume_exp_neg, hemb.integrable_map_iff] at hf
  have hGm : MemLp G p volume := by
    rwa [← map_volume_exp_neg, hemb.memLp_map_measure_iff] at hfp
  simp_rw [hmellin]
  rw [Measure.eLpNorm_comp_inv_smul volume (𝓕 G) (by positivity) q, Module.finrank_self,
    Nat.cast_one, abs_of_pos (by positivity), mul_assoc, ← hGp]
  gcongr
  exact h.eLpNorm_fourier_le hGi hGm

end FourierBound

/-! ### Mellin transforms of functions supported in a compact interval -/

section CompactSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : ℝ → E} {a b : ℝ}

/-- A function vanishing outside `[a, b]`, `0 < a`, and integrable for `dt / t` is Mellin
convergent at every exponent. -/
private theorem mellinConvergent_of_support_subset_Icc (ha : 0 < a)
    (hv : Function.support v ⊆ Icc a b) (hi : Integrable v multHaar) (s : ℂ) :
    MellinConvergent v s :=
  (integrable_multHaar_cpow_smul_iff.1 (by simpa using hi) :
    MellinConvergent v 0).of_support_inter_Ioi_subset_Icc ha (inter_subset_left.trans hv) s

/-- A function vanishing outside `[a, b]`, `0 < a`, and integrable for `dt / t` has an entire
Mellin transform, which is bounded on every vertical strip `c₀ ≤ re s ≤ c₁`. -/
private theorem differentiable_mellin_and_norm_le (ha : 0 < a) (hv : Function.support v ⊆ Icc a b)
    (hi : Integrable v multHaar) (c₀ c₁ : ℝ) :
    Differentiable ℂ (mellin v) ∧ ∃ B, ∀ s : ℂ, s.re ∈ Icc c₀ c₁ → ‖mellin v s‖ ≤ B := by
  have hint (c : ℝ) : Integrable (fun t : ℝ ↦ (t : ℂ) ^ (c : ℂ) • v t) multHaar :=
    integrable_multHaar_cpow_smul_iff.2 (mellinConvergent_of_support_subset_Icc ha hv hi c)
  refine ⟨IsCompact.differentiable_mellin_of_tsupport_inter_Ioi ?_,
    ∫ t, ‖(t : ℂ) ^ (c₀ : ℂ) • v t‖ + ‖(t : ℂ) ^ (c₁ : ℂ) • v t‖ ∂multHaar, fun s hs ↦ ?_⟩
  · have hts : tsupport v ⊆ Icc a b := closure_minimal hv isClosed_Icc
    rw [inter_eq_left.2 (hts.trans fun t ht ↦ ha.trans_le ht.1)]
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport v) hts
  rw [← integral_multHaar_cpow_smul]
  refine norm_integral_le_of_norm_le ((hint c₀).norm.add (hint c₁).norm) ?_
  filter_upwards [ae_pos_multHaar] with t ht
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, ofReal_re, ← add_mul]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_add_rpow_of_mem_Icc ht hs) (norm_nonneg _)

/-- If `v` vanishes outside `[a, b]`, `0 < a`, and `t ↦ t ^ c ‖v t‖` is in `Lᵖ(dt / t)` for some
`1 ≤ p`, then `v` and `t ↦ t ^ c • v t` are integrable for `dt / t`, and the latter is in `Lᵖ`
with the same norm. -/
private theorem integrable_and_memLp_rpow_smul {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ} (ha : 0 < a)
    (hv : Function.support v ⊆ Icc a b) (hm : AEStronglyMeasurable v multHaar)
    (hfin : eLpNorm (fun t ↦ t ^ c * ‖v t‖) p multHaar ≠ ⊤) :
    Integrable v multHaar ∧ Integrable (fun t ↦ t ^ c • v t) multHaar ∧
      MemLp (fun t ↦ t ^ c • v t) p multHaar ∧
      eLpNorm (fun t ↦ t ^ c • v t) p multHaar = eLpNorm (fun t ↦ t ^ c * ‖v t‖) p multHaar := by
  have hw : AEStronglyMeasurable (fun t : ℝ ↦ t ^ c) multHaar :=
    (measurable_id.pow_const c).aestronglyMeasurable
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hL : MemLp (fun t ↦ t ^ c * ‖v t‖) p multHaar :=
    (memLp_iff_eLpNorm_of_pos hp₀).2 (lt_top_iff_ne_top.2 hfin)
  have hi : Integrable v multHaar :=
    (integrableOn_Icc_multHaar_of_memLp_rpow_mul_norm hp ha hm.restrict (hL.restrict _))
      |>.integrable_of_forall_notMem_eq_zero fun t ht ↦ Function.notMem_support.1 (mt (@hv t) ht)
  have heq : eLpNorm (fun t ↦ t ^ c • v t) p multHaar =
      eLpNorm (fun t ↦ t ^ c * ‖v t‖) p multHaar := by
    refine eLpNorm_congr_norm_ae (hw.smul hm) (hw.mul hm.norm) ?_
    filter_upwards [ae_pos_multHaar] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le c), Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le c) (norm_nonneg _))]
  refine ⟨hi, ?_, (memLp_iff_eLpNorm_of_pos hp₀).2 (heq ▸ lt_top_iff_ne_top.2 hfin), heq⟩
  refine (integrable_multHaar_cpow_smul_iff.2
    (mellinConvergent_of_support_subset_Icc ha hv hi c)).congr ?_
  filter_upwards [ae_pos_multHaar] with t ht
  rw [← ofReal_cpow ht.le, Complex.coe_smul]

end CompactSupport

/-! ### The Mellin strip function of a mean representation -/

namespace CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {u : ℝ → C.inter} {x : C.SumSpace} {a b : ℝ}

namespace IsMeanRepresentation

/-- **The Mellin strip function of a mean representation.** Let `u : ℝ → X₀ ∩ X₁` represent
`x ∈ X₀ + X₁` as `x = ∫ u(t) dt / t`, vanish outside `[a, b]` with `0 < a`, and be integrable for
`dt / t`. For every real `θ`, the function `F z = ∫ t ^ (z - θ) u(t) dt / t` is a bounded-boundary
strip function of the couple with `F θ = x`. Its boundary trace on `re z = 0` is the Mellin
transform `s ↦ mellin u₀ (-θ + s i)` of `u₀ = u` read in `X₀`, and its trace on `re z = 1` is
`s ↦ mellin u₁ (1 - θ + s i)` of `u₁ = u` read in `X₁`. -/
theorem exists_isBoundedStripFunction_mellin (hu : C.IsMeanRepresentation u x) (ha : 0 < a)
    (hsupp : Function.support u ⊆ Icc a b) (hi : Integrable u multHaar) (θ : ℝ) :
    ∃ (F : ℂ → C.SumSpace) (g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)), C.IsBoundedStripFunction F g ∧
      F θ = x ∧ (∀ s : ℝ, g.1 s = mellin (fun t ↦ C.interFst (u t)) ((-θ : ℝ) + s * I)) ∧
      ∀ s : ℝ, g.2 s = mellin (fun t ↦ C.interSnd (u t)) ((1 - θ : ℝ) + s * I) := by
  set v₀ : ℝ → X₀ := fun t ↦ C.interFst (u t)
  set v₁ : ℝ → X₁ := fun t ↦ C.interSnd (u t)
  have hsupp₀ : Function.support v₀ ⊆ Icc a b := fun t ht ↦
    hsupp fun h ↦ ht (by simp only [v₀, h, map_zero])
  have hsupp₁ : Function.support v₁ ⊆ Icc a b := fun t ht ↦
    hsupp fun h ↦ ht (by simp only [v₁, h, map_zero])
  have hi₀ : Integrable v₀ multHaar := C.interFst.integrable_comp hi
  have hi₁ : Integrable v₁ multHaar := C.interSnd.integrable_comp hi
  obtain ⟨hd₀, B₀, hB₀⟩ := differentiable_mellin_and_norm_le ha hsupp₀ hi₀ (-θ) (1 - θ)
  obtain ⟨hd₁, B₁, hB₁⟩ := differentiable_mellin_and_norm_le ha hsupp₁ hi₁ (-θ) (1 - θ)
  have hline : Continuous fun s : ℝ ↦ (s : ℂ) * I := continuous_ofReal.mul continuous_const
  -- The two endpoint readings of `u` have the same Mellin transform in the sum space.
  have hsum (s : ℂ) : C.fstToSum (mellin v₀ s) = C.sndToSum (mellin v₁ s) := by
    rw [C.fstToSum.map_mellin (mellinConvergent_of_support_subset_Icc ha hsupp₀ hi₀ s),
      C.sndToSum.map_mellin (mellinConvergent_of_support_subset_Icc ha hsupp₁ hi₁ s)]
    exact congrArg (mellin · s) (funext fun t ↦ C.fstToSum_interFst (u t))
  refine ⟨fun z ↦ C.fstToSum (mellin v₀ (z - θ)),
    (.ofNormedAddCommGroup (fun s : ℝ ↦ mellin v₀ ((-θ : ℝ) + s * I))
      (hd₀.continuous.comp (continuous_const.add hline)) B₀ fun s ↦ hB₀ _ (by simp),
      .ofNormedAddCommGroup (fun s : ℝ ↦ mellin v₁ ((1 - θ : ℝ) + s * I))
      (hd₁.continuous.comp (continuous_const.add hline)) B₁ fun s ↦ hB₁ _ (by simp)),
    ⟨?_, ?_, fun s ↦ ?_, fun s ↦ ?_⟩, ?_, fun s ↦ rfl, fun s ↦ rfl⟩
  · exact (C.fstToSum.differentiable.comp (hd₀.comp (differentiable_id.sub_const _))).diffContOnCl
  · refine isBounded_iff_forall_norm_le.2 ⟨‖C.fstToSum‖ * B₀, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine C.fstToSum.le_opNorm_of_le (hB₀ _ ?_)
    simp only [sub_re, ofReal_re]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    congr 2
    push_cast
    ring
  · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, ← hsum]
    congr 2
    push_cast
    ring
  · simp only [sub_self]
    rw [← integral_multHaar_cpow_smul, ← hu.integral_eq]
    simp only [cpow_zero, one_smul]
    exact (C.fstToSum.integral_comp_comm hi₀).symm

variable {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
  {A₀ A₁ : ℝ≥0} {θ : ℝ}

/-- **Fourier bounds for the Mellin strip function.** Let `u : ℝ → X₀ ∩ X₁` represent
`x ∈ X₀ + X₁` as `x = ∫ u(t) dt / t` and vanish outside `[a, b]` with `0 < a`, and let its two
weighted norms `‖t ^ (-θ) u‖_{L^{p₀}(dt / t; X₀)}` and `‖t ^ (1 - θ) u‖_{L^{p₁}(dt / t; X₁)}` be
finite. If `Xⱼ` has the Fourier bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` on the line, then `x` is the
value at `θ` of a bounded-boundary strip function of the couple whose trace on `re z = j` has
`L^{qⱼ}` norm at most `(2π) ^ (1 / qⱼ) Aⱼ` times the `j`-th weighted norm of `u`. -/
theorem exists_isBoundedStripFunction_eLpNorm_le (hu : C.IsMeanRepresentation u x) (ha : 0 < a)
    (hsupp : Function.support u ⊆ Icc a b) (h₀ : C.meanENormFst θ p₀ u ≠ ⊤)
    (h₁ : C.meanENormSnd θ p₁ u ≠ ⊤) (hA₀ : FourierBound X₀ ℝ p₀ q₀ A₀)
    (hA₁ : FourierBound X₁ ℝ p₁ q₁ A₁) :
    ∃ (F : ℂ → C.SumSpace) (g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)), C.IsBoundedStripFunction F g ∧
      F θ = x ∧
      eLpNorm g.1 q₀ volume ≤
        ENNReal.ofReal ((2 * π) ^ (1 / q₀.toReal)) * A₀ * C.meanENormFst θ p₀ u ∧
      eLpNorm g.2 q₁ volume ≤
        ENNReal.ofReal ((2 * π) ^ (1 / q₁.toReal)) * A₁ * C.meanENormSnd θ p₁ u := by
  have hsupp₀ : Function.support (fun t ↦ C.interFst (u t)) ⊆ Icc a b := fun t ht ↦
    hsupp fun h ↦ ht (by simp only [h, map_zero])
  have hsupp₁ : Function.support (fun t ↦ C.interSnd (u t)) ⊆ Icc a b := fun t ht ↦
    hsupp fun h ↦ ht (by simp only [h, map_zero])
  obtain ⟨hi₀, hw₀, hm₀, he₀⟩ := integrable_and_memLp_rpow_smul Fact.out ha hsupp₀
    (C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (by rwa [meanENormFst_def] at h₀)
  obtain ⟨hi₁, hw₁, hm₁, he₁⟩ := integrable_and_memLp_rpow_smul Fact.out ha hsupp₁
    (C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (by rwa [meanENormSnd_def] at h₁)
  have hi : Integrable u multHaar := by
    refine (hi₀.norm.add hi₁.norm).mono' hu.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [C.norm_inter, ← interFst_apply, ← interSnd_apply]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨F, g, hF, hFθ, hg₀, hg₁⟩ := hu.exists_isBoundedStripFunction_mellin ha hsupp hi θ
  refine ⟨F, g, hF, hFθ, ?_, ?_⟩
  · rw [show (g.1 : ℝ → X₀) = _ from funext hg₀, meanENormFst_def, ← he₀]
    exact hA₀.eLpNorm_mellin_le hw₀ hm₀
  · rw [show (g.2 : ℝ → X₁) = _ from funext hg₁, meanENormSnd_def, ← he₁]
    exact hA₁.eLpNorm_mellin_le hw₁ hm₁

end IsMeanRepresentation

end CompatibleCouple

end TauCeti
