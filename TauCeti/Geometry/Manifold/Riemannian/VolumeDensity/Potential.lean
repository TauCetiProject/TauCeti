/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.Deriv.Quotient
import TauCeti.Analysis.Distribution.Constancy.Measure
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic

/-!
# Constant volume density for a manifold potential

On a Riemannian manifold without boundary, suppose the squared gradient of a
potential is a positive function of the potential on an open interval and its Laplacian is
the derivative of that function. If preimages of compact subsets of the interval are compact,
the divergence theorem gives constant pushforward density on the interval.

## References

* [frenzymath/lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Divergence

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private theorem divergence_div_comp_smul_mgradient {f : M → ℝ} {ψ q : ℝ → ℝ}
    {a b : ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I I.tangent 1 (T% (mgradient I f)))
    (hψ : ContDiff ℝ 1 ψ) (hψs : tsupport ψ ⊆ Ioo a b)
    (hw : ContDiff ℝ 1 (fun t ↦ ψ t / q t))
    (hq : ContDiffOn ℝ 1 q (Ioo a b)) (hqpos : ∀ t ∈ Ioo a b, 0 < q t)
    (hgrad : ∀ x, f x ∈ Ioo a b → ‖mgradient I f x‖ ^ 2 = q (f x))
    (hlap : ∀ x, f x ∈ Ioo a b → laplaceBeltrami I f x = deriv q (f x)) (x : M) :
    divergence I (((fun t ↦ ψ t / q t) ∘ f) • mgradient I f) x = deriv ψ (f x) := by
  rw [divergence_comp_smul_mgradient I (hw.differentiable one_ne_zero).differentiableAt
    (hf.mdifferentiableAt (by norm_num)) ((hg x).mdifferentiableAt one_ne_zero)]
  by_cases hx : f x ∈ Ioo a b
  · rw [hgrad x hx, hlap x hx, add_comm]
    exact TauCeti.deriv_div_mul_add_mul_deriv (hψ.differentiable one_ne_zero).differentiableAt
      ((hq.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero)
      (hqpos _ hx).ne'
  · have hψzero : ψ =ᶠ[𝓝 (f x)] fun _ ↦ 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hψs h)
    have hwzero : (fun t ↦ ψ t / q t) =ᶠ[𝓝 (f x)] fun _ ↦ 0 :=
      hψzero.mono fun t ht ↦ by simp only [ht, zero_div]
    simp [hψzero.deriv_eq, hwzero.self_of_nhds, hwzero.deriv_eq]

end Divergence

private theorem hasCompactSupport_div_comp_smul_mgradient {f : M → ℝ} {ψ q : ℝ → ℝ}
    {a b : ℝ} (hf : Continuous f) (hψs : tsupport ψ ⊆ Ioo a b)
    (hcompact : ∀ K ⊆ Ioo a b, IsCompact K → IsCompact (f ⁻¹' K)) :
    HasCompactSupport (β := E) (((fun t ↦ ψ t / q t) ∘ f) • mgradient I f) := by
  have hψc := isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ)
    (hψs.trans Ioo_subset_Icc_self)
  refine .intro' (hcompact _ hψs hψc) ((isClosed_tsupport ψ).preimage hf) ?_
  intro x hx
  have hz : ψ (f x) = 0 := image_eq_zero_of_notMem_tsupport hx
  have hzw : ψ (f x) / q (f x) = 0 := by rw [hz, zero_div]
  exact (congrArg (fun c : ℝ ↦ c • mgradient I f x) hzw).trans (zero_smul _ _)

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- If `|grad f|² = q(f)` and `Δ f = q'(f)` with `q > 0` on an open slab, and preimages of
compact subsets of the value interval are compact, the potential pushes the slab's
Riemannian volume to a constant multiple of Lebesgue measure. -/
theorem exists_restrict_map_riemannianVolume_eq_smul_volume
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {q : ℝ → ℝ} {a b : ℝ}
    (hcompact : ∀ K ⊆ Ioo a b, IsCompact K → IsCompact (f ⁻¹' K))
    (hq : ContDiffOn ℝ 1 q (Ioo a b)) (hqpos : ∀ t ∈ Ioo a b, 0 < q t)
    (hgrad : ∀ x, f x ∈ Ioo a b → ‖mgradient I f x‖ ^ 2 = q (f x))
    (hlap : ∀ x, f x ∈ Ioo a b → laplaceBeltrami I f x = deriv q (f x)) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ((riemannianVolume I M).map f).restrict (Ioo a b) = c • volume.restrict (Ioo a b) := by
  let μ := riemannianVolume I M
  have hfm := hf.continuous.measurable
  have hfin (K : Set ℝ) (hK : IsCompact K) (hKs : K ⊆ Ioo a b) : μ.map f K < ⊤ := by
    rw [Measure.map_apply hfm hK.isClosed.measurableSet]
    exact (hcompact K hKs hK).measure_lt_top
  apply Measure.exists_restrict_Ioo_eq_smul_volume_of_integral_deriv_eq_zero _ hfin
  intro ψ hψ hψs
  replace hψ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  -- The support condition lets the quotient extend smoothly across the slab endpoints.
  let w : ℝ → ℝ := fun t ↦ ψ t / q t
  have hw : ContDiff ℝ 1 w := by
    have hinv : ContDiffOn ℝ 1 (fun t ↦ (q t)⁻¹) (univ ∩ Ioo a b) :=
      (hq.inv fun t ht ↦ (hqpos t ht).ne').mono inter_subset_right
    simpa only [w, div_eq_mul_inv, smul_eq_mul, contDiffOn_univ] using
      contDiffOn_smul_of_tsupport_subset hψ.contDiffOn hinv isOpen_Ioo hψs
  have hwf : ContMDiff I 𝓘(ℝ) 1 (w ∘ f) :=
    hw.contMDiff.comp (hf.of_le (by norm_num))
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hg : ContMDiff I I.tangent 1 (T% (mgradient I f)) :=
    contMDiff_mgradient (by simpa only [one_add_one_eq_two] using hf)
  have hX : ContMDiff I I.tangent 1 (T% ((w ∘ f) • mgradient I f)) := hwf.smul_section hg
  have hd := divergence_div_comp_smul_mgradient (I := I) hf hg hψ hψs hw hq hqpos hgrad hlap
  have hc := hasCompactSupport_div_comp_smul_mgradient (I := I) (q := q) hf.continuous hψs hcompact
  rw [integral_map hfm.aemeasurable ((hψ.continuous_deriv le_rfl).aestronglyMeasurable)]
  rw [← integral_congr_ae (Eventually.of_forall hd)]
  exact integral_divergence_eq_zero hX hc

end Gradient

end TauCeti.Manifold
