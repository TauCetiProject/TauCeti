/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Probability.Moments.PolynomialDensity
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Polynomial
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# The spectral measure of a self-adjoint operator at a vector

Let `A` be a partially defined operator on a complex Hilbert space `H` and `ξ : H`. A finite measure
`ν` on `ℝ` is the spectral measure of `A` at `ξ` if `⟪ξ, (A - z)⁻¹ ξ⟫ = ∫ (x - z)⁻¹ dν(x)` for all
nonreal `z`. For a self-adjoint `A` there is exactly one such measure, the diagonal measure at `ξ`
of the projection-valued measure `LinearPMap.spectralPVM` of `A`; the definition here needs only
the resolvent.

If `ξ` lies in the domain of `Aⁿ` for a self-adjoint `A`, the `n`-th moment of `ν` is finite and
`∫ xⁿ dν = ⟪ξ, Aⁿ ξ⟫`. If `ξ` lies in the domain of every power of `A` and the vectors `Aⁿ ξ` span a
dense subspace, then the polynomials are dense in `L²(ν)`, because `q ↦ q(A) ξ` extends to an
isometry of `L²(ν)` into `H`.

## Main definitions

* `LinearPMap.IsSpectralMeasureAt`: the spectral measure of an operator at a vector.

## Main statements

* `IsSelfAdjoint.isSpectralMeasureAt_iff`: for a self-adjoint `A`, the spectral measure at `ξ` is
  `(A.spectralPVM hA).diag ξ`.
* `IsSelfAdjoint.integrable_pow_diag_spectralPVM`, `IsSelfAdjoint.integral_pow_diag_spectralPVM`:
  the moments of the spectral measure.
* `IsSelfAdjoint.polynomialsDense_diag_spectralPVM`: density of the polynomials.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  §6.1, pp. 121–123.
-/

public section

open MeasureTheory Polynomial TauCeti
open scoped ENNReal InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →ₗ.[ℂ] H} {ξ : H} {ν : Measure ℝ}

/-- `ν` is the **spectral measure of `A` at `ξ`**, characterized through the resolvent: `ν` is
finite and `⟪ξ, u⟫ = ∫ (x - z)⁻¹ dν(x)` whenever `z` is nonreal and `u` in the domain of `A` solves
`A u - z u = ξ`. For a self-adjoint `A` this is the diagonal measure at `ξ` of the projection-valued
measure of `A` (`IsSelfAdjoint.isSpectralMeasureAt_iff`). For other `A` it need not determine
`ν`. -/
def IsSpectralMeasureAt (A : H →ₗ.[ℂ] H) (ξ : H) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ∀ z : ℂ, z.im ≠ 0 → ∀ u : A.domain, A u - z • (u : H) = ξ →
    ⟪ξ, (u : H)⟫_ℂ = resolventTransform ν z

/-- The defining property of `LinearPMap.IsSpectralMeasureAt`. -/
theorem isSpectralMeasureAt_iff : A.IsSpectralMeasureAt ξ ν ↔
    IsFiniteMeasure ν ∧ ∀ z : ℂ, z.im ≠ 0 → ∀ u : A.domain, A u - z • (u : H) = ξ →
      ⟪ξ, (u : H)⟫_ℂ = resolventTransform ν z :=
  Iff.rfl

/-- A spectral measure at a vector is finite. -/
theorem IsSpectralMeasureAt.isFiniteMeasure (h : A.IsSpectralMeasureAt ξ ν) : IsFiniteMeasure ν :=
  h.1

/-- If `A u - z u = ξ` for a nonreal `z`, then `⟪ξ, u⟫` is the resolvent transform at `z` of a
spectral measure of `A` at `ξ`. -/
theorem IsSpectralMeasureAt.inner_eq_resolventTransform (h : A.IsSpectralMeasureAt ξ ν) {z : ℂ}
    (hz : z.im ≠ 0) {u : A.domain} (hu : A u - z • (u : H) = ξ) :
    ⟪ξ, (u : H)⟫_ℂ = resolventTransform ν z :=
  h.2 z hz u hu

variable [CompleteSpace H]

/-- A self-adjoint operator `A` has exactly one spectral measure at `ξ`, the diagonal measure at `ξ`
of its projection-valued measure. -/
theorem _root_.IsSelfAdjoint.isSpectralMeasureAt_iff (hA : IsSelfAdjoint A) :
    A.IsSpectralMeasureAt ξ ν ↔ ν = (A.spectralPVM hA).diag ξ := by
  have hres {z : ℂ} (hz : z.im ≠ 0) : z ∈ A.continuousResolventSet :=
    hA.mem_continuousResolventSet_of_im_ne_zero hz
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := h.isFiniteMeasure
    refine Measure.ext_of_resolventTransform fun z hz ↦ ?_
    have hR := isResolventAt_resolvent (hres hz.ne')
    rw [← hA.neg_inner_resolvent_apply_eq_resolventTransform (hres hz.ne'),
      ← h.inner_eq_resolventTransform hz.ne' (u := ⟨_, hR.mem_domain (-ξ)⟩)
        (by rw [hR.apply_eq_smul_sub]; abel)]
    exact (congrArg (⟪ξ, ·⟫_ℂ) (_root_.map_neg _ ξ)).trans (inner_neg_right _ _)
  · rintro rfl
    refine ⟨inferInstance, fun z hz u hu ↦ ?_⟩
    have hR := (isResolventAt_resolvent (hres hz)).apply_smul_sub u
    rw [← neg_sub, hu, _root_.map_neg] at hR
    rw [← hA.neg_inner_resolvent_apply_eq_resolventTransform (hres hz), ← inner_neg_right, hR]

/-- Let `A` be self-adjoint and let `v 0, …, v n` be vectors with `A (v k) = v (k + 1)` for `k < n`.
Then the spectral measure of `A` at `v 0` has a finite `n`-th moment. -/
theorem _root_.IsSelfAdjoint.integrable_pow_diag_spectralPVM (hA : IsSelfAdjoint A) {v : ℕ → H}
    (n : ℕ) (hv : ∀ k < n, (v k, v (k + 1)) ∈ A.graph) :
    Integrable (fun x : ℝ ↦ x ^ n) ((A.spectralPVM hA).diag (v 0)) := by
  rw [← congrArg graph hA.spectralIntegral_ofReal_spectralPVM] at hv
  obtain ⟨hξ, -⟩ := (exists_apply_eq_iff_mem_graph _).2
    ((A.spectralPVM hA).mem_graph_spectralIntegral_eval_X_pow
      Complex.continuous_ofReal.measurable n hv)
  have hi := ((ProjValMeasure.mem_spectralIntegral_domain_iff_memLp _ _ _).1 hξ).integrable
    one_le_two
  simp only [eval_pow, eval_X, ← Complex.ofReal_pow] at hi
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hi.re

/-- Let `A` be self-adjoint and let `v 0, …, v n` be vectors with `A (v k) = v (k + 1)` for `k < n`.
Then the `n`-th moment of the spectral measure of `A` at `v 0` is
`⟪v 0, v n⟫ = ⟪v 0, Aⁿ (v 0)⟫`. -/
theorem _root_.IsSelfAdjoint.integral_pow_diag_spectralPVM (hA : IsSelfAdjoint A) {v : ℕ → H}
    (n : ℕ) (hv : ∀ k < n, (v k, v (k + 1)) ∈ A.graph) :
    ((∫ x, x ^ n ∂(A.spectralPVM hA).diag (v 0) : ℝ) : ℂ) = ⟪v 0, v n⟫_ℂ := by
  rw [← congrArg graph hA.spectralIntegral_ofReal_spectralPVM] at hv
  obtain ⟨hξ, h⟩ := (exists_apply_eq_iff_mem_graph _).2
    ((A.spectralPVM hA).mem_graph_spectralIntegral_eval_X_pow
      Complex.continuous_ofReal.measurable n hv)
  rw [← h, ProjValMeasure.inner_spectralIntegral_apply]
  rw [ProjValMeasure.integral_polarizedComplexMeasure_self, ← integral_complex_ofReal]
  simp

/-- Let `A` be self-adjoint and suppose that every subspace that contains `ξ` and is closed under
`A` is dense. Then the polynomials are dense in `L²` of the spectral measure of `A` at `ξ`. A
subspace `S` is closed under `A` if `A u ∈ S` for every `u ∈ S` in the domain of `A`. -/
theorem _root_.IsSelfAdjoint.polynomialsDense_diag_spectralPVM (hA : IsSelfAdjoint A)
    (h : ∀ S : Submodule ℂ H, ξ ∈ S → (∀ p ∈ A.graph, p.1 ∈ S → p.2 ∈ S) →
      Dense (S : Set H)) :
    ((A.spectralPVM hA).diag ξ).PolynomialsDense := by
  let P := A.spectralPVM hA
  have hm := Complex.continuous_ofReal.measurable
  -- The vectors `q(A) ξ` form a subspace that contains `ξ` and is closed under `A`.
  let S : Submodule ℂ H :=
    { carrier := {u | ∃ q : ℂ[X], (ξ, u) ∈
        (P.spectralIntegral (fun x : ℝ ↦ q.eval (x : ℂ)) (q.continuous.measurable.comp hm)).graph}
      add_mem' := fun ⟨_, hp⟩ ⟨_, hq⟩ ↦ ⟨_, P.mem_graph_spectralIntegral_eval_add hm hp hq⟩
      zero_mem' := ⟨0, by simpa using
        P.mem_graph_spectralIntegral_eval_smul hm 0 (P.mem_graph_spectralIntegral_eval_one hm ξ)⟩
      smul_mem' := fun c _ ⟨_, hq⟩ ↦ ⟨_, P.mem_graph_spectralIntegral_eval_smul hm c hq⟩ }
  have hS : Dense (S : Set H) := h S ⟨1, P.mem_graph_spectralIntegral_eval_one hm ξ⟩
    fun p hp ⟨_, hq⟩ ↦ by
      rw [← congrArg graph hA.spectralIntegral_ofReal_spectralPVM] at hp
      exact ⟨_, P.mem_graph_spectralIntegral_eval_X_mul hm hq hp⟩
  refine Measure.polynomialsDense_iff.2 fun f hf ε hε ↦ ?_
  -- Approximate `f(A) ξ` by `q(A) ξ`, for a Borel representative `g` of `f`.
  have hfm := hf.aestronglyMeasurable
  let g := hfm.mk f
  have hgm : Measurable g := hfm.stronglyMeasurable_mk.measurable
  have hξ := (ProjValMeasure.mem_spectralIntegral_domain_iff_memLp _ hgm ξ).2
    (hf.ae_eq hfm.ae_eq_mk)
  obtain ⟨_, ⟨q, hq⟩, hlt⟩ := EMetric.mem_closure_iff.1
    (hS (P.spectralIntegral g hgm ⟨ξ, hξ⟩)) ε hε
  obtain ⟨hξq, rfl⟩ := (exists_apply_eq_iff_mem_graph _).2 hq
  refine ⟨q, ?_⟩
  have hfg : (fun x : ℝ ↦ f x - q.eval (x : ℂ)) =ᵐ[P.diag ξ]
      g - fun x : ℝ ↦ q.eval (x : ℂ) := hfm.ae_eq_mk.sub (ae_eq_refl _)
  rw [eDist_eq_eNorm_sub, P.spectralIntegral_apply_sub_spectralIntegral_apply,
    P.enorm_spectralIntegral_apply_eq_eLpNorm] at hlt
  exact (eLpNorm_congr_ae hfg).trans_lt hlt

end LinearPMap
