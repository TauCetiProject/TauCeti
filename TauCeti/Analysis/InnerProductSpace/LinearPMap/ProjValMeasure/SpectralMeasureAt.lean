/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Probability.Moments.PolynomialDensity
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# The spectral measure of a self-adjoint operator at a vector

Let `A` be a partially defined operator on a complex Hilbert space `H` and `ξ : H`. A finite measure
`ν` on `ℝ` is the spectral measure of `A` at `ξ` if `⟪ξ, (A - z)⁻¹ ξ⟫ = ∫ (x - z)⁻¹ dν(x)` for all
nonreal `z`. For a self-adjoint `A` there is exactly one such measure, the diagonal measure at `ξ`
of the projection-valued measure `LinearPMap.spectralPVM` of `A`; the definition here needs only
the resolvent.

If `ξ` lies in the domain of every power of a self-adjoint `A`, the moments of `ν` are
`∫ xⁿ dν = ⟪ξ, Aⁿ ξ⟫`. If moreover the vectors `Aⁿ ξ` span a dense subspace, then the polynomials
are dense in `L²(ν)`, because `q ↦ q(A) ξ` extends to an isometry of `L²(ν)` into `H`.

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

/-- A complex polynomial is Borel measurable on the real line. -/
private theorem measurable_eval_ofReal (q : ℂ[X]) : Measurable fun x : ℝ ↦ q.eval (x : ℂ) :=
  (q.continuous.comp Complex.continuous_ofReal).measurable

/-- The spectral integral of the polynomial `q` against the spectral measure of `A`. -/
private noncomputable def polyIntegral (hA : IsSelfAdjoint A) (q : ℂ[X]) : H →ₗ.[ℂ] H :=
  (A.spectralPVM hA).spectralIntegral (fun x : ℝ ↦ q.eval (x : ℂ))
    (measurable_eval_ofReal q)

/-- `1(A) ξ = ξ`. -/
private theorem mem_graph_polyIntegral_one (hA : IsSelfAdjoint A) (ξ : H) :
    (ξ, ξ) ∈ (polyIntegral hA 1).graph := by
  have e : (fun x : ℝ ↦ (1 : ℂ[X]).eval (x : ℂ)) = 1 := by ext; simp
  simp only [polyIntegral, e, ProjValMeasure.spectralIntegral_one]
  exact (exists_apply_eq_iff_mem_graph _).1 ⟨Submodule.mem_top, rfl⟩

/-- If `q(A) ξ = u` and `A u = w`, then `(X q)(A) ξ = w`. -/
private theorem mem_graph_polyIntegral_X_mul (hA : IsSelfAdjoint A) {u w : H} {q : ℂ[X]}
    (hu : (ξ, u) ∈ (polyIntegral hA q).graph) (hw : (u, w) ∈ A.graph) :
    (ξ, w) ∈ (polyIntegral hA (X * q)).graph := by
  rw [← congrArg graph hA.spectralIntegral_ofReal_spectralPVM] at hw
  obtain ⟨hξ, rfl⟩ := (exists_apply_eq_iff_mem_graph _).2 hu
  obtain ⟨hd, rfl⟩ := (exists_apply_eq_iff_mem_graph _).2 hw
  have e : (fun x : ℝ ↦ (X * q).eval (x : ℂ)) =
      (fun x : ℝ ↦ (x : ℂ)) * fun x : ℝ ↦ q.eval (x : ℂ) := by ext; simp
  simp only [polyIntegral, e]
  exact (exists_apply_eq_iff_mem_graph _).1
    ⟨_, (ProjValMeasure.spectralIntegral_apply_spectralIntegral_apply _ _ _ ⟨ξ, hξ⟩ hd).symm⟩

/-- If `p(A) ξ = u` and `q(A) ξ = w`, then `(p + q)(A) ξ = u + w`. -/
private theorem mem_graph_polyIntegral_add (hA : IsSelfAdjoint A) {u w : H} {p q : ℂ[X]}
    (hu : (ξ, u) ∈ (polyIntegral hA p).graph) (hw : (ξ, w) ∈ (polyIntegral hA q).graph) :
    (ξ, u + w) ∈ (polyIntegral hA (p + q)).graph := by
  have e : (fun x : ℝ ↦ (p + q).eval (x : ℂ)) =
      (fun x : ℝ ↦ p.eval (x : ℂ)) + fun x : ℝ ↦ q.eval (x : ℂ) := by ext; simp
  simp only [polyIntegral, e]
  exact le_graph_of_le (ProjValMeasure.add_le_spectralIntegral_add _ _ _)
    ((mem_graph_add_iff _ _).2 ⟨_, _, hu, hw, rfl⟩)

/-- If `q(A) ξ = u`, then `(c q)(A) ξ = c u`, also for `c = 0`. -/
private theorem mem_graph_polyIntegral_smul (hA : IsSelfAdjoint A) {u : H} {q : ℂ[X]} (c : ℂ)
    (hu : (ξ, u) ∈ (polyIntegral hA q).graph) :
    (ξ, c • u) ∈ (polyIntegral hA (c • q)).graph := by
  have e : (fun x : ℝ ↦ (c • q).eval (x : ℂ)) = c • fun x : ℝ ↦ q.eval (x : ℂ) := by ext; simp
  simp only [polyIntegral, e]
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, ProjValMeasure.spectralIntegral_zero]
    exact (exists_apply_eq_iff_mem_graph _).1 ⟨Submodule.mem_top, rfl⟩
  · obtain ⟨hξ, rfl⟩ := (exists_apply_eq_iff_mem_graph _).2 hu
    rw [ProjValMeasure.spectralIntegral_smul _ hc
      (measurable_eval_ofReal q)]
    exact (exists_apply_eq_iff_mem_graph _).1 ⟨hξ, rfl⟩

/-- If `A (v n) = v (n + 1)` for all `n`, then `Xⁿ(A) (v 0) = v n`. -/
private theorem mem_graph_polyIntegral_X_pow (hA : IsSelfAdjoint A) {v : ℕ → H}
    (hv : ∀ n, (v n, v (n + 1)) ∈ A.graph) (n : ℕ) :
    (v 0, v n) ∈ (polyIntegral hA (X ^ n)).graph := by
  induction n with
  | zero => simpa using mem_graph_polyIntegral_one hA (v 0)
  | succ n ih => simpa only [pow_succ'] using mem_graph_polyIntegral_X_mul hA ih (hv n)

/-- Let `A` be self-adjoint and let `v 0, v 1, …` be vectors with `A (v n) = v (n + 1)`. Then the
spectral measure of `A` at `v 0` has finite moments. -/
theorem _root_.IsSelfAdjoint.integrable_pow_diag_spectralPVM (hA : IsSelfAdjoint A) {v : ℕ → H}
    (hv : ∀ n, (v n, v (n + 1)) ∈ A.graph) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) ((A.spectralPVM hA).diag (v 0)) := by
  obtain ⟨hξ, -⟩ := (exists_apply_eq_iff_mem_graph _).2 (mem_graph_polyIntegral_X_pow hA hv n)
  have hi := ((ProjValMeasure.mem_spectralIntegral_domain_iff_memLp _ _ _).1 hξ).integrable
    one_le_two
  simp only [eval_pow, eval_X, ← Complex.ofReal_pow] at hi
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hi.re

/-- Let `A` be self-adjoint and let `v 0, v 1, …` be vectors with `A (v n) = v (n + 1)`. Then the
moments of the spectral measure of `A` at `v 0` are `⟪v 0, v n⟫ = ⟪v 0, Aⁿ (v 0)⟫`. -/
theorem _root_.IsSelfAdjoint.integral_pow_diag_spectralPVM (hA : IsSelfAdjoint A) {v : ℕ → H}
    (hv : ∀ n, (v n, v (n + 1)) ∈ A.graph) (n : ℕ) :
    ((∫ x, x ^ n ∂(A.spectralPVM hA).diag (v 0) : ℝ) : ℂ) = ⟪v 0, v n⟫_ℂ := by
  obtain ⟨hξ, h⟩ := (exists_apply_eq_iff_mem_graph _).2 (mem_graph_polyIntegral_X_pow hA hv n)
  rw [← h]
  refine Eq.trans ?_ (ProjValMeasure.inner_spectralIntegral_apply _ _ ⟨v 0, hξ⟩ (v 0)).symm
  rw [ProjValMeasure.integral_polarizedComplexMeasure_self, ← integral_complex_ofReal]
  simp

/-- Let `A` be self-adjoint and suppose that every subspace that contains `ξ` and is closed under
`A` is dense. Then the polynomials are dense in `L²` of the spectral measure of `A` at `ξ`. A
subspace `S` is closed under `A` if `A u ∈ S` for every `u ∈ S` in the domain of `A`. -/
theorem _root_.IsSelfAdjoint.polynomialsDense_diag_spectralPVM (hA : IsSelfAdjoint A)
    (h : ∀ S : Submodule ℂ H, ξ ∈ S → (∀ p ∈ A.graph, p.1 ∈ S → p.2 ∈ S) →
      Dense (S : Set H)) :
    ((A.spectralPVM hA).diag ξ).PolynomialsDense := by
  -- The vectors `q(A) ξ` form a subspace that contains `ξ` and is closed under `A`.
  let S : Submodule ℂ H :=
    { carrier := {u | ∃ q : ℂ[X], (ξ, u) ∈ (polyIntegral hA q).graph}
      add_mem' := fun ⟨_, hp⟩ ⟨_, hq⟩ ↦ ⟨_, mem_graph_polyIntegral_add hA hp hq⟩
      zero_mem' := ⟨0, by simpa using
        mem_graph_polyIntegral_smul hA 0 (mem_graph_polyIntegral_one hA ξ)⟩
      smul_mem' := fun c _ ⟨_, hq⟩ ↦ ⟨_, mem_graph_polyIntegral_smul hA c hq⟩ }
  have hS : Dense (S : Set H) := h S ⟨1, mem_graph_polyIntegral_one hA ξ⟩
    fun p hp ⟨_, hq⟩ ↦ ⟨_, mem_graph_polyIntegral_X_mul hA hq hp⟩
  refine Measure.polynomialsDense_iff.2 fun f hf ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  -- Approximate `f(A) ξ` by `q(A) ξ`, for a Borel representative `g` of `f`.
  have hfm := hf.aestronglyMeasurable
  let g := hfm.mk f
  have hgm : Measurable g := hfm.stronglyMeasurable_mk.measurable
  have hξ := (ProjValMeasure.mem_spectralIntegral_domain_iff_memLp _ hgm ξ).2
    (hf.ae_eq hfm.ae_eq_mk)
  obtain ⟨_, ⟨q, hq⟩, hlt⟩ := hS.exists_dist_lt
    ((A.spectralPVM hA).spectralIntegral g hgm ⟨ξ, hξ⟩) (NNReal.coe_pos.2 (ENNReal.coe_pos.1 hδ))
  obtain ⟨hξq, rfl⟩ := (exists_apply_eq_iff_mem_graph _).2 hq
  refine ⟨q, lt_trans ?_ hδε⟩
  have hle : (A.spectralPVM hA).spectralIntegral g hgm - polyIntegral hA q ≤
      (A.spectralPVM hA).spectralIntegral (g - fun x : ℝ ↦ q.eval (x : ℂ))
        (hgm.sub (measurable_eval_ofReal q)) :=
    ProjValMeasure.sub_le_spectralIntegral_sub _ _ _
  obtain ⟨hd, hsub⟩ := hle
  have hmem : ξ ∈ ((A.spectralPVM hA).spectralIntegral g hgm - polyIntegral hA q).domain :=
    ⟨hξ, hξq⟩
  have hnorm := ProjValMeasure.norm_sq_spectralIntegral_apply _ _ ⟨ξ, hd hmem⟩
  rw [← hsub (x := ⟨ξ, hmem⟩) rfl,
    sub_apply _ (polyIntegral hA q) ⟨ξ, hmem⟩, ← dist_eq_norm] at hnorm
  have hL := (ProjValMeasure.mem_spectralIntegral_domain_iff_memLp _ _ _).1 (hd hmem)
  have hfg : (fun x : ℝ ↦ f x - q.eval (x : ℂ)) =ᵐ[(A.spectralPVM hA).diag ξ]
      g - fun x : ℝ ↦ q.eval (x : ℂ) := hfm.ae_eq_mk.sub (ae_eq_refl _)
  rw [eLpNorm_congr_ae hfg, ← ENNReal.ofReal_coe_nnreal]
  refine (hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top).trans_lt ?_
  refine (ENNReal.ofReal_lt_ofReal_iff (ENNReal.coe_pos.1 hδ)).2 ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← hnorm, ← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
  simpa using hlt

end LinearPMap
