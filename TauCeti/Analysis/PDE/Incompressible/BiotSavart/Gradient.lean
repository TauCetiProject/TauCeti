/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.PDE.Regularity.DivCurl
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The gradient of a solenoidal field in terms of its vorticity

Let `E` be a finite-dimensional real inner product space, and let `u ∈ L²(E; E)` be solenoidal with
weak derivative `U ∈ L²`, so that `u ∈ H¹_σ`. Its vorticity tensor is `Ω = U - U†`, with entries
`Ωⱼₐ = ∂ₐuⱼ - ∂ⱼuₐ` in an orthonormal basis. Since `div u = 0`, `Δuⱼ = ∑ₐ ∂ₐ Ωⱼₐ`, so the
derivative of `u` is recovered from `Ω` by operators of order zero:

`∂ₖuⱼ = ∂ₖ Δ⁻¹ ∑ₐ ∂ₐ Ωⱼₐ = -∑ₐ Rₖ Rₐ Ωⱼₐ`,

where `Rₖ` is the Riesz transform with symbol `-i ξₖ / ‖ξ‖`. On the Fourier side this is the
identity `ξₖ ûⱼ = ∑ₐ (ξₖ ξₐ / ‖ξ‖²) (ξₐ ûⱼ - ξⱼ ûₐ)`, which holds because `∑ₐ ξₐ ûₐ = 0`.

The Riesz transforms are bounded on `Lᵖ` for `1 < p < ∞`, so the gradient of a solenoidal field
is controlled by its vorticity in every such `Lᵖ`:

`‖∇u‖_p ≤ C ‖Ω‖_p`,

with `C` depending only on `E` and `p`. In particular `∇u ∈ Lᵖ` whenever `Ω ∈ Lᵖ`. The hypothesis
`u ∈ L²` excludes the nonzero linear fields `u x = A x` with `A` symmetric and traceless, which are
solenoidal and irrotational. The Riesz transforms are not bounded on `L^∞`; at `p = ∞` the
corresponding estimate is the logarithmic one of Beale, Kato and Majda
(`TauCeti.exists_lpNorm_weakFDeriv_top_le_mul_posLog`).

Both results are the case `div u = 0` of the div–curl identity and estimate for one-forms
(`TauCeti.HasWeakFDerivOn.compLp_eq_neg_rieszTransform_sub_sum_rieszTransform` and
`TauCeti.exists_eLpNorm_weakFDeriv_le_eLpNorm_sum_add_eLpNorm_sub_flip`), applied to the one-form
`x ↦ ⟪u x, ·⟫`, whose exterior derivative is `⟪Ω ·, ·⟫`.

Pointwise norms of operators are operator norms. Entries of real fields are regarded as complex
functions, so that the Riesz transforms act on them.

## Main statements

* `TauCeti.IsSolenoidalOn.compLp_weakFDeriv_eq_neg_sum_rieszTransform`: the identity
  `⟪e, U v⟫ = -∑ₖ R_v Rₖ ⟪e, Ω bₖ⟫` for an orthonormal basis `bₖ` and vectors `e`, `v`.
* `TauCeti.exists_eLpNorm_weakFDeriv_le_eLpNorm_sub_adjoint`: the bound
  `‖U‖_p ≤ C ‖U - U†‖_p` for `1 < p < ∞`.
* `TauCeti.IsSolenoidalOn.memLp_weakFDeriv_of_memLp_sub_adjoint`: `U ∈ Lᵖ` whenever `U - U† ∈ Lᵖ`.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Chapter 2 (the Biot–Savart law, and the velocity gradient as a singular integral
  of the vorticity).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press (1970), Chapter III, §1 (the Riesz transforms on `Lᵖ`).
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal FourierTransform InnerProductSpace RealInnerProductSpace Real

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]
  {u : Lp E 2 (volume : Measure E)} {U : E → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Postcomposition with `innerSL ℝ` preserves operator norms. -/
private theorem norm_innerSL_comp (T : E →L[ℝ] E) :
    ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) ∘L T‖ = ‖T‖ :=
  opNorm_ext _ _ fun v ↦ innerSL_apply_norm ℝ (T v)

/-- Postcomposition with `innerSL ℝ` is an isometry `(E →L[ℝ] E) → (E →L[ℝ] E →L[ℝ] ℝ)`, so it
preserves `Lᵖ` norms of operator fields. -/
private theorem eLpNorm_innerSL_comp (Ω : E → E →L[ℝ] E) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) ∘L Ω x) p volume = eLpNorm Ω p volume :=
  Isometry.eLpNorm_comp_of_map_zero
    (f := fun T : E →L[ℝ] E ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) ∘L T)
    (AddMonoidHomClass.isometry_of_norm (compL ℝ E E (E →L[ℝ] ℝ) (innerSL ℝ)) norm_innerSL_comp)
    (comp_zero _) Ω p volume

/-- The field `x ↦ ⟪U x ·, ·⟫` of bilinear forms is in `Lᵖ` with the operator field `U`. -/
private theorem memLp_innerSL_comp {p : ℝ≥0∞} (hU : MemLp U p volume) :
    MemLp (fun x ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) ∘L U x) p volume :=
  hU.congr_norm (F := E →L[ℝ] E →L[ℝ] ℝ)
    ((continuous_const.clm_comp continuous_id).comp_aestronglyMeasurable hU.aestronglyMeasurable)
    (.of_forall fun x ↦ (norm_innerSL_comp (U x)).symm)

/-- The divergence of a solenoidal field, in the coordinates of an orthonormal basis: the trace
`∑ₖ ⟪bₖ, U bₖ⟫` of its weak derivative vanishes almost everywhere. -/
private theorem IsSolenoidalOn.ae_sum_inner_weakFDeriv_eq_zero (hdiv : IsSolenoidalOn volume ⊤ u)
    (hU : HasWeakFDerivOn volume ⊤ u U) (b : OrthonormalBasis ι ℝ E) :
    ∀ᵐ x, ∑ k, ⟪b k, U x (b k)⟫ = 0 := by
  have h := hU.hasWeakDivergenceOn.ae_eq (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hdiv)
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [LinearMap.trace_eq_sum_inner _ b] at hx
  exact hx

/-- **The derivative of a solenoidal field in terms of its vorticity.** Let `u ∈ L²(E; E)` be
solenoidal with weak derivative `U ∈ L²`. For every orthonormal basis `bₖ` and all vectors `e` and
`v`, the entry `⟪e, U v⟫ = ∂_v ⟪e, u⟫` is `-∑ₖ R_v Rₖ ⟪e, Ω bₖ⟫`, where `Ω = U - U†` has entries
`⟪e, Ω bₖ⟫ = ⟪e, U bₖ⟫ - ⟪bₖ, U e⟫`. For `e = bⱼ` and `v = bₖ` this is `∂ₖuⱼ = -∑ₐ Rₖ Rₐ Ωⱼₐ`.
The entries are regarded as complex functions.

This is the div–curl identity
`TauCeti.HasWeakFDerivOn.compLp_eq_neg_rieszTransform_sub_sum_rieszTransform` for the one-form
`x ↦ ⟪u x, ·⟫`, whose divergence vanishes. -/
theorem IsSolenoidalOn.compLp_weakFDeriv_eq_neg_sum_rieszTransform
    (hdiv : IsSolenoidalOn volume ⊤ u) (hU : HasWeakFDerivOn volume ⊤ u U)
    (hU₂ : MemLp U 2 volume) (b : OrthonormalBasis ι ℝ E) (e v : E) :
    ((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E v).compLp (hU₂.toLp U) =
      -∑ k, rieszTransform ℂ v (rieszTransform ℂ (b k)
        (((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E (b k)).compLp (hU₂.toLp U) -
          ((Complex.ofRealCLM ∘L innerSL ℝ (b k)) ∘L apply ℝ E e).compLp (hU₂.toLp U))) := by
  -- The one-form `x ↦ ⟪u x, ·⟫` and its derivative `x ↦ ⟪U x ·, ·⟫`.
  have hu' : MemLp (fun x ↦ innerSL ℝ (u x)) 2 volume := (innerSL ℝ).comp_memLp' (Lp.memLp u)
  have hU'₂ := memLp_innerSL_comp hU₂
  have hentry (w y : E) : ((Complex.ofRealCLM ∘L ContinuousLinearMap.id ℝ ℝ ∘L apply ℝ ℝ w) ∘L
      apply ℝ (E →L[ℝ] ℝ) y).compLp (𝕜 := ℝ) (𝕜' := ℝ)
        (MemLp.toLp (E := E →L[ℝ] E →L[ℝ] ℝ) _ hU'₂) =
      ((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E y).compLp (hU₂.toLp U) := by
    apply Lp.ext
    filter_upwards [((Complex.ofRealCLM ∘L ContinuousLinearMap.id ℝ ℝ ∘L apply ℝ ℝ w) ∘L
        apply ℝ (E →L[ℝ] ℝ) y).coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
        (MemLp.toLp (E := E →L[ℝ] E →L[ℝ] ℝ) _ hU'₂),
      ((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E y).coeFn_compLp (hU₂.toLp U),
      MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] ℝ) hU'₂, hU₂.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    exact congrArg Complex.ofReal (real_inner_comm (U x y) w).symm
  -- The divergence term vanishes.
  have hzero : ∑ k, ((Complex.ofRealCLM ∘L innerSL ℝ (b k)) ∘L apply ℝ E (b k)).compLp
      (hU₂.toLp U) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k ↦
        ((Complex.ofRealCLM ∘L innerSL ℝ (b k)) ∘L apply ℝ E (b k)).compLp (hU₂.toLp U),
      ae_all_iff.2 fun k ↦ ((Complex.ofRealCLM ∘L innerSL ℝ (b k)) ∘L apply ℝ E (b k)).coeFn_compLp
        (hU₂.toLp U), hU₂.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure E),
      hdiv.ae_sum_inner_weakFDeriv_eq_zero hU b] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, Finset.sum_apply, h₂, h₄]
    simp [h₃, ← Complex.ofReal_sum, h₅]
  have h := (hU.clm_comp (innerSL ℝ)).compLp_eq_neg_rieszTransform_sub_sum_rieszTransform hu' hU'₂
    b (.id ℝ ℝ) v e
  simpa only [hentry, hzero, map_zero, neg_zero, zero_sub] using h

/-- **The `Lᵖ` bound for the gradient of a solenoidal field by its vorticity.** For
`1 < p < ∞` there is a constant `C`, depending only on `E` and `p`, such that every solenoidal
`u ∈ L²(E; E)` with weak derivative `U ∈ L²` satisfies `‖U‖_p ≤ C ‖U - U†‖_p`. The pointwise
norms are operator norms.

This is the div–curl estimate
`TauCeti.exists_eLpNorm_weakFDeriv_le_eLpNorm_sum_add_eLpNorm_sub_flip` for the one-form
`x ↦ ⟪u x, ·⟫`, whose divergence vanishes. -/
theorem exists_eLpNorm_weakFDeriv_le_eLpNorm_sub_adjoint {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {u : Lp E 2 (volume : Measure E)} {U : E → E →L[ℝ] E},
      IsSolenoidalOn volume ⊤ u → HasWeakFDerivOn volume ⊤ u U → MemLp U 2 volume →
      eLpNorm U p volume ≤ C * eLpNorm (fun x ↦ U x - adjoint (U x)) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakFDeriv_le_eLpNorm_sum_add_eLpNorm_sub_flip (E := E)
    (V := ℝ) (ι := Fin (Module.finrank ℝ E)) hp hp_top
  refine ⟨C, fun {u U} hdiv hU hU₂ ↦ ?_⟩
  set b := stdOrthonormalBasis ℝ E
  have h := hC b ((innerSL ℝ).comp_memLp' (Lp.memLp u)) (hU.clm_comp (innerSL ℝ))
    (memLp_innerSL_comp hU₂)
  -- The divergence term vanishes, and the exterior derivative is `⟪(U - U†) ·, ·⟫`.
  have hdiv0 : eLpNorm (fun x ↦ ∑ k, ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) ∘L U x) (b k) (b k)) p
      volume = 0 := by
    refine (eLpNorm_congr_ae ?_).trans (eLpNorm_zero (ε := ℝ))
    filter_upwards [hdiv.ae_sum_inner_weakFDeriv_eq_zero hU b] with x hx
    exact (Finset.sum_congr rfl fun k _ ↦ real_inner_comm (b k) (U x (b k))).trans hx
  rw [hdiv0, zero_add] at h
  refine (eLpNorm_innerSL_comp U p).symm.trans_le (h.trans_eq ?_)
  rw [← eLpNorm_innerSL_comp _ p]
  congr 2
  funext x
  ext v w
  change ⟪U x v, w⟫ - ⟪U x w, v⟫ = ⟪(U x - adjoint (U x)) v, w⟫
  rw [sub_apply, inner_sub_left, adjoint_inner_left, real_inner_comm v (U x w)]

/-- **The gradient of a solenoidal field is in `Lᵖ` when its vorticity is.** For `1 < p < ∞`, if
`u ∈ L²(E; E)` is solenoidal with weak derivative `U ∈ L²` and `U - U† ∈ Lᵖ`, then `U ∈ Lᵖ`. -/
theorem IsSolenoidalOn.memLp_weakFDeriv_of_memLp_sub_adjoint {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) (hdiv : IsSolenoidalOn volume ⊤ u) (hU : HasWeakFDerivOn volume ⊤ u U)
    (hU₂ : MemLp U 2 volume) (hΩ : MemLp (fun x ↦ U x - adjoint (U x)) p volume) :
    MemLp U p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakFDeriv_le_eLpNorm_sub_adjoint (E := E) hp hp_top
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
    ((hC hdiv hU hU₂).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hΩ.eLpNorm_lt_top))

end TauCeti
