/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Normed.Operator.Extend

/-!
# Continuous linear maps given on a dense range of vectors

Let `e` be a family of vectors with dense range in a normed space. The operator norm of a continuous
semilinear map is determined by its values on `e`, and so are its values on all vectors, with an
error estimate. An additive map along an additive `e` which is bounded by the norm extends to a
continuous real-linear map. In contrast to `LinearMap.extendOfBound`, which is used for the proof,
the source is only an additive group while the extension is linear over the reals.

## Main results

* `AddMonoidHom.exists_continuousLinearMap_of_denseRange`: an additive map `u` with
  `‖u d‖ ≤ C * ‖e d‖`, for an additive map `e` with dense range in a real normed space, is the
  composition with `e` of a continuous real-linear map of norm at most `C`.
* `ContinuousLinearMap.opNorm_le_of_denseRange`,
  `ContinuousLinearMap.opENorm_eq_iSup_of_denseRange`: the operator norm is determined by the values
  on a dense range of vectors.
* `ContinuousLinearMap.eq_apply_of_denseRange`: a vector `v` with `‖v - f (e i)‖ ≤ C * ‖x - e i‖`
  for a dense range of vectors `e i` is `f x`.
-/

public section

/-- An additive map `u` which is bounded by `C` times the norm along an additive map `e` with dense
range in a real normed space extends along `e` to a continuous real-linear map of norm at most
`C`. -/
theorem AddMonoidHom.exists_continuousLinearMap_of_denseRange {D W F : Type*} [AddCommGroup D]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {e : D →+ W} (he : DenseRange e) (u : D →+ F) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ d, ‖u d‖ ≤ C * ‖e d‖) : ∃ f : W →L[ℝ] F, ‖f‖ ≤ C ∧ ∀ d, f (e d) = u d := by
  obtain ⟨f, hf, hfe⟩ : ∃ f : W →L[ℤ] F, (∀ w, ‖f w‖ ≤ C * ‖w‖) ∧ ∀ d, f (e d) = u d :=
    ⟨u.toIntLinearMap.extendOfBound e.toIntLinearMap C hu,
      LinearMap.norm_extendOfBound_apply_le u.toIntLinearMap e.toIntLinearMap C hu he,
      LinearMap.extendOfBound_apply u.toIntLinearMap e.toIntLinearMap C hu he⟩
  exact ⟨f.toLinearMap.toAddMonoidHom.toRealLinearMap f.continuous,
    ContinuousLinearMap.opNorm_le_bound _ hC hf, hfe⟩

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {ι : Type*} {e : ι → E}

section Seminormed

variable [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- A bound for a continuous semilinear map on a dense range of vectors is a bound for its operator
norm. -/
theorem opNorm_le_of_denseRange (f : E →SL[σ₁₂] F) (he : DenseRange e) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖f (e i)‖ ≤ C * ‖e i‖) : ‖f‖ ≤ C :=
  f.opNorm_le_bound hC fun x ↦ he.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) h

/-- The operator norm of a continuous semilinear map is the supremum of the ratios `‖f v‖ / ‖v‖`
over a dense range of vectors `v`, for instance over the values of a surjective family. -/
theorem opENorm_eq_iSup_of_denseRange [RingHomIsometric σ₁₂] (f : E →SL[σ₁₂] F)
    (he : DenseRange e) : ‖f‖ₑ = ⨆ i, ‖f (e i)‖ₑ / ‖e i‖ₑ := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.div_le_of_le_mul (f.le_opENorm _))
  by_cases htop : ⨆ i, ‖f (e i)‖ₑ / ‖e i‖ₑ = ⊤
  · exact htop ▸ le_top
  rw [← ENNReal.ofReal_toReal htop, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (f.opNorm_le_of_denseRange he ENNReal.toReal_nonneg fun i ↦ ?_)
  by_cases hi : ‖e i‖ = 0
  · simpa [hi] using f.le_opNorm (e i)
  rw [← div_le_iff₀ ((norm_nonneg _).lt_of_ne' hi), ← toReal_eNorm, ← toReal_eNorm,
    ← ENNReal.toReal_div]
  exact ENNReal.toReal_mono htop (le_iSup (fun i ↦ ‖f (e i)‖ₑ / ‖e i‖ₑ) i)

end Seminormed

/-- A vector `v` with `‖v - f (e i)‖ ≤ C * ‖x - e i‖` for a dense range of vectors `e i` is
`f x`. -/
theorem eq_apply_of_denseRange [NormedAddCommGroup F] [NormedSpace 𝕜₂ F] (f : E →SL[σ₁₂] F)
    (he : DenseRange e) {C : ℝ} {v : F} {x : E} (h : ∀ i, ‖v - f (e i)‖ ≤ C * ‖x - e i‖) :
    v = f x := by
  have hx : ‖v - f x‖ ≤ C * ‖x - x‖ := he.induction_on (p := fun y ↦ ‖v - f y‖ ≤ C * ‖x - y‖) x
    (isClosed_le (by fun_prop) (by fun_prop)) h
  rwa [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hx

end ContinuousLinearMap
