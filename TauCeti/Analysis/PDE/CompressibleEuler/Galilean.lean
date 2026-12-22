/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Galilean invariance of the compressible Euler equations

A Galilean transformation of the spacetime `ℝ × E` is an affine map
`φ (t, x) = (t + a₀, R x + t w + a')`, with `R` a linear isometry of space, `w` a boost velocity
and `(a₀, a')` a translation. It acts on fluid fields by
`(ρ, v, s) ↦ (ρ ∘ φ⁻¹, (R v + w) ∘ φ⁻¹, s ∘ φ⁻¹)`: the velocity is rotated and the boost velocity
is added to it. The compressible Euler equations are invariant: the transformed field is a
classical solution on `φ(D)` exactly when the original field is one on `D`.

## Main declarations

* `TauCeti.CompressibleEuler.galileanLinearEquiv`: the linear part `(t, x) ↦ (t, R x + t w)`.
* `TauCeti.CompressibleEuler.galileanEquiv`: the Galilean transformation `φ`.
* `TauCeti.CompressibleEuler.galileanEquiv_symm`: its inverse is the Galilean transformation with
  rotation `R⁻¹` and boost velocity `-R⁻¹ w`.
* `TauCeti.CompressibleEuler.EquationOfState.isSolution_galilean_iff`: Galilean invariance of
  classical solutions.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*.
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti.CompressibleEuler

section Transformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear part `(t, x) ↦ (t, R x + t w)` of a Galilean transformation, with `R` a linear
isometry of space and `w` the boost velocity. -/
def galileanLinearEquiv (R : E ≃ₗᵢ[ℝ] E) (w : E) : (ℝ × E) ≃L[ℝ] ℝ × E :=
  .ofContinuousLinearMap
    ((ContinuousLinearMap.fst ℝ ℝ E).prod
      ((R : E →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ ℝ E) +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight w))
    ((ContinuousLinearMap.fst ℝ ℝ E).prod
      ((R.symm : E →L[ℝ] E).comp
        (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight w)))
    (ContinuousLinearMap.ext fun q ↦ by simp) (ContinuousLinearMap.ext fun q ↦ by simp)

/-- The linear part of a Galilean transformation maps `(t, x)` to `(t, R x + t w)`. -/
@[simp]
theorem galileanLinearEquiv_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (q : ℝ × E) :
    galileanLinearEquiv R w q = (q.1, R q.2 + q.1 • w) := (rfl)

/-- The inverse of the linear part of a Galilean transformation maps `(t, x)` to
`(t, R⁻¹ (x - t w))`. -/
@[simp]
theorem galileanLinearEquiv_symm_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (q : ℝ × E) :
    (galileanLinearEquiv R w).symm q = (q.1, R.symm (q.2 - q.1 • w)) := (rfl)

/-- The Galilean transformation `(t, x) ↦ (t + a₀, R x + t w + a')` of spacetime, with `R` a
linear isometry of space, `w` the boost velocity and `a = (a₀, a')` a spacetime translation. -/
def galileanEquiv (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) : (ℝ × E) ≃ᴬ[ℝ] ℝ × E :=
  (galileanLinearEquiv R w).toContinuousAffineEquiv.trans (.constVAdd ℝ (ℝ × E) a)

/-- A Galilean transformation maps `(t, x)` to `(t + a₀, R x + t w + a')`. -/
@[simp]
theorem galileanEquiv_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (a q : ℝ × E) :
    galileanEquiv R w a q = (q.1 + a.1, R q.2 + q.1 • w + a.2) := by
  change a + galileanLinearEquiv R w q = _
  rw [add_comm]
  rfl

/-- The inverse of a Galilean transformation subtracts the translation and applies the inverse of
the linear part. -/
theorem galileanEquiv_symm_apply_eq (R : E ≃ₗᵢ[ℝ] E) (w : E) (a q : ℝ × E) :
    (galileanEquiv R w a).symm q = (galileanLinearEquiv R w).symm (q - a) := by
  rw [ContinuousAffineEquiv.symm_apply_eq]
  ext <;> simp

/-- **Inverses of Galilean transformations.** The inverse of `(t, x) ↦ (t + a₀, R x + t w + a')`
is the Galilean transformation with rotation `R⁻¹`, boost velocity `-R⁻¹ w` and translation
`(-a₀, a₀ R⁻¹ w - R⁻¹ a')`. -/
theorem galileanEquiv_symm (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    (galileanEquiv R w a).symm =
      galileanEquiv R.symm (-R.symm w) (-a.1, a.1 • R.symm w - R.symm a.2) := by
  ext q
  · simp [galileanEquiv_symm_apply_eq, sub_eq_add_neg]
  · simp only [galileanEquiv_symm_apply_eq, galileanLinearEquiv_symm_apply, galileanEquiv_apply,
      Prod.snd_sub, map_sub, map_smul]
    module

/-- The inverse image of `D` under the inverse of the linear part of a Galilean transformation is
the image of `D` under the transformation, translated back. -/
private theorem neg_vadd_galileanEquiv_image (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E)
    (D : Set (ℝ × E)) :
    -a +ᵥ (galileanEquiv R w a '' D) = (galileanLinearEquiv R w).symm ⁻¹' D := by
  have h : galileanEquiv R w a '' D = a +ᵥ galileanLinearEquiv R w '' D := by
    rw [← image_vadd, image_image]
    exact image_congr fun q _ ↦ Prod.ext (by simp [add_comm]) (by simp [add_comm])
  rw [h, neg_vadd_vadd, ContinuousLinearEquiv.image_eq_preimage_symm]

/-- A Galilean transformation preserves sets of unique differentiability. -/
theorem uniqueDiffOn_galileanEquiv_image {R : E ≃ₗᵢ[ℝ] E} {w : E} {a : ℝ × E} {D : Set (ℝ × E)}
    (hD : UniqueDiffOn ℝ D) : UniqueDiffOn ℝ (galileanEquiv R w a '' D) :=
  hD.image (f' := fun _ ↦ (galileanLinearEquiv R w : (ℝ × E) →L[ℝ] ℝ × E))
    (fun q _ ↦ (((galileanLinearEquiv R w).hasFDerivAt (x := q)).const_add a).hasFDerivWithinAt)
    fun _ _ ↦ (galileanLinearEquiv R w).surjective.denseRange

/-- The derivative of `f ∘ φ⁻¹` within `φ(D)` at `φ q`, for a Galilean transformation `φ`, is the
derivative of `f` within `D` at `q` composed with the inverse of the linear part of `φ`. -/
theorem fderivWithin_comp_galileanEquiv_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (f : ℝ × E → F) {D : Set (ℝ × E)} {q : ℝ × E}
    (hD : UniqueDiffWithinAt ℝ D q) (y : ℝ × E) :
    fderivWithin ℝ (fun r ↦ f ((galileanEquiv R w a).symm r)) (galileanEquiv R w a '' D)
        (galileanEquiv R w a q) y =
      fderivWithin ℝ f D q ((galileanLinearEquiv R w).symm y) := by
  have hqa : (galileanLinearEquiv R w).symm (galileanEquiv R w a q - a) = q := by
    rw [← galileanEquiv_symm_apply_eq, ContinuousAffineEquiv.symm_apply_apply]
  have hu : UniqueDiffWithinAt ℝ ((galileanLinearEquiv R w).symm ⁻¹' D)
      (galileanEquiv R w a q - a) := by
    rw [← ContinuousLinearEquiv.image_eq_preimage_symm,
      (galileanLinearEquiv R w).symm_apply_eq.1 hqa]
    exact (galileanLinearEquiv R w).hasFDerivWithinAt.uniqueDiffWithinAt_of_continuousLinearEquiv
      _ hD
  simp only [galileanEquiv_symm_apply_eq]
  rw [fderivWithin_comp_sub (f := fun r ↦ f ((galileanLinearEquiv R w).symm r)),
    neg_vadd_galileanEquiv_image]
  have h := (galileanLinearEquiv R w).symm.comp_right_fderivWithin (f := f) hu
  rw [hqa] at h
  exact congr($h y)

end Transformation

variable {n : ℕ} {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- The divergence is invariant under conjugation by a linear isometry. -/
private theorem sum_isometry_conj_apply
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∑ i, R (A (R.symm (EuclideanSpace.single i 1))) i = ∑ i, A (EuclideanSpace.single i 1) i := by
  have h₁ := A.trace_eq_sum_inner (EuclideanSpace.basisFun (Fin n) ℝ)
  have h₂ := A.trace_eq_sum_inner ((EuclideanSpace.basisFun (Fin n) ℝ).map R.symm)
  have hR (x y : EuclideanSpace ℝ (Fin n)) : ⟪R.symm x, y⟫ = ⟪x, R y⟫ := by
    rw [← R.inner_map_map, R.apply_symm_apply]
  simp only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, hR,
    EuclideanSpace.inner_single_left, map_one, one_mul] at h₁ h₂
  rw [← h₁, h₂]

namespace EquationOfState

variable {e : EquationOfState}

/-- The Galilean transform of a classical solution on `D` is a classical solution on the image
of `D`. -/
theorem IsSolution.galilean (h : e.IsSolution D U)
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution (galileanEquiv R w a '' D) (fun q ↦
      ((U ((galileanEquiv R w a).symm q)).1, R (U ((galileanEquiv R w a).symm q)).2.1 + w,
        (U ((galileanEquiv R w a).symm q)).2.2)) := by
  set φ := galileanEquiv R w a
  set G := galileanLinearEquiv R w
  have hmaps : MapsTo φ.symm (φ '' D) D := by
    rintro _ ⟨q, hq, rfl⟩
    simpa using hq
  have hD : UniqueDiffOn ℝ (φ '' D) := uniqueDiffOn_galileanEquiv_image h.uniqueDiffOn
  -- The transformed field is `U ∘ φ⁻¹` followed by the affine map `(ρ, v, s) ↦ (ρ, R v + w, s)`.
  have hUφ : ContDiffOn ℝ 1 (fun q ↦ U (φ.symm q)) (φ '' D) := by
    refine h.contDiffOn.comp (ContDiff.contDiffOn ?_) hmaps
    rw [show ⇑φ.symm = fun r ↦ G.symm (r - a) from funext (galileanEquiv_symm_apply_eq R w a)]
    exact G.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hU (q) (hq : q ∈ D) (y : ℝ × EuclideanSpace ℝ (Fin n)) :
      fderivWithin ℝ (fun q ↦ ((U (φ.symm q)).1, R (U (φ.symm q)).2.1 + w, (U (φ.symm q)).2.2))
        (φ '' D) (φ q) y =
        ((fderivWithin ℝ U D q (G.symm y)).1, R (fderivWithin ℝ U D q (G.symm y)).2.1,
          (fderivWithin ℝ U D q (G.symm y)).2.2) := by
    have hφq := mem_image_of_mem φ hq
    have hd := (hUφ.differentiableOn one_ne_zero _ hφq).hasFDerivWithinAt
    have hR := (R.toContinuousLinearEquiv.hasFDerivAt.comp_hasFDerivWithinAt (φ q)
      hd.snd.fst).add_const w
    rw [← fderivWithin_comp_galileanEquiv_symm R w a U (h.uniqueDiffOn q hq) y]
    exact congr($((hd.fst.prodMk (hR.prodMk hd.snd.snd)).fderivWithin (hD _ hφq)) y)
  have hP (q) (hq : q ∈ D) (y : ℝ × EuclideanSpace ℝ (Fin n)) :
      fderivWithin ℝ (fun q ↦ e.pressure ((U (φ.symm q)).1, (U (φ.symm q)).2.2)) (φ '' D) (φ q) y =
        fderivWithin ℝ (fun r ↦ e.pressure ((U r).1, (U r).2.2)) D q (G.symm y) :=
    fderivWithin_comp_galileanEquiv_symm R w a (fun r ↦ e.pressure ((U r).1, (U r).2.2))
      (h.uniqueDiffOn q hq) y
  have hG (v : EuclideanSpace ℝ (Fin n)) : G.symm (1, R v + w) = (1, v) := by simp [G]
  have hG₀ (v : EuclideanSpace ℝ (Fin n)) : G.symm (0, v) = (0, R.symm v) := by simp [G]
  refine ⟨hD, ?_, fun q hq ↦ h.mem_domain _ (hmaps hq), ?_, ?_, ?_⟩
  · exact hUφ.fst.prodMk
      (((R.contDiff.comp_contDiffOn hUφ.snd.fst).add contDiffOn_const).prodMk hUφ.snd.snd)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [hU q hq, φ.symm_apply_apply, hG, hG₀, h.mass q hq]
    congr 1
    exact (sum_isometry_conj_apply R ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((fderivWithin ℝ U D q).comp
        (ContinuousLinearMap.inr ℝ ℝ _)))).toLinearMap).symm
  · rintro _ ⟨q, hq, rfl⟩ y
    simp only [hU q hq, hP q hq, φ.symm_apply_apply, hG, hG₀, ← h.momentum q hq]
    rw [← R.inner_map_map _ (R.symm y), R.apply_symm_apply]
  · rintro _ ⟨q, hq, rfl⟩
    simp only [hU q hq, φ.symm_apply_apply, hG, h.entropy q hq]

/-- **Galilean invariance of the compressible Euler equations.** For the Galilean transformation
`φ (t, x) = (t + a₀, R x + t w + a')`, the field `(ρ ∘ φ⁻¹, (R v + w) ∘ φ⁻¹, s ∘ φ⁻¹)` is a
classical solution on `φ(D)` exactly when `(ρ, v, s)` is one on `D`. -/
theorem isSolution_galilean_iff
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution (galileanEquiv R w a '' D) (fun q ↦
      ((U ((galileanEquiv R w a).symm q)).1, R (U ((galileanEquiv R w a).symm q)).2.1 + w,
        (U ((galileanEquiv R w a).symm q)).2.2)) ↔ e.IsSolution D U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.galilean R w a⟩
  have h' := h.galilean R.symm (-R.symm w) (-a.1, a.1 • R.symm w - R.symm a.2)
  rw [← galileanEquiv_symm] at h'
  simpa [-galileanEquiv_apply] using h'

end EquationOfState

end TauCeti.CompressibleEuler
