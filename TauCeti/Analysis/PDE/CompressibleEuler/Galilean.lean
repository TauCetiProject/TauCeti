/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Galilean
public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Trace.EuclideanSpace
import TauCeti.Topology.Algebra.ContinuousAffineEquiv

/-!
# Galilean invariance of the compressible Euler equations

A Galilean transformation of the spacetime `ℝ × E` is an affine map
`φ (t, x) = (t + a₀, R x + t w + a')`, with `R` a linear isometry of space, `w` a boost velocity
and `(a₀, a')` a translation. It acts on fluid fields by
`(ρ, v, s) ↦ (ρ ∘ φ⁻¹, (R v + w) ∘ φ⁻¹, s ∘ φ⁻¹)`: the velocity is rotated and the boost velocity
is added to it. The compressible Euler equations are invariant: the transformed field is a
classical solution on `φ(D)` exactly when the original field is one on `D`.

The transformations themselves, `TauCeti.galileanEquiv`, are defined in
`TauCeti.Analysis.Normed.Affine.Galilean`, and derivatives of transported fields are computed in
`TauCeti.Analysis.Calculus.FDeriv.Galilean`. The divergence of the transformed velocity is the
trace of a conjugate of the spatial derivative of `v`, so it is unchanged.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.isSolution_galilean_iff`: Galilean invariance of
  classical solutions.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.comp_sub`: spacetime translates of
  classical solutions, in particular translates by the elements of a period lattice.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*.
-/

public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ} {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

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
    rw [show ⇑φ.symm = fun r ↦ G.symm (r - a) from funext (galileanEquiv_symm_apply R w a)]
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
    -- The divergence is the trace of the spatial derivative of `v`, and conjugating it by `R`
    -- leaves the trace unchanged.
    have hA := LinearMap.trace_conj' ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((fderivWithin ℝ U D q).comp
        (ContinuousLinearMap.inr ℝ ℝ _)))).toLinearMap R.toLinearEquiv
    rw [LinearMap.trace_eq_sum_apply_euclideanSpace_single,
      LinearMap.trace_eq_sum_apply_euclideanSpace_single] at hA
    simpa [LinearEquiv.conj_apply] using hA.symm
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
  simpa [-galileanEquiv_apply, -galileanEquiv_symm_apply] using h'

/-- The translate `q ↦ U (q - a)` of a classical solution on `D` by a spacetime vector `a` is a
classical solution on `a +ᵥ D`. Spatial translates by the elements of a period lattice are the
case `a = (0, λ)`. This is the Galilean transformation without rotation and boost. -/
theorem IsSolution.comp_sub (h : e.IsSolution D U) (a : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.IsSolution (a +ᵥ D) (fun q ↦ U (q - a)) := by
  have h' := h.galilean (.refl ℝ _) 0 a
  rw [galileanEquiv_refl_zero, ContinuousAffineEquiv.coe_constVAdd, image_vadd] at h'
  simpa [neg_add_eq_sub] using h'

end EquationOfState

end TauCeti.CompressibleEuler
