/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic
public import TauCeti.Geometry.Manifold.VectorField.Zero.Index
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph

/-!
# The zeros of an adapted pseudo-gradient

Let `X` be a pseudo-gradient adapted to `f : M → ℝ`. Its zeros are the critical points of `f`, and
near such a point `x` it is, in the coordinates of a Morse chart, the linear field
`z ↦ (-wᵢ zᵢ)ᵢ`, where `wᵢ = ±1` and the number of negative weights `wᵢ` is the Morse index `k`. So
every zero of `X` is nondegenerate, and its index as a zero of a vector field is the sign
`(-1) ^ (n - k)` of the determinant `∏ᵢ (-wᵢ)`, where `n` is the dimension of `M`
(`TauCeti.IsAdaptedPseudoGradient.zeroSign_eq`). The exponent is `n - k` and not `k` because `X`
points in the direction of descent of `f`, like the negative gradient.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.zeroDet_eq_prod`: the determinant of `X` at a zero.
* `TauCeti.IsAdaptedPseudoGradient.zeroDet_ne_zero`: the zeros of `X` are nondegenerate.
* `TauCeti.IsAdaptedPseudoGradient.zeroSign_eq`: the index of a zero of `X`.
* `TauCeti.IsAdaptedPseudoGradient.finite_criticalPoints`: on a closed manifold, `f` has finitely
  many critical points.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the index of a nondegenerate zero).
-/

public section

open Filter Function Module Set Topology VectorField
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}

namespace IsAdaptedPseudoGradient

/-- **The determinant of an adapted pseudo-gradient at a critical point** is the product of the
numbers `-wᵢ`, for the weights `wᵢ` of a Morse chart in which the field is `z ↦ (-wᵢ zᵢ)ᵢ`. -/
theorem zeroDet_eq_prod (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) :
    zeroDet 𝓘(ℝ, E) X x = ∏ i, -φ.weight i := by
  have := φ.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  let D : (Fin (finrank ℝ E) → ℝ) →ₗ[ℝ] Fin (finrank ℝ E) → ℝ :=
    Matrix.toLin' (Matrix.diagonal fun i ↦ -φ.weight i)
  let A : E →ₗ[ℝ] E := φ.coord.symm.toLinearMap ∘ₗ D ∘ₗ φ.coord.toLinearMap
  have h0 : (0 : E) ∈ φ.toChart.target := φ.apply_self ▸ φ.toChart.map_source φ.mem_source
  have hdiff (z : E) (hz : z ∈ φ.toChart.target) :
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ.toChart.symm z :=
    φ.toChart.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas φ.mem_maximalAtlas_one hz
  -- Read in the chart, the field is the linear map `A`.
  have hA : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm X =ᶠ[𝓝 0] A.toContinuousLinearMap := by
    filter_upwards [φ.toChart.open_target.mem_nhds h0] with z hz
    have h₁ := (hdiff z hz).mfderiv_mpullback_apply one_ne_zero X
    have h₂ := congrArg (fun L : E →L[ℝ] E ↦ L (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm X z))
      ((mdifferentiable_of_mem_maximalAtlas φ.mem_maximalAtlas_one).comp_symm_deriv hz)
    have h₃ := hφ _ (φ.toChart.map_target hz)
    rw [← h₁, φ.toChart.right_inv hz] at h₃
    refine (φ.coord.symm_apply_apply _).symm.trans (congrArg φ.coord.symm ?_)
    refine (congrArg φ.coord h₂.symm).trans (h₃.trans ?_)
    funext i
    simp [D, Matrix.mulVec_diagonal]
  have hdet := zeroDet_mpullback (V := X) (hdiff 0 h0)
    (hX.contMDiff.mdifferentiable (by simp) _)
    (by rw [φ.toChart_symm_zero]; exact hX.eq_zero_of_mfderiv_eq_zero hx)
  rw [φ.toChart_symm_zero, zeroDet_modelSpace] at hdet
  have hfd : fderiv ℝ (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm X) 0 = A.toContinuousLinearMap := by
    rw [hA.fderiv_eq]
    exact A.toContinuousLinearMap.fderiv
  rw [← hdet, hfd]
  have hconj := LinearMap.det_conj D φ.coord.symm
  rw [LinearEquiv.symm_symm] at hconj
  rw [LinearMap.coe_toContinuousLinearMap]
  exact hconj.trans (by simp [D, Matrix.det_diagonal])

/-- **The zeros of an adapted pseudo-gradient are nondegenerate.** -/
theorem zeroDet_ne_zero (hX : IsAdaptedPseudoGradient f X)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) : zeroDet 𝓘(ℝ, E) X x ≠ 0 := by
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart x hx
  rw [hX.zeroDet_eq_prod φ hφ hx]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ neg_ne_zero.2 (φ.weight_ne_zero i)

/-- **The index of a zero of an adapted pseudo-gradient.** At a critical point `x` of `f` of Morse
index `k`, on a manifold of dimension `n`, the index of `X` is `(-1) ^ (n - k)`. -/
theorem zeroSign_eq (hX : IsAdaptedPseudoGradient f X)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) :
    zeroSign 𝓘(ℝ, E) X x = (-1) ^ (finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f x) := by
  classical
  obtain ⟨φ, hφ⟩ := hX.exists_morseChart x hx
  have hcard : (Finset.univ.filter fun i ↦ ¬φ.weight i < 0).card =
      finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f x := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ φ.weight i < 0)
    have h' : (Finset.univ.filter fun i ↦ φ.weight i < 0).card =
        manifoldMorseIndex 𝓘(ℝ, E) f x := by
      rw [← φ.ncard_weight_neg, ← Set.ncard_coe_finset]
      simp
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  -- The factors `-wᵢ` are `1` at the negative weights and `-1` at the others.
  have hneg : ∏ i with φ.weight i < 0, -φ.weight i = 1 := Finset.prod_eq_one fun i hi ↦ by
    have hi := (Finset.mem_filter.1 hi).2
    rcases φ.weight_eq_neg_one_or_eq_one i with h | h
    · simp [h]
    · norm_num [h] at hi
  have hpos : ∏ i with ¬φ.weight i < 0, -φ.weight i =
      (-1) ^ (finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f x) :=
    hcard ▸ Finset.prod_eq_pow_card fun i hi ↦ by
      have hi := (Finset.mem_filter.1 hi).2
      rcases φ.weight_eq_neg_one_or_eq_one i with h | h
      · norm_num [h] at hi
      · rw [h]
  have hprod : zeroDet 𝓘(ℝ, E) X x =
      (-1) ^ (finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f x) := by
    rw [hX.zeroDet_eq_prod φ hφ hx, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i ↦ φ.weight i < 0), hneg, hpos, one_mul]
  simp [zeroSign_eq_sign (hX.zeroDet_ne_zero hx), hprod, sign_pow]

/-- A function on a closed manifold with an adapted pseudo-gradient has finitely many critical
points: they are the zeros of the pseudo-gradient, which are nondegenerate. -/
theorem finite_criticalPoints [FiniteDimensional ℝ E] [CompactSpace M]
    (hX : IsAdaptedPseudoGradient f X) :
    (criticalPoints 𝓘(ℝ, E) f).Finite := by
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  refine (finite_setOf_eq_zero_of_zeroDet_ne_zero (hX.contMDiff.mdifferentiable (by simp))
    fun x hx ↦ hX.zeroDet_ne_zero (hX.eq_zero_iff.1 hx)).subset fun x hx ↦ ?_
  exact hX.eq_zero_of_mfderiv_eq_zero (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)

end IsAdaptedPseudoGradient

end TauCeti
