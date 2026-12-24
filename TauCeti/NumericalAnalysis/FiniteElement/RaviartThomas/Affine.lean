/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Interpolation
import TauCeti.Geometry.Euclidean.Volume.Affine
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Affine transport of the Raviart–Thomas interpolant

For an affine equivalence `e` with linear part `J`, the pullback of a field `u` is
`x ↦ J⁻¹ (u (e x))`. This is the contravariant Piola pullback up to a constant
determinant factor, which cancels by linearity of interpolation.

The pullback preserves the shape space and transports the defining moments.
Consequently one can estimate the interpolant on a physical cell by interpolating
on a single reference simplex. The distinction between normal and tangential
components matters here. Each normal component scales by a height ratio, whereas
the cell tests transform by the adjoint of the inverse linear part.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Chapters 14 and 23 (Raviart–Thomas elements and bounded
  commuting projections).
-/

public section

open Affine MeasureTheory Module MvPolynomial Set TauCeti
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {k d : ℕ}

local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℝ κ

/-- The contravariant affine pullback, omitting the constant determinant factor,
carries Raviart–Thomas fields to Raviart–Thomas fields of the same order. -/
theorem AffineEquiv.exists_raviartThomas_pullback (e : E ≃ᵃ[ℝ] F)
    {v : κ → MvPolynomial κ ℝ} (hv : v ∈ raviartThomas κ ℝ k) :
    ∃ w ∈ raviartThomas ι ℝ k, ∀ x : E,
      WithLp.toLp 2 (fun i ↦ polynomialEvalₗ ι (w i) x) =
        e.linear.symm (WithLp.toLp 2 fun j ↦ polynomialEvalₗ κ (v j) (e x)) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_raviartThomas.mp hv
  let P (x : E) : F := WithLp.toLp 2 fun j ↦ polynomialEvalₗ κ (p j) (e x)
  let Q := polynomialEvalₗ κ q ∘ e
  have hP (j : κ) : (fun x ↦ P x j) ∈ polynomialsDegLE ι k :=
    comp_affineMap_mem_polynomialsDegLE ((polynomialEvalₗ_mem_polynomialsDegLE_iff κ k
      (p j)).mpr (mem_polyFieldsTotalDegreeLE.mp hp j)) e.toAffineMap
  have hQ : Q ∈ polynomialsDegLE ι k :=
    comp_affineMap_mem_polynomialsDegLE
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff κ k q).mpr hq.totalDegree_le) e.toAffineMap
  -- Translation contributes only a polynomial of degree at most k.
  have h (i : ι) : (fun x ↦ e.linear.symm (P x) i + e.linear.symm (e 0) i * Q x) ∈
      polynomialsDegLE ι k := by
    have hlin := e.linear.symm.toLinearMap.toAffineMap.apply_mem_polynomialsDegLE_one i
    exact add_mem (by simpa only [one_mul, LinearMap.coe_toAffineMap, Function.comp_def,
      LinearEquiv.coe_toLinearMap] using comp_mem_polynomialsDegLE hlin hP)
      ((polynomialsDegLE ι k).smul_mem (e.linear.symm (e 0) i) hQ)
  choose r hr her using fun i ↦ (mem_polynomialsDegLE_iff ι).mp (h i)
  obtain ⟨s, hs, hes⟩ := (mem_polynomialsDegLE_iff ι).mp hQ
  refine ⟨r + xMul s, add_mem (polyFieldsTotalDegreeLE_le_raviartThomas k
    (mem_polyFieldsTotalDegreeLE.mpr hr)) (xMul_mem_raviartThomas_of_totalDegree_le hs), ?_⟩
  intro x
  have he : e x = e.linear x + e 0 := by
    simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : E) x
  have hv : WithLp.toLp 2 (fun j ↦ polynomialEvalₗ κ ((p + xMul q) j) (e x)) =
      P x + Q x • e x := by
    ext j
    simp [P, Q, xMul_apply, mul_comm]
  rw [hv, map_add, map_smul, he, map_add, LinearEquiv.symm_apply_apply]
  ext i
  simp only [Pi.add_apply, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, her,
    xMul_apply]
  have hsx := congrFun hes x
  simp only [polynomialEvalₗ_apply, map_mul, eval_X] at hsx ⊢
  rw [hsx]
  ring

namespace Affine.Simplex

variable [NeZero d] (K : Simplex ℝ (EuclideanSpace ℝ ι) d)
  (L : Simplex ℝ (EuclideanSpace ℝ κ) d)
  (e : EuclideanSpace ℝ ι ≃ᵃ[ℝ] EuclideanSpace ℝ κ)
  (he : K.map e.toAffineMap (by rw [AffineEquiv.coe_toAffineMap]; exact e.injective) = L)
  (hK : affineSpan ℝ (range K.points) = ⊤)

include he hK in
private theorem pullback_facet_moment {u v : F → F}
    (h : ∀ i, ∀ q ∈ restrictTotalDegree κ ℝ k,
      (∫ y in (L.faceOpposite i).closedInterior,
        ⟪u y, L.facetNormal i⟫ * polynomialEvalₗ κ q y ∂μHE[d - 1]) =
      ∫ y in (L.faceOpposite i).closedInterior,
        ⟪v y, L.facetNormal i⟫ * polynomialEvalₗ κ q y ∂μHE[d - 1])
    (i : Fin (d + 1)) (q : MvPolynomial ι ℝ) (hq : q ∈ restrictTotalDegree ι ℝ k) :
    (∫ x in (K.faceOpposite i).closedInterior,
      ⟪e.linear.symm (u (e x)), K.facetNormal i⟫ * polynomialEvalₗ ι q x ∂μHE[d - 1]) =
    ∫ x in (K.faceOpposite i).closedInterior,
      ⟪e.linear.symm (v (e x)), K.facetNormal i⟫ * polynomialEvalₗ ι q x ∂μHE[d - 1] := by
  obtain ⟨r, hr, her⟩ := (mem_polynomialsDegLE_iff κ).mp (comp_affineMap_mem_polynomialsDegLE
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k q).mpr
      ((mem_restrictTotalDegree ι k q).mp hq)) e.symm.toAffineMap)
  have hface : (L.faceOpposite i).closedInterior = e '' (K.faceOpposite i).closedInterior := by
    rw [← he, faceOpposite_map, closedInterior_map, AffineEquiv.coe_toAffineMap]
  have hm := h i r ((mem_restrictTotalDegree κ k r).mpr hr)
  rw [hface, ← (K.faceOpposite i).setIntegral_comp_affineEquiv_eq_iff e] at hm
  have hn (z : F) : ⟪e.linear.symm z, K.facetNormal i⟫ =
      (K.height i / L.height i) * ⟪z, L.facetNormal i⟫ := by
    have hp (j) : e.toAffineMap (K.points j) = L.points j := by
      rw [← he, map_points, Function.comp_apply]
    have hv : e.linear.symm z ∈ vectorSpan ℝ (range K.points) := by
      rw [← direction_affineSpan, hK, AffineSubspace.direction_top]
      exact Submodule.mem_top
    have hn := K.inner_linear_facetNormal_div_height L e.toAffineMap hp i hv
    simp only [AffineEquiv.linear_toAffineMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] at hn
    rw [eq_div_iff (K.height_pos i).ne'] at hn
    rw [← hn]
    ring
  simp only [her, Function.comp_apply, AffineEquiv.coe_toAffineMap, AffineEquiv.symm_apply_apply]
    at hm
  simp only [hn, mul_assoc, integral_const_mul, hm]

include he in
private theorem pullback_cell_moment (hE : finrank ℝ E = d)
    {u v : F → F}
    (h : ∀ r : κ → MvPolynomial κ ℝ, (∀ j, (r j).totalDegree < k) →
      (∫ y in L.closedInterior, ∑ j, u y j * polynomialEvalₗ κ (r j) y) =
      ∫ y in L.closedInterior, ∑ j, v y j * polynomialEvalₗ κ (r j) y)
    (q : ι → MvPolynomial ι ℝ) (hq : ∀ i, (q i).totalDegree < k) :
    (∫ x in K.closedInterior, ∑ i, e.linear.symm (u (e x)) i * polynomialEvalₗ ι (q i) x) =
    ∫ x in K.closedInterior, ∑ i, e.linear.symm (v (e x)) i * polynomialEvalₗ ι (q i) x := by
  cases k with
  | zero =>
    have hι : Nonempty ι := Fintype.card_pos_iff.mp (by
      rw [← finrank_euclideanSpace (𝕜 := ℝ), hE]
      exact NeZero.pos d)
    exact False.elim (Nat.not_lt_zero _ (hq (Classical.choice hι)))
  | succ k =>
    let Q (x : E) : E := WithLp.toLp 2 fun i ↦ polynomialEvalₗ ι (q i) x
    let A := e.linear.symm.toLinearMap
    have hQ (i : ι) : (fun y ↦ Q (e.symm y) i) ∈ polynomialsDegLE κ k :=
      comp_affineMap_mem_polynomialsDegLE ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k
        (q i)).mpr (Nat.lt_succ_iff.mp (hq i))) e.symm.toAffineMap
    have ht (j : κ) : (fun y ↦ LinearMap.adjoint A (Q (e.symm y)) j) ∈
        polynomialsDegLE κ k := by
      have ha := (LinearMap.adjoint A).toAffineMap.apply_mem_polynomialsDegLE_one j
      simpa only [one_mul, LinearMap.coe_toAffineMap, Function.comp_def] using
        comp_mem_polynomialsDegLE ha hQ
    choose r hr her using fun j ↦ (mem_polynomialsDegLE_iff κ).mp (ht j)
    have hm := h r fun j ↦ Nat.lt_succ_iff.mpr (hr j)
    have him : L.closedInterior = e '' K.closedInterior := by
      rw [← he, closedInterior_map, AffineEquiv.coe_toAffineMap]
    have hμ : (μHE[d] : Measure F) = volume := by
      rw [← hE, e.linear.finrank_eq, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    have hν : (μHE[d] : Measure E) = volume := by
      rw [← hE, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    rw [him, ← hμ, ← K.setIntegral_comp_affineEquiv_eq_iff e, hν] at hm
    have hdot (z : F) (x : E) :
        ∑ j, z j * polynomialEvalₗ κ (r j) (e x) =
          ∑ i, e.linear.symm z i * polynomialEvalₗ ι (q i) x := by
      simpa only [her, AffineEquiv.symm_apply_apply, PiLp.inner_apply, RCLike.inner_apply',
        conj_trivial, A, Q, LinearEquiv.coe_toLinearMap] using
        LinearMap.adjoint_inner_right A z (Q x)
    simpa only [hdot] using hm

include he in
/-- **Affine covariance of Raviart–Thomas interpolation.** Interpolate on `L` and
pull the result back, or pull the continuous field back first and interpolate on `K`.
The two polynomial fields agree everywhere, including outside the simplices. -/
theorem raviartThomasInterpolant_affine_pullback
    (hE : finrank ℝ E = d) (k : ℕ) (u : C(F, F)) (x : E) :
    let hF := e.linear.finrank_eq.symm.trans hE
    let w : C(E, E) := ⟨fun z ↦ e.linear.symm (u (e z)),
      e.linear.symm.continuous_of_finiteDimensional.comp
        (u.continuous.comp e.toAffineMap.continuous_of_finiteDimensional)⟩
    WithLp.toLp 2 (fun i ↦ polynomialEvalₗ ι
      ((K.raviartThomasInterpolant volume (K.affineSpan_eq_top hE) k w).val i) x) =
    e.linear.symm (WithLp.toLp 2 fun j ↦ polynomialEvalₗ κ
      ((L.raviartThomasInterpolant volume (L.affineSpan_eq_top hF) k u).val j) (e x)) := by
  intro hF w
  let v := L.raviartThomasInterpolant volume (L.affineSpan_eq_top hF) k u
  let V (y : F) : F := WithLp.toLp 2 fun j ↦ polynomialEvalₗ κ (v.val j) y
  obtain ⟨r, hr, her⟩ := e.exists_raviartThomas_pullback v.property
  suffices K.raviartThomasInterpolant volume (K.affineSpan_eq_top hE) k w = ⟨r, hr⟩ by
    rw [this]
    exact her x
  apply (K.raviartThomasInterpolant_eq_iff _ _ _ _ _).mpr
  constructor
  · intro i q hq
    have hm := K.pullback_facet_moment L e he (K.affineSpan_eq_top hE)
      (u := V) (v := u) (k := k) (fun j s hs ↦ by
        simpa only [V, normalComp_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using
          L.integral_normalComp_raviartThomasInterpolant volume (L.affineSpan_eq_top hF) k u j s hs)
      i q hq
    simp only [V, ← her] at hm
    simpa only [w, ContinuousMap.coe_mk, normalComp_def, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial] using hm
  · intro q hq
    have hm := K.pullback_cell_moment L e he hE (u := V) (v := u) (k := k)
      (L.integral_raviartThomasInterpolant_mul volume (L.affineSpan_eq_top hF) k u) q hq
    simp only [V, ← her] at hm
    exact hm

end Affine.Simplex
