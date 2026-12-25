/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.Analysis.MvPolynomial.RaviartThomasTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.BoundedVariation.Simplex.IntegrationByParts

/-!
# The commuting property of the Raviart–Thomas degrees of freedom

Let `K` be a simplex of dimension `n ≥ 2` in `EuclideanSpace ℝ ι`. The Raviart–Thomas degrees of
freedom of order `k` of a vector field are its normal moments against polynomials of degree at most
`k` on the facets of `K`, and its moments against polynomial fields of degree less than `k` on `K`.
If a polynomial field `v` has the same degrees of freedom as a `C¹` field `u`, then `div v` and
`div u` have the same moments against every polynomial of degree at most `k` on `K`
(`TauCeti.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments`). If moreover `v` lies in the
Raviart–Thomas space `RT_k`, then `div v` has degree at most `k`, so it is the `L²(K)` projection of
`div u` onto these polynomials: interpolation commutes with the divergence.

The proof is integration by parts on `K`: for `q` of degree at most `k`, the components of `∇q` have
degree less than `k`.

## Main results

* `TauCeti.inner_toLp_polynomialEvalₗ`, `TauCeti.contDiff_toLp_polynomialEvalₗ` and
  `TauCeti.trace_fderiv_toLp_polynomialEvalₗ`: the normal component, smoothness and divergence of
  the field of a polynomial vector field; the divergence is the function of its formal divergence.
* `TauCeti.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments`: the commuting property.
* `TauCeti.setIntegral_sq_trace_fderiv_sub_polyDivergence_le_of_raviartThomas_moments`: if `div v`
  has degree at most `k`, then it is a best approximation of `div u` in `L²(K)`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 14.10, p. 164, and Lemma 16.2, p. 189.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The inner product of the field of a polynomial vector field `v` with `n` is the normal
component `normalComp v n`. -/
theorem inner_toLp_polynomialEvalₗ (v : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) x, n⟫ = normalComp v n x := by
  simp [normalComp_def, PiLp.inner_apply]

/-- The vector field of a polynomial vector field is smooth. -/
theorem contDiff_toLp_polynomialEvalₗ {m : WithTop ℕ∞} (v : ι → MvPolynomial ι ℝ) :
    ContDiff ℝ m fun x ↦ (WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) x : EuclideanSpace ℝ ι) :=
  contDiff_euclidean.2 fun l ↦ (v l).contDiff_polynomialEvalₗ

/-- The divergence of the vector field of a polynomial vector field is the function of its formal
divergence. -/
theorem trace_fderiv_toLp_polynomialEvalₗ (v : ι → MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) :
    LinearMap.trace ℝ (EuclideanSpace ℝ ι) (fderiv ℝ (fun y ↦
      (WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) y : EuclideanSpace ℝ ι)) x :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = polynomialEvalₗ ι (polyDivergence v) x := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  rw [polyDivergence_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hF := (contDiff_toLp_polynomialEvalₗ (m := 1) v).differentiable one_ne_zero x
  have h := (hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.1 hF.hasFDerivAt.hasFDerivWithinAt l)).fderiv
  rw [← fderiv_polynomialEvalₗ_single, h]
  simp [EuclideanSpace.inner_single_left]

/-- **The Raviart–Thomas degrees of freedom commute with the divergence.** Let `K` be a simplex of
dimension `n ≥ 2` in `EuclideanSpace ℝ ι`, `u` a field that is `C¹` at every point of the closed
simplex and `v` a polynomial field. If `u` and `v` have the same normal moments against every
polynomial of degree at most `k` on every closed facet, and the same moments on `K` against every
polynomial field whose components have degree less than `k`, then `div v` and `div u` have the same
moments on `K` against every polynomial of degree at most `k`. -/
theorem setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments {n : ℕ} [NeZero n]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ ι) n) (hn : 2 ≤ n) {k : ℕ}
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) {v : ι → MvPolynomial ι ℝ}
    (hfacet : ∀ i, ∀ q ∈ restrictTotalDegree ι ℝ k,
      ∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[n - 1] =
        ∫ x in (K.faceOpposite i).closedInterior,
          ⟪u x, K.facetNormal i⟫ * polynomialEvalₗ ι q x ∂μHE[n - 1])
    (hcell : ∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
      ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x * polynomialEvalₗ ι (w l) x =
        ∫ x in K.closedInterior, ∑ l, u x l * polynomialEvalₗ ι (w l) x)
    {q : MvPolynomial ι ℝ} (hq : q ∈ restrictTotalDegree ι ℝ k) :
    ∫ x in K.closedInterior, polynomialEvalₗ ι (polyDivergence v) x * polynomialEvalₗ ι q x =
      ∫ x in K.closedInterior, LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) * polynomialEvalₗ ι q x := by
  have hdeg := (mem_restrictTotalDegree ι k q).1 hq
  have hgrad : ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x *
      polynomialEvalₗ ι (pderiv l q) x =
        ∫ x in K.closedInterior, ∑ l, u x l * polynomialEvalₗ ι (pderiv l q) x := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨c, rfl⟩ : ∃ c, q = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by lia)⟩
      simp
    · exact hcell _ fun l ↦ by have := q.totalDegree_pderiv_le l; lia
  have h := K.setIntegral_mul_trace_fderiv_congr hn
    (φ := polynomialEvalₗ ι q) (v := u) (fun _ _ ↦ q.contDiff_polynomialEvalₗ.contDiffAt)
    (fun _ _ ↦ (contDiff_toLp_polynomialEvalₗ v).contDiffAt) hu
    (fun i ↦ by simpa only [inner_toLp_polynomialEvalₗ, mul_comm] using hfacet i q hq)
    (by simpa only [fderiv_polynomialEvalₗ_apply, mul_comm] using hgrad)
  simpa only [trace_fderiv_toLp_polynomialEvalₗ, mul_comm] using h

/-- **The divergence of the Raviart–Thomas interpolant is a best approximation in `L²`.** In the
setting of `TauCeti.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments`, suppose that
`div v` has degree at most `k`; this holds for `v ∈ RT_k` by
`TauCeti.map_polyDivergence_raviartThomas_le`. Then no polynomial of degree at most `k` is closer to
`div u` in `L²(K)` than `div v`. -/
theorem setIntegral_sq_trace_fderiv_sub_polyDivergence_le_of_raviartThomas_moments {n : ℕ}
    [NeZero n] (K : Affine.Simplex ℝ (EuclideanSpace ℝ ι) n) (hn : 2 ≤ n)
    {k : ℕ} {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) {v : ι → MvPolynomial ι ℝ}
    (hv : polyDivergence v ∈ restrictTotalDegree ι ℝ k)
    (hfacet : ∀ i, ∀ q ∈ restrictTotalDegree ι ℝ k,
      ∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[n - 1] =
        ∫ x in (K.faceOpposite i).closedInterior,
          ⟪u x, K.facetNormal i⟫ * polynomialEvalₗ ι q x ∂μHE[n - 1])
    (hcell : ∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
      ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x * polynomialEvalₗ ι (w l) x =
        ∫ x in K.closedInterior, ∑ l, u x l * polynomialEvalₗ ι (w l) x)
    {p : MvPolynomial ι ℝ} (hp : p ∈ restrictTotalDegree ι ℝ k) :
    ∫ x in K.closedInterior, (LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) -
          polynomialEvalₗ ι (polyDivergence v) x) ^ 2 ≤
      ∫ x in K.closedInterior, (LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) -
          polynomialEvalₗ ι p x) ^ 2 := by
  have horth := setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments K hn hu hfacet hcell
    (Submodule.sub_mem _ hv hp)
  set D : EuclideanSpace ℝ ι → ℝ := fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ ι)
    (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
  set V := polynomialEvalₗ ι (polyDivergence v)
  set Q := polynomialEvalₗ ι p
  rw [map_sub] at horth
  simp only [Pi.sub_apply] at horth
  have hD : ContinuousOn D K.closedInterior := fun x hx ↦
    (TauCeti.continuous_trace.continuousAt.comp
      ((hu x hx).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hV : ContinuousOn V K.closedInterior :=
    (contDiff_polynomialEvalₗ (n := 0) (polyDivergence v)).continuous.continuousOn
  have hQ : ContinuousOn Q K.closedInterior :=
    (contDiff_polynomialEvalₗ (n := 0) p).continuous.continuousOn
  have hint {f : EuclideanSpace ℝ ι → ℝ} (hf : ContinuousOn f K.closedInterior) :
      IntegrableOn f K.closedInterior := hf.integrableOn_compact K.isCompact_closedInterior
  -- The error `div u - div v` is orthogonal to `div v - p`.
  have hcross : ∫ x in K.closedInterior, (D x - V x) * (V x - Q x) = 0 := by
    simp only [sub_mul (D _)]
    rw [integral_sub (hint (by fun_prop)) (hint (by fun_prop)), horth, sub_self]
  calc
    _ = ∫ x in K.closedInterior, ((D x - V x) ^ 2 + 2 * ((D x - V x) * (V x - Q x))) := by
      rw [integral_add (hint (by fun_prop)) (hint (by fun_prop)), integral_const_mul, hcross,
        mul_zero, add_zero]
    _ ≤ ∫ x in K.closedInterior, (D x - Q x) ^ 2 :=
      integral_mono (hint (by fun_prop)) (hint (by fun_prop)) fun x ↦ by
        linarith only [sq_nonneg (V x - Q x)]

end TauCeti
