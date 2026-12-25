/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.BoundedVariation.Simplex.IntegrationByParts
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The commuting property of the Raviart–Thomas degrees of freedom

Let `K` be a simplex of dimension `n ≥ 1` in `EuclideanSpace ℝ ι`. The Raviart–Thomas degrees of
freedom of order `k` of a vector field are its normal moments against polynomials of degree at most
`k` on the facets of `K`, and its moments against polynomial fields of degree less than `k` on `K`.
If a polynomial field `v` has the same degrees of freedom as a `C¹` field `u`, then `div v` and
`div u` have the same moments against every polynomial of degree at most `k` on `K`
(`Affine.Simplex.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments`). If moreover `v`
lies in the Raviart–Thomas space `RT_k`, then `div v` has degree at most `k`, so it is the
`L²(K)` projection of `div u` onto these polynomials: interpolation commutes with the divergence.

The proof is integration by parts on `K`: for `q` of degree at most `k`, the components of `∇q` have
degree less than `k`.

## Main results

* `Affine.Simplex.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments`: the commuting
  property.
* `Affine.Simplex.setIntegral_trace_fderiv_sub_polyDivergence_sq_le_of_raviartThomas_moments`: if
  `div v` has degree at most `k`, then it is a best approximation of `div u` in `L²(K)`.

The normal component, smoothness and divergence of the vector field of a polynomial vector field
are in `TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 14.10, p. 164, and Lemma 16.2, p. 189.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

open TauCeti

/-- **Best approximation in `L²` from orthogonality.** If `D`, `V` and `Q` are continuous on a
compact set `s` and `V` has the same moment as `D` against `V - Q` in `L²(s)`, that is, the error
`D - V` is orthogonal to `V - Q`, then `V` is at least as close to `D` as `Q` is. -/
private theorem setIntegral_sub_sq_le_of_setIntegral_mul_sub_eq {E : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {s : Set E} (hs : IsCompact s) {D V Q : E → ℝ}
    (hD : ContinuousOn D s) (hV : ContinuousOn V s) (hQ : ContinuousOn Q s)
    (horth : ∫ x in s, V x * (V x - Q x) ∂μ = ∫ x in s, D x * (V x - Q x) ∂μ) :
    ∫ x in s, (D x - V x) ^ 2 ∂μ ≤ ∫ x in s, (D x - Q x) ^ 2 ∂μ := by
  have hint {f : E → ℝ} (hf : ContinuousOn f s) : IntegrableOn f s μ := hf.integrableOn_compact hs
  have h0 : ∫ x in s, (D x - V x) * (V x - Q x) ∂μ = 0 := by
    simp only [sub_mul (D _)]
    rw [integral_sub (hint (by fun_prop)) (hint (by fun_prop)), horth, sub_self]
  -- `(D - Q)² = (D - V)² + 2 (D - V)(V - Q) + (V - Q)²`, and the middle term integrates to `0`.
  calc
    _ = ∫ x in s, ((D x - V x) ^ 2 + 2 * ((D x - V x) * (V x - Q x))) ∂μ := by
      rw [integral_add (hint (by fun_prop)) (hint (by fun_prop)), integral_const_mul, h0,
        mul_zero, add_zero]
    _ ≤ ∫ x in s, (D x - Q x) ^ 2 ∂μ :=
      integral_mono (hint (by fun_prop)) (hint (by fun_prop)) fun x ↦ by
        linarith only [sq_nonneg (V x - Q x)]

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι]

/-- **The Raviart–Thomas degrees of freedom commute with the divergence.** Let `K` be a simplex of
dimension `n ≥ 1` in `EuclideanSpace ℝ ι`, `u` a field that is `C¹` at every point of the closed
simplex and `v` a polynomial field. If `u` and `v` have the same normal moments against every
polynomial of degree at most `k` on every closed facet, and the same moments on `K` against every
polynomial field whose components have degree less than `k`, then `div v` and `div u` have the same
moments on `K` against every polynomial of degree at most `k`. -/
theorem setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments {n : ℕ} [NeZero n]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ}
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
  have h := K.setIntegral_mul_trace_fderiv_congr
    (φ := polynomialEvalₗ ι q) (v := u) (fun _ _ ↦ q.contDiff_polynomialEvalₗ.contDiffAt)
    (fun _ _ ↦ (contDiff_toLp_polynomialEvalₗ v).contDiffAt) hu
    (fun i ↦ by simpa only [inner_toLp_polynomialEvalₗ, mul_comm] using hfacet i q hq)
    (by simpa only [fderiv_polynomialEvalₗ_apply, mul_comm] using hgrad)
  simpa only [trace_fderiv_toLp_polynomialEvalₗ, mul_comm] using h

/-- **The divergence of the Raviart–Thomas interpolant is a best approximation in `L²`.** In the
setting of `Affine.Simplex.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments`, suppose
that `div v` has degree at most `k`; this holds for `v ∈ RT_k` by
`TauCeti.map_polyDivergence_raviartThomas_le`. Then no polynomial of degree at most `k` is closer
to `div u` in `L²(K)` than `div v`. -/
theorem setIntegral_trace_fderiv_sub_polyDivergence_sq_le_of_raviartThomas_moments {n : ℕ}
    [NeZero n] (K : Affine.Simplex ℝ (EuclideanSpace ℝ ι) n)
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
  have horth := K.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments hu hfacet hcell
    (Submodule.sub_mem _ hv hp)
  rw [map_sub] at horth
  simp only [Pi.sub_apply] at horth
  have hD : ContinuousOn (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ ι)
      (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)) K.closedInterior := fun x hx ↦
    (TauCeti.continuous_trace.continuousAt.comp
      ((hu x hx).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  exact setIntegral_sub_sq_le_of_setIntegral_mul_sub_eq K.isCompact_closedInterior hD
    (contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn
    (contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn horth

end Affine.Simplex
