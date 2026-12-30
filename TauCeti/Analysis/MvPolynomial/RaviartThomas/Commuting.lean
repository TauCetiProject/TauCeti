/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.L2Space.RealQuadratic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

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

The proof uses integration by parts on `K`. Let `q` have degree at most `k`. For `k > 0`, each
component of `∇q` has degree less than `k`. For `k = 0`, `q` is constant and `∇q = 0`, so no cell
moments are needed.

## Main results

* `Affine.Simplex.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments`: the commuting
  property.
* `Affine.Simplex.setIntegral_trace_fderiv_sub_polyDivergence_sq_le_of_raviartThomas_moments`: if
  `div v` has degree at most `k`, then it is a best approximation of `div u` in `L²(K)`.

See `TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace` for normal components,
`TauCeti.Analysis.MvPolynomial.PolynomialSpace` for smoothness of polynomial fields, and
`TauCeti.Analysis.MvPolynomial.Divergence` for their divergence.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 14.10, p. 164, and Lemma 16.2, p. 189.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

open TauCeti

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
  have h := K.setIntegral_trace_fderiv_mul_congr
    (φ := polynomialEvalₗ ι q) (v := u) (fun _ _ ↦ q.contDiff_polynomialEvalₗ.contDiffAt)
    (fun _ _ ↦ (contDiff_toLp_polynomialEvalₗ v).contDiffAt) hu
    (fun i ↦ by simpa only [normalComp_eq_inner] using hfacet i q hq)
    (by simpa only [fderiv_polynomialEvalₗ_apply, mul_comm] using hgrad)
  simpa only [trace_fderiv_toLp_polynomialEvalₗ] using h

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
  have hs := K.isCompact_closedInterior
  have hmem {f : EuclideanSpace ℝ ι → ℝ} (hf : ContinuousOn f K.closedInterior) :
      MemLp f 2 (volume.restrict K.closedInterior) :=
    hf.memLp_restrict_of_subset_isCompact hs hs.measurableSet Set.Subset.rfl 2
  exact (hmem (continuousOn_trace_fderiv hu)).integral_sub_sq_le_of_integral_mul_sub_eq
    (hmem (contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn)
    (hmem (contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn) horth

end Affine.Simplex
