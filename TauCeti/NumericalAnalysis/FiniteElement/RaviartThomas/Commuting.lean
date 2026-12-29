/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Assembly
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.MixedPoisson
import TauCeti.Analysis.MvPolynomial.RaviartThomas.Commuting
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The commuting property of the Raviart–Thomas interpolant

For a field `u` that is `C¹` on a full-dimensional simplex `K`, the canonical Raviart–Thomas
interpolant `Π u` of degree `k` satisfies `∫_K (div Π u) q = ∫_K (div u) q` for every polynomial
`q` of total degree at most `k`. Since `div Π u` has degree at most `k`, it is the `L²(K)`
projection of `div u` onto polynomials of degree at most `k`, that is, `div ∘ Π = P_k ∘ div`
with `P_k` this projection.

The proof is Green's formula on `K` applied to `u` and to `Π u`. The facet terms agree because
the restriction of `q` to a facet has degree at most `k`, and the cell terms agree because
`∇q` has degree at most `k - 1`.

On a simplicial mesh the cellwise divergence of the assembled interpolant is therefore the
broken `L²` projection of `div u`. This is the divergence square of the commuting diagram that
relates the Raviart–Thomas space and the broken polynomials, and that bounded commuting
projections and the discrete inf-sup condition of mixed methods are built on.

## Main results

* `Affine.Simplex.setIntegral_polyDivergence_raviartThomasInterpolant_mul`: the moments of
  `div Π u` against polynomials of degree at most `k` are those of `div u`.
* `TauCeti.SimplicialMesh.memLp_trace_fderiv`: the divergence of a field that is `C¹` on the
  mesh domain lies in every `Lᵖ` of the domain.
* `TauCeti.SimplicialMesh.starProjection_eq_polyDivergence_raviartThomasInterpolant`: on a mesh,
  the broken `L²` projection of `div u` is the cellwise divergence of the interpolant.
* `TauCeti.SimplicialMesh.polyDivergence_raviartThomasInterpolant_eq_of_ae_eq`: if `div u` is a
  broken polynomial of degree at most `k`, the interpolant reproduces it exactly.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Lemma 16.2, p. 189.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial TauCeti

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d] (K : Simplex ℝ (EuclideanSpace ℝ ι) d)
  (hK : affineSpan ℝ (Set.range K.points) = ⊤) (k : ℕ)

/-- **The commuting property of the Raviart–Thomas interpolant** (Ern and Guermond, Lemma 16.2).
For a field `u` that is `C¹` on the closed simplex, the divergence of its canonical interpolant
of degree `k` has the same moments as `div u` against every polynomial of degree at most `k`. -/
theorem setIntegral_polyDivergence_raviartThomasInterpolant_mul
    {u : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)}
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) {q : MvPolynomial ι ℝ}
    (hq : q.totalDegree ≤ k) :
    ∫ x in K.closedInterior,
        polynomialEvalₗ ι
          (polyDivergence (K.raviartThomasInterpolant MeasureTheory.volume hK k u).val) x *
          polynomialEvalₗ ι q x =
      ∫ x in K.closedInterior,
        LinearMap.trace ℝ (EuclideanSpace ℝ ι)
          (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) *
          polynomialEvalₗ ι q x := by
  exact K.setIntegral_polyDivergence_mul_eq_of_raviartThomas_moments hu
    (K.integral_normalComp_raviartThomasInterpolant MeasureTheory.volume hK k u)
    (K.integral_raviartThomasInterpolant_mul MeasureTheory.volume hK k u)
    ((mem_restrictTotalDegree _ _ _).mpr hq)

end Affine.Simplex

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) (k : ℕ)

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- The divergence of a field that is `C¹` on the closed mesh domain lies in every `Lᵖ` of the
open mesh domain: it is continuous on the compact domain. -/
theorem memLp_trace_fderiv (p : ENNReal) {u : E → E} (hu : ∀ x ∈ M.domain, ContDiffAt ℝ 1 u x) :
    MemLp (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E)) p
      (volume.restrict (M.domainOpens : Set E)) :=
  (continuousOn_trace_fderiv hu).memLp_restrict_of_subset_isCompact M.isCompact_domain
    M.domainOpens.isOpen.measurableSet M.domainOpens_subset_domain p

/-- **Divergence of the mesh interpolant.** For a field `u` that is `C¹` on the mesh domain, the
broken `L²` projection of `div u` onto polynomials of degree at most `k` is the cellwise
divergence of the canonical Raviart–Thomas interpolant of `u`. -/
theorem starProjection_eq_polyDivergence_raviartThomasInterpolant
    {u : C(E, E)} (hu : ∀ x ∈ M.domain, ContDiffAt ℝ 1 u x) :
    (M.brokenPolyLp 2 k).starProjection ((M.memLp_trace_fderiv 2 hu).toLp _) =
      M.brokenPolyToLp 2 fun i ↦ polyDivergence (M.raviartThomasInterpolant k u i).val := by
  refine M.starProjection_eq_polyDivergence_of_conservation
    (fun i ↦ (M.raviartThomasInterpolant k u i).property) _ fun q hq ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [raviartThomasInterpolant_apply]
  exact (M.cell i).setIntegral_polyDivergence_raviartThomasInterpolant_mul
    (M.affineSpan_cell_eq_top i) k (fun x hx ↦ hu x (M.closedInterior_subset_domain i hx))
    (M.mem_brokenPoly.mp hq i)

/-- **Exact divergence of the mesh interpolant.** If `div u` agrees on each cell with a broken
polynomial `q` of degree at most `k`, the cellwise divergence of the canonical Raviart–Thomas
interpolant of `u` is `q`, as formal polynomials. -/
theorem polyDivergence_raviartThomasInterpolant_eq_of_ae_eq
    {u : C(E, E)} (hu : ∀ x ∈ M.domain, ContDiffAt ℝ 1 u x)
    {q : Fin M.numCells → MvPolynomial (Fin d) ℝ} (hq : q ∈ M.brokenPoly k)
    (he : ∀ i, (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E)) =ᵐ[volume.restrict
      (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i)) :
    (fun i ↦ polyDivergence (M.raviartThomasInterpolant k u i).val) = q :=
  M.eq_of_starProjection_brokenPolyLp_eq_of_ae_eq (M.memLp_trace_fderiv 2 hu)
    (M.starProjection_eq_polyDivergence_raviartThomasInterpolant k hu) hq he

end TauCeti.SimplicialMesh
