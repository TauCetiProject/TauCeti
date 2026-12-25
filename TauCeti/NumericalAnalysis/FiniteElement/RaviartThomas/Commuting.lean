/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Assembly
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.MixedPoisson
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MvPolynomial.Divergence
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
* `Affine.Simplex.polyDivergence_raviartThomasInterpolant_eq_of_ae_eq`: if `div u` is a
  polynomial of degree at most `k` on the cell, the interpolant reproduces it exactly.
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
        polynomialEvalₗ ι (polyDivergence (K.raviartThomasInterpolant volume hK k u).val) x *
          polynomialEvalₗ ι q x =
      ∫ x in K.closedInterior,
        LinearMap.trace ℝ (EuclideanSpace ℝ ι)
          (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) *
          polynomialEvalₗ ι q x := by
  have hF : Module.finrank ℝ (EuclideanSpace ℝ ι) = d := by
    have h := (K.affineBasis hK).card_eq_finrank_add_one
    rw [Fintype.card_fin] at h
    omega
  set v := K.raviartThomasInterpolant volume hK k u
  have hφ : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 (polynomialEvalₗ ι q) x :=
    fun x _ ↦ q.contDiff_polynomialEvalₗ.contDiffAt
  have hv : ∀ x ∈ K.closedInterior,
      ContDiffAt ℝ 1 (fun y ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v.val l) y) x :=
    fun x _ ↦ (contDiff_piLp' 2 fun l ↦ (v.val l).contDiff_polynomialEvalₗ).contDiffAt
  -- Green's formula for `Π u` and for `u`, against the same test polynomial `q`.
  have hgv := K.setIntegral_trace_fderiv_mul_eq_sum_sub hF hv hφ
  have hgu := K.setIntegral_trace_fderiv_mul_eq_sum_sub hF hu hφ
  simp only [trace_fderiv_toLp_polynomialEvalₗ, ← normalComp_eq_inner] at hgv
  rw [hgv, hgu]
  congr 1
  -- The facet terms are normal moments of degree at most `k`.
  · exact Finset.sum_congr rfl fun i _ ↦ K.integral_normalComp_raviartThomasInterpolant volume hK
      k u i q ((mem_restrictTotalDegree _ _ _).mpr hq)
  -- The cell terms are moments against the gradient of `q`, of degree below `k`.
  · simp only [fderiv_polynomialEvalₗ_apply]
    simp_rw [mul_comm (polynomialEvalₗ ι (pderiv _ q) _)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq)]
      simp
    · exact K.integral_raviartThomasInterpolant_mul volume hK k u (fun l ↦ pderiv l q)
        fun l ↦ (totalDegree_pderiv_le l q).trans_lt (by omega)

/-- **Exact divergence of the interpolant on a cell.** If `div u` agrees almost everywhere on the
closed simplex with a polynomial `q` of degree at most `k`, the divergence of the canonical
Raviart–Thomas interpolant of `u` of degree `k` is `q`, as a formal polynomial. -/
theorem polyDivergence_raviartThomasInterpolant_eq_of_ae_eq
    {u : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)}
    (hu : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 u x) {q : MvPolynomial ι ℝ}
    (hq : q.totalDegree ≤ k)
    (he : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ ι)
        (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)) =ᵐ[volume.restrict
      K.closedInterior] polynomialEvalₗ ι q) :
    polyDivergence (K.raviartThomasInterpolant volume hK k u).val = q := by
  set p := polyDivergence (K.raviartThomasInterpolant volume hK k u).val
  set r := p - q
  have hp : p.totalDegree ≤ k := (mem_restrictTotalDegree _ _ _).mp <|
    map_polyDivergence_raviartThomas_le k
      ⟨_, (K.raviartThomasInterpolant volume hK k u).property, rfl⟩
  have hr : r.totalDegree ≤ k := (mem_restrictTotalDegree _ _ _).mp <|
    Submodule.sub_mem _ ((mem_restrictTotalDegree _ _ _).mpr hp)
      ((mem_restrictTotalDegree _ _ _).mpr hq)
  have hint (f : MvPolynomial ι ℝ) :
      IntegrableOn (fun x ↦ polynomialEvalₗ ι f x * polynomialEvalₗ ι r x) K.closedInterior :=
    (((f * r).contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn.integrableOn_compact
      K.isCompact_closedInterior).congr_fun (fun x _ ↦ by simp)
        K.isCompact_closedInterior.measurableSet
  -- `r` is orthogonal to itself in `L²(K)`, by the commuting property and `he`.
  have h0 : ∫ x in K.closedInterior, polynomialEvalₗ ι r x * polynomialEvalₗ ι r x = 0 := by
    have hpr := K.setIntegral_polyDivergence_raviartThomasInterpolant_mul hK k hu hr
    have hqr : ∫ x in K.closedInterior, polynomialEvalₗ ι q x * polynomialEvalₗ ι r x =
        ∫ x in K.closedInterior, LinearMap.trace ℝ (EuclideanSpace ℝ ι)
          (fderiv ℝ u x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) *
          polynomialEvalₗ ι r x :=
      integral_congr_ae (he.symm.mul Filter.EventuallyEq.rfl)
    have hsplit : (fun x ↦ polynomialEvalₗ ι r x * polynomialEvalₗ ι r x) =
        fun x ↦ polynomialEvalₗ ι p x * polynomialEvalₗ ι r x -
          polynomialEvalₗ ι q x * polynomialEvalₗ ι r x :=
      funext fun x ↦ by rw [← sub_mul, ← Pi.sub_apply, ← map_sub]
    rw [hsplit, integral_sub (hint p) (hint q), hpr, hqr, sub_self]
  have hae : polynomialEvalₗ ι r =ᵐ[volume.restrict K.closedInterior] 0 := by
    have h := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_self_nonneg (polynomialEvalₗ ι r x)) (hint r)).mp h0
    filter_upwards [h] with x hx
    exact mul_self_eq_zero.mp hx
  have hr0 : polynomialEvalₗ ι r = 0 :=
    eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (mu := volume)
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).2 le_rfl)
      (Submodule.zero_mem (polynomialsDegLE ι 0))
      K.cellOpen.isOpen (K.cellOpen_nonempty hK)
      (hae.filter_mono (ae_mono (Measure.restrict_mono K.cellOpen_subset_closedInterior le_rfl)))
  exact sub_eq_zero.mp (polynomialEvalₗ_injective ι (hr0.trans (map_zero _).symm))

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
    (fun i ↦ polyDivergence (M.raviartThomasInterpolant k u i).val) = q := by
  funext i
  rw [raviartThomasInterpolant_apply]
  exact (M.cell i).polyDivergence_raviartThomasInterpolant_eq_of_ae_eq
    (M.affineSpan_cell_eq_top i) k (fun x hx ↦ hu x (M.closedInterior_subset_domain i hx))
    (M.mem_brokenPoly.mp hq i) (he i)

end TauCeti.SimplicialMesh
