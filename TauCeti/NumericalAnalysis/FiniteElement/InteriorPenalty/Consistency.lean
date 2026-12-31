/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
public import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Error
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Green
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Consistency of the symmetric interior penalty method

Let `w ∈ H^{m+2}(Ω)` satisfy `-Δw = f` weakly on the open domain `Ω` of a simplicial mesh. The
interior penalty action of `w`, formed from its weak gradient and the traces of its outward normal
derivatives, equals the load `∑_K ∫_K f z` for every broken polynomial `z`, of any degree
(`TauCeti.SimplicialMesh.sipgAction_normalDerivTrace_eq`). No boundary condition on `w` is needed:
the action contains no jumps of the trial function. When `w` vanishes on `∂Ω`, these jumps are zero
and the identity says that the exact solution satisfies the discrete equations
(`TauCeti.PDE.IsWeakSolutionDirichlet.sipgAction_normalDerivTrace_eq`), so the error of the method
is orthogonal to the discrete space.

On each cell this is Green's identity. Summing over the cells, the boundary terms combine into the
pairing of the fluxes with the jumps of `z`, because the normal derivative traces from the two
sides of an interior facet are opposite.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 38.2, pp. 201–202.
-/

public section

open MeasureTheory MvPolynomial
open scoped ENNReal Gradient

namespace TauCeti

open PDE

namespace SimplicialMesh

variable {n m : ℕ} (M : SimplicialMesh (n + 1))

/-- **Consistency identity of the symmetric interior penalty method.** If `w ∈ H^{m+2}(Ω)`
satisfies the weak equation of `-Δw = f` on the mesh domain `Ω` against every `v ∈ H¹₀(Ω)`, then
the action of its gradient and normal derivative traces on every broken polynomial `z` is the load
`∑_K ∫_K f z`. No boundary condition is imposed on `w`; for nonzero boundary values the full method
has further boundary terms, which are not part of `sipgAction`. -/
theorem sipgAction_normalDerivTrace_eq
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (w : Wkp volume M.domainOpens 2 (m + 2))
    (hw : ∀ v : W1p0 volume M.domainOpens 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (Wkp.firstOrder (m + 1) w)
          (v : W1p volume M.domainOpens 2) =
        ∫ x in M.domainOpens, f x * W1p.value (v : W1p volume M.domainOpens 2) x)
    (z : M.CellPolynomials) :
    M.sipgAction (W1p.gradient (Wkp.firstOrder (m + 1) w))
        (fun i a ↦ M.normalDerivTrace ENNReal.ofNat_ne_top i a w) z =
      ∑ i, ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ _ (z i) x := by
  -- Green's identity needs only the derivatives of order at most two.
  have h₂ : 2 ≤ m + 2 := Nat.le_add_left 2 m
  have hv : Wkp.firstOrder 1 (Wkp.toOrderL h₂ w) = Wkp.firstOrder (m + 1) w :=
    (Wkp.toOrderL_one_left_apply 1 (by omega) _).symm.trans <|
      (Wkp.toOrderL_toOrderL (by omega) h₂ w).trans <|
        Wkp.toOrderL_one_left_apply (m + 1) _ w
  have hdist :=
    (forall_energyFormH1_one_zero_zero_eq_setIntegral_iff_forall_neg_setIntegral_laplacian_mul_eq
      f _).mp hw
  have hint (i a) : Integrable (M.normalDerivTrace ENNReal.ofNat_ne_top i a w)
      (μHE[n].restrict ((M.cell i).faceOpposite a).closedInterior) := by
    have : IsFiniteMeasure (μHE[n].restrict ((M.cell i).faceOpposite a).closedInterior) :=
      isFiniteMeasure_restrict.2 (Measure.euclideanHausdorffMeasure_lt_top_iff.2
        (((M.cell i).faceOpposite a).hausdorffMeasure_closedInterior_lt_top le_rfl)).ne
    exact (Lp.memLp _).integrable one_le_two
  rw [M.sipgAction_eq_sum hint fun {i a j b} h ↦ by
    filter_upwards [M.normalDerivTrace_ae_eq_neg_of_neighborFacet_eq_some
      ENNReal.ofNat_ne_top h w] with x hx
    rw [Pi.neg_apply, hx, Pi.neg_apply, neg_neg]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (M.cell i).setIntegral_inner_gradient_sub_sum_facetTrace_of_poisson
    finrank_euclideanSpace_fin ENNReal.ofNat_ne_top ENNReal.one_lt_two
    (M.cellOpen_le_domainOpens i) (Wkp.toOrderL h₂ w) (f := f)
    (IntegrableOn.locallyIntegrableOn ((Lp.memLp f).integrable one_le_two))
    (by rwa [← Wkp.value_firstOrder 1, hv])
    (fun x _ ↦ (z i).contDiff_polynomialEvalₗ.contDiffAt), hv]
  congr 1
  · simp only [PiLp.inner_apply, gradient_apply_eq_fderiv_apply_single,
      fderiv_polynomialEvalₗ_single, RCLike.inner_apply, conj_trivial, mul_comm]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← M.normalDerivTrace_toOrderL ENNReal.ofNat_ne_top (j := 0) h₂ w, normalDerivTrace_apply,
      Affine.Simplex.normalDerivTrace_apply, Wkp.firstOrder_zero]
    -- Only the numerals `0 + 1`, `0 + 2` and `n + 1 - 1` differ from `1`, `2` and `n`.
    rfl

end SimplicialMesh

/-- **Consistency of the symmetric interior penalty method.** If the weak solution `u ∈ H¹₀(Ω)`
of `-Δu = f` on the mesh domain `Ω` is the first-order part of `w ∈ H^{m+2}(Ω)`, then its action,
with the normal derivative traces of `w` as fluxes, on every broken polynomial `z` is the load
`∑_K ∫_K f z`. -/
theorem PDE.IsWeakSolutionDirichlet.sipgAction_normalDerivTrace_eq
    {n m : ℕ} {M : SimplicialMesh (n + 1)}
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : W1p0 volume M.domainOpens 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    (w : Wkp volume M.domainOpens 2 (m + 2))
    (hw : Wkp.firstOrder (m + 1) w = (u : W1p volume M.domainOpens 2)) (z : M.CellPolynomials) :
    M.sipgAction (W1p.gradient (u : W1p volume M.domainOpens 2))
        (fun i a ↦ M.normalDerivTrace ENNReal.ofNat_ne_top i a w) z =
      ∑ i, ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ _ (z i) x := by
  rw [← hw]
  exact M.sipgAction_normalDerivTrace_eq w
    (hw ▸ (isWeakSolutionDirichlet_iff f u).mp hu) z

end TauCeti
