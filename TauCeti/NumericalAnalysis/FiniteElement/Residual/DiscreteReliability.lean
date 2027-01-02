/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Representation
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.VanishingBoundary

/-!
# The change of the Galerkin solution under refinement, localized to the refined cells

Let `u_h` be the Galerkin solution of `-div(A ∇u) = f` with zero boundary values in the Lagrange
space of degree `k` of a mesh `M`, and let `u_f` be the Galerkin solution in a larger trial space
`V_f`, for instance the Lagrange space of a refinement of `M`. The coefficient `A` is constant on
each open cell of `M`. Suppose that `e = u_f - u_h` has a representative that is continuous on the
closed mesh region, as it does when the functions of `V_f` are finite element functions; since
`e ∈ H¹₀(Ω)`, the representative vanishes on the frontier. Let `U` be a set of cells of `M` on each
of which this representative is a polynomial of degree at most `k`: for the Lagrange space of degree
`k` of a refinement, the cells that are left unrefined. This file proves
(`TauCeti.SimplicialMesh.exists_energyFormH1_sub_eq_sum_sub`) that

`a(e, e) = ∑_{i ∉ U} ∫_{K_i} (f + div(D_i ∇q_i)) (e - v) -`
`½ ∑_{i ∉ U} ∑_a ∫_{F_{i,a}} [D ∇q]_{i,a} (e - v)`,

where `q_i` are the polynomials of `u_h` on the cells, `D_i` the values of `A` on the cells, and
`v` is a Scott–Zhang interpolant of `e` on `M`. The interpolant is chosen with
`TauCeti.SimplicialMesh.exists_scottZhangProjection`, so that it reproduces `e` on the cells of
`U`, and the Scott–Zhang functionals defining it are fixed before `u_h`, `u_f` and the data.
Neither ellipticity of `A` nor a weak solution of the continuous problem is assumed.

The identity combines Galerkin orthogonality for nested spaces, which gives
`a(e, e) = a(u_f - u_h, e - v)` (`TauCeti.IsGalerkinSolution.energyFormH1_sub_eq_zero_of_le`), with
the residual representation of `a(u_f - u_h, ·)` for a test function of `V_f` vanishing on the cells
of `U` (`TauCeti.SimplicialMesh.energyFormH1_sub_eq_sum_sub_of_eqOn_zero`). Only the cell and facet
residuals of the cells outside `U` enter, which is the starting point of the *discrete
reliability* of the residual estimator. On a shape regular mesh satisfying the hypotheses of the
Scott–Zhang estimates, bounding `e - v` by these estimates leaves a factor `‖∇e‖`:
`a(e, e) ≤ C (∑_{i ∉ U} η_i²)^{1/2} ‖∇e‖`. If `A` is moreover uniformly elliptic, coercivity bounds
`‖∇e‖²` by a multiple of `a(e, e)`, and the two together give `a(e, e) ≤ C' ∑_{i ∉ U} η_i²`, a bound
by the indicators of the refined cells alone. These estimates are not proved in this file.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto and K. G. Siebert, *Quasi-optimal convergence rate
  for an adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550, §3, the
  localized upper bound, whose proof uses a Scott–Zhang interpolant that reproduces the discrete
  error on the unrefined cells.
* R. Stevenson, *Optimality of a standard adaptive finite element method*, Found. Comput. Math. 7
  (2007), 245–269, where this discrete upper bound was introduced.
-/

public section

noncomputable section

open MeasureTheory Set MvPolynomial
open scoped ENNReal Matrix
open TauCeti.PDE

namespace TauCeti.SimplicialMesh

variable {n k : ℕ} (M : SimplicialMesh (n + 1))

/-- **The change of the Galerkin solution, localized to the refined cells.** Let `U` be a set of
cells of `M`. There are Scott–Zhang functionals `L_a` on `M` with the following property. Let
`u_h` be the Galerkin solution in the Lagrange space of degree `k` of `M`, given by the polynomial
`q_i` on the cell `i`, and `u_f` a Galerkin solution in a trial space `V_f` containing that Lagrange
space, for a coefficient `A` equal to `D_i` on the open cell `i`. Let `e = u_f - u_h` be represented
by a function `g` continuous on the closed mesh region that is a polynomial of degree at most `k`
on every cell of `U`. Then the Lagrange function `v` with nodal values `L_a e` is `g` on the cells
of `U`, and
`a(e, e) = ∑_{i ∉ U} ∫_{K_i} (f + div(D_i ∇q_i)) (g - v) -`
`½ ∑_{i ∉ U} ∑_a ∫_{F_{i,a}} [D ∇q]_{i,a} (g - v)`.
The coefficient need not be elliptic, and no weak solution in `H¹₀(Ω)` is assumed to exist. -/
theorem exists_energyFormH1_sub_eq_sum_sub (hk : 0 < k) (U : Finset (Fin M.numCells)) :
    ∃ L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens 2),
      (∀ a, M.IsScottZhangNodeFunctional ENNReal.ofNat_ne_top a (L a)) ∧
      ∀ {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ}
        {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
        {Vf : Submodule ℝ (W1p0 volume M.domainOpens 2)} {uh uf : W1p0 volume M.domainOpens 2}
        {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        (∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i) →
        IsGalerkinSolution A 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh →
        IsGalerkinSolution A 0 0 f Vf uf → M.lagrangeSubmoduleW1p0 k M.domainOpens 2 ≤ Vf →
        (∀ i, W1p.value (uh : W1p volume M.domainOpens 2) =ᵐ[
          volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin (n + 1)) (q i)) →
        W1p.value ((uf : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2)) =ᵐ[
          volume.restrict M.domainOpens] g →
        ContinuousOn g M.domain →
        (∀ i ∈ U, ∃ p ∈ polynomialsDegLE (Fin (n + 1)) k, EqOn g p (M.cell i).closedInterior) →
        ∃ v : M.lagrangeSpace k,
          (∀ a : M.globalNodes k, v.val a = L a ((uf : W1p volume M.domainOpens 2) -
            (uh : W1p volume M.domainOpens 2))) ∧
          (∀ i ∈ U, EqOn v.val g (M.cell i).closedInterior) ∧
          energyFormH1 A 0 0
              ((uf : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2))
              ((uf : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2)) =
            (∑ i ∈ Uᶜ, ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
                (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) * (g x - v.val x)) -
              1 / 2 * ∑ i ∈ Uᶜ, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
                polynomialEvalₗ (Fin (n + 1)) (M.normalFluxJump D q i a) x *
                  (g x - v.val x) ∂μHE[n] := by
  obtain ⟨I, L, hL, hIL, -, -, hzero, hrep⟩ :=
    M.exists_scottZhangProjection (p := 2) hk ENNReal.ofNat_ne_top (U : Set (Fin M.numCells))
  refine ⟨L, hL, fun {A D q f Vf uh uf g} hAD huh huf hle hq hg hgc hgU ↦ ?_⟩
  set e : W1p0 volume M.domainOpens 2 := uf - uh
  set v := (M.lagrangeEquivW1p k 2).symm (I e)
  -- The interpolant `I e` lies in the Lagrange space of `M` with zero boundary values.
  let w : W1p0 volume M.domainOpens 2 := ⟨I e, (hzero e e.property).2⟩
  have hw : w ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2 :=
    M.mem_lagrangeSubmoduleW1p0_iff.mpr (I e).property
  have hg0 := M.eqOn_zero_frontier_of_continuousOn_of_value_ae_eq e.property hgc hg
  have hvU := hrep e e.property g hg hg0 fun i hi ↦ hgU i hi
  refine ⟨v, fun a ↦ hIL e a, hvU, ?_⟩
  have hvw :
      W1p.value (w : W1p volume M.domainOpens 2) =ᵐ[volume.restrict M.domainOpens] v.val := by
    have h := M.value_lagrangeEquivW1p_ae (p := 2) v
    rwa [LinearEquiv.apply_symm_apply] at h
  -- By Galerkin orthogonality, `I e` can be subtracted from the test function.
  have hcoeff := M.memLp_energyIntegrand_zero_zero hAD
  have horth := energyFormH1_sub_right hcoeff ((uf : W1p volume M.domainOpens 2) - uh) e w
  rw [huh.energyFormH1_sub_eq_zero_of_le hcoeff huf hle hw, sub_zero] at horth
  refine horth.symm.trans ?_
  -- The test function `e - I e` is represented by `g - v`, which vanishes on the cells of `U`.
  refine M.energyFormH1_sub_eq_sum_sub_of_eqOn_zero (w := e - w) hAD
    (huf.energyFormH1_eq _ (Vf.sub_mem (Vf.sub_mem huf.mem (hle huh.mem)) (hle hw))) hq
    (hgc.sub (M.continuousOn_of_mem_lagrangeSpace k v.property))
    ((W1p.value_sub_ae _ _).trans (hg.sub hvw)) fun i hi x hx ↦ ?_
  rw [Pi.sub_apply, hvU i (by simpa using hi) hx, sub_self, Pi.zero_apply]

end TauCeti.SimplicialMesh
