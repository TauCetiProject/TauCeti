/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.NumericalAnalysis.FiniteElement.ContinuousRepresentative
import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.RingTheory.MvPolynomial.RaviartThomas

/-!
# Lagrange functions on interval meshes

A broken polynomial derivative has a polynomial primitive on each interval.
Sobolev continuity identifies the resulting pieces at shared endpoints.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set
open scoped ENNReal Gradient

namespace TauCeti.SimplicialMesh

variable (M : SimplicialMesh 1) {k : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin 1)
local notation "μM" => volume.restrict (M.domainOpens : Set X)
local notation "e" => OrthonormalBasis.repr (OrthonormalBasis.singleton (Fin 1) ℝ)

/-- A scalar Sobolev function on an interval mesh whose derivative is a broken
polynomial of degree at most `k` is a Lagrange function of degree at most `k + 1`. -/
theorem mem_lagrangeSubmoduleW1p_of_gradient_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : W1p volume M.domainOpens p} {g : Lp ℝ p μM}
    (h : W1p.gradient u = LinearIsometryEquiv.compLpₗᵢ e p μM g) (hg : g ∈ M.brokenPolyLp p k) :
    u ∈ M.lagrangeSubmoduleW1p (k + 1) M.domainOpens p := by
  classical
  obtain ⟨f, hf, hu⟩ := M.hasConnectedStars_one.exists_continuousOn_domain_value_ae_eq
    (r := 1) (p := p) (by simpa [or_comm, eq_comm] using (Fact.out : 1 ≤ p).eq_or_lt) u
  -- The continuous representative is stated for Wkp of order one.
  erw [Wkp.value_one] at hu
  rw [mem_lagrangeSubmoduleW1p_iff]
  refine ⟨M.domain.indicator f, M.mem_lagrangeSpace_iff.mpr ⟨eqOn_indicator', ?_⟩,
    hu.trans ((eqOn_indicator.mono M.domainOpens_subset_domain).symm.aeEq_restrict
      M.domainOpens.isOpen.measurableSet)⟩
  intro i
  obtain ⟨q, hq, hval⟩ := M.mem_brokenPolyLp_iff.mp hg i
  obtain ⟨p, hp, rfl⟩ := restrictTotalDegree_le_map_polyDivergence_raviartThomas k
    ((mem_restrictTotalDegree _ _ _).mpr hq)
  have hp' := mem_polyFieldsTotalDegreeLE.mp (raviartThomas_le_polyFieldsTotalDegreeLE_succ k hp) 0
  let P := polynomialEvalₗ (Fin 1) (p 0)
  have hP : P ∈ polynomialsDegLE (Fin 1) (k + 1) :=
    (polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ _).mpr hp'
  have hc := (contDiff_of_mem_polynomialsDegLE (n := 1) hP)
  have hi := M.cellOpen_le_domainOpens i
  have hs := (M.cell i).cellOpen_subset_closedInterior
  have hd : W1p.gradient (W1p.restrictL hi u) =ᵐ[volume.restrict ((M.cell i).cellOpen : Set X)]
      ∇ P := by
    refine (W1p.gradient_restrictL_ae hi u).trans ?_
    rw [h]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hval,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hi)
        (LinearIsometryEquiv.coeFn_compLpₗᵢ e g)] with x hx he
    ext l
    rw [he, hx]
    refine (OrthonormalBasis.singleton_repr _ _).trans ?_
    simp [P, MvPolynomial.gradient_polynomialEvalₗ, Fin.eq_zero l]
  obtain ⟨c, he⟩ := W1p.exists_value_ae_eq_add_const_of_gradient_ae_eq
    (M.cell i).convex_cellOpen.isPreconnected hc.contDiffOn hd
  have hf' := hf.mono (M.closedInterior_subset_domain i)
  have heq := Measure.eqOn_open_of_ae_eq
    (((W1p.value_restrictL_ae hi u).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr hi) hu)).symm.trans he) (M.cell i).cellOpen.isOpen
      (hf'.mono hs) (hc.continuous.add continuous_const).continuousOn
  refine ⟨_, add_mem hP (const_mem_polynomialsDegLE _ _ c),
    (eqOn_indicator.mono (M.closedInterior_subset_domain i)).trans ?_⟩
  refine heq.of_subset_closure hf' (hc.continuous.add continuous_const).continuousOn hs ?_
  rw [(M.cell i).closure_cellOpen ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))]

end TauCeti.SimplicialMesh
