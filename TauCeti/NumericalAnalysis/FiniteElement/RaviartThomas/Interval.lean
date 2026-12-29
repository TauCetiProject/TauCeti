/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.OneDimensional
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Lifting
import TauCeti.NumericalAnalysis.FiniteElement.ContinuousRepresentative
import TauCeti.NumericalAnalysis.FiniteElement.HDivConformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.MomentProjection

/-!
# Commuting Raviart–Thomas projections on interval meshes

In one dimension an L² field belongs to the global Raviart–Thomas space exactly
when it has weak divergence in the broken pressure space. In scalar coordinates
the field is then a continuous piecewise polynomial of degree at most `k + 1`.

On meshes with comparable lengths for touching intervals, project the flux by
cell moments. Its derivative depends only on the derivative of the input, giving
a pressure projection bounded by the H¹ seminorm stability constant.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, §14.1 and Theorem 23.12 (the commuting square).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set
open scoped ENNReal Gradient

namespace TauCeti.SimplicialMesh

variable (M : SimplicialMesh 1) {k : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin 1)
local notation "μM" => volume.restrict (M.domainOpens : Set X)
local notation "V" => Lp X 2 μM
local notation "W" => Lp ℝ 2 μM
local notation "e" => OrthonormalBasis.repr (OrthonormalBasis.singleton (Fin 1) ℝ)
local notation "F" => LinearIsometryEquiv.compLpₗᵢ e 2 μM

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

/-- Scalar Lagrange functions of degree `k + 1` give conforming Raviart–Thomas fields
of order `k` on interval meshes. -/
theorem mem_rtFamiliesL2_of_mem_lagrangeSubmoduleW1p {u : W1p volume M.domainOpens 2}
    (hu : u ∈ M.lagrangeSubmoduleW1p (k + 1) M.domainOpens 2) :
    F (W1p.value u) ∈ M.rtFamiliesL2 k := by
  obtain ⟨v, hv, huv⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp hu
  choose q hq he using fun i ↦ (mem_polynomialsDegLE_iff (Fin 1)).mp
    (M.cellPolynomial (k + 1) i ⟨v, hv⟩).property
  have hi (i : Fin M.numCells) :
      EqOn v (polynomialEvalₗ (Fin 1) (q i)) (M.cell i).closedInterior := by
    rw [he i]
    exact M.eqOn_cellPolynomial _ ⟨v, hv⟩ i
  refine M.mem_rtFamiliesL2_iff.mpr ⟨fun i _ ↦ q i, M.mem_rtFamilies.mpr
    ⟨fun i ↦ ?_, fun i a j hj x hx ↦ ?_⟩, Lp.ext ?_⟩
  · rw [raviartThomas_eq_polyFieldsTotalDegreeLE_of_unique]
    exact mem_polyFieldsTotalDegreeLE.mpr fun _ ↦ hq i
  · have hxi := (M.cell i).closedInterior_faceOpposite_subset_closedInterior a hx
    have hxj := (M.neighbor_eq_some_iff_closedInterior_subset.mp hj).2 hx
    simp only [normalComp_def, ← hi i hxi, ← hi j hxj]
  · apply M.ae_restrict_domainOpens_iff.mpr
    intro i
    filter_upwards [M.coeFn_brokenPolyFieldToL2 (ι := Fin 1) (fun i _ ↦ q i) i,
      M.ae_restrict_domainOpens_iff.mp (LinearIsometryEquiv.coeFn_compLpₗᵢ e (W1p.value u)) i,
      M.ae_restrict_domainOpens_iff.mp huv i,
      ae_restrict_mem (M.cell i).isClosed_closedInterior.measurableSet] with x hx hx' h hxK
    ext l
    rw [hx l, hx', h, hi i hxK]
    exact (OrthonormalBasis.singleton_repr _ _).symm

/-- **Exact description of the interval divergence graph.** Requiring the weak
divergence to be a broken polynomial already forces the field to be conforming
Raviart–Thomas, without any condition on the relative lengths of the cells. -/
theorem mem_rtDivergenceGraph_one_iff {u : V} {g : W} :
    (u, g) ∈ M.rtDivergenceGraph k ↔
      HasWeakDivergenceOn volume M.domainOpens u g ∧ g ∈ M.brokenPolyLp 2 k := by
  have hforward {v : V} {q : W} (h : (v, q) ∈ M.rtDivergenceGraph k) :
      HasWeakDivergenceOn volume M.domainOpens v q ∧ q ∈ M.brokenPolyLp 2 k := by
    refine ⟨?_, (M.rtDivergenceGraph_le_prod k h).2⟩
    obtain ⟨v, hv, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp h
    exact M.hasWeakDivergenceOn_of_mem_rtFamilies hv (M.coeFn_brokenPolyFieldToL2 v)
      (M.coeFn_brokenPolyToLp 2 _)
  refine ⟨hforward, ?_⟩
  rintro ⟨hd, hg⟩
  obtain ⟨v, hv, hgrad⟩ := (LinearIsometryEquiv.hasWeakDivergenceOn_iff_exists_w1p e).mp hd
  have hu := M.mem_rtFamiliesL2_of_mem_lagrangeSubmoduleW1p
    (M.mem_lagrangeSubmoduleW1p_of_gradient_eq hgrad hg)
  rw [hv] at hu
  obtain ⟨q, hq⟩ := M.exists_mem_rtDivergenceGraph_iff.mpr hu
  rwa [Lp.ext (hd.ae_eq (hforward hq).1)]

private theorem exists_interval_flux_projection {C : ℝ}
    (I : W →L[ℝ] W1p volume M.domainOpens 2)
    (hmem : ∀ u, I u ∈ M.lagrangeSubmoduleW1p (k + 1) M.domainOpens 2)
    (hfix : ∀ v ∈ M.lagrangeSubmoduleW1p (k + 1) M.domainOpens 2, I (W1p.value v) = v)
    (hval : ∀ u, ‖W1p.value (I u)‖ ≤ C * ‖u‖)
    (hgrad : ∀ v, ‖W1p.gradient (I (W1p.value v))‖ ≤ C * ‖W1p.gradient v‖) :
    ∃ J : V →L[ℝ] V, ∃ D : V →L[ℝ] W, LinearMap.IsProj (M.rtFamiliesL2 k) J ∧
      (∀ u, ‖J u‖ ≤ C * ‖u‖) ∧ (∀ u, (J u, D u) ∈ M.rtDivergenceGraph k) ∧
      ∀ (u : V) (g : W), HasWeakDivergenceOn volume M.domainOpens u g → ‖D u‖ ≤ C * ‖g‖ := by
  let T := F
  let S := I ∘L T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let J := T.toContinuousLinearEquiv.toContinuousLinearMap ∘L W1p.value ∘L S
  let D := T.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L W1p.gradient ∘L S
  have hJ (u : V) : J u = T (W1p.value (I (T.symm u))) := by simp [J, S]
  have hD (u : V) : D u = T.symm (W1p.gradient (I (T.symm u))) := by simp [D, S]
  have hr (u : V) : J u ∈ M.rtFamiliesL2 k := by
    rw [hJ]
    exact M.mem_rtFamiliesL2_of_mem_lagrangeSubmoduleW1p (hmem _)
  refine ⟨J, D, ⟨hr, fun u hu ↦ ?_⟩, fun u ↦ ?_, fun u ↦ ?_, fun u g h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := M.exists_mem_rtDivergenceGraph_iff.mpr hu
    obtain ⟨hd, hg'⟩ := M.mem_rtDivergenceGraph_one_iff.mp hg
    obtain ⟨v, rfl, hv⟩ := (LinearIsometryEquiv.hasWeakDivergenceOn_iff_exists_w1p e).mp hd
    rw [hJ, T.symm_apply_apply, hfix v (M.mem_lagrangeSubmoduleW1p_of_gradient_eq hv hg')]
  · rw [hJ, T.norm_map]
    simpa only [T.symm.norm_map] using hval (T.symm u)
  · obtain ⟨g, hg⟩ := M.exists_mem_rtDivergenceGraph_iff.mpr (hr u)
    have hd : HasWeakDivergenceOn volume M.domainOpens (J u) (D u) :=
      (LinearIsometryEquiv.hasWeakDivergenceOn_iff_exists_w1p e).mpr
        ⟨_, (hJ u).symm, by rw [hD, T.apply_symm_apply]⟩
    rwa [Lp.ext (hd.ae_eq (M.mem_rtDivergenceGraph_one_iff.mp hg).1)]
  · obtain ⟨v, rfl, hv⟩ := (LinearIsometryEquiv.hasWeakDivergenceOn_iff_exists_w1p e).mp h
    rw [hD, T.symm.norm_map, T.symm_apply_apply]
    exact (hgrad v).trans_eq (by rw [hv, T.norm_map])

/-- **Bounded commuting projections on interval meshes.** For each degree and fixed
shape and adjacent length bounds there is a single L² bound for both projections,
independent of the number of intervals, their sizes and the domain. The pressure
projection sends the weak divergence of any H(div) field to the exact discrete
divergence of its projected flux. -/
theorem exists_boundedCommutingProjection_div_one (k : ℕ) (σ τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh 1,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ≤ τ * (M.cell j).cellDiam) →
      ∃ J : Lp X 2 (volume.restrict M.domainOpens) →L[ℝ] Lp X 2 (volume.restrict M.domainOpens),
      ∃ Jb : Lp ℝ 2 (volume.restrict M.domainOpens) →L[ℝ] Lp ℝ 2 (volume.restrict M.domainOpens),
        LinearMap.IsProj (M.rtFamiliesL2 k) J ∧ LinearMap.IsProj (M.brokenPolyLp 2 k) Jb ∧
        ‖J‖ ≤ C ∧ ‖Jb‖ ≤ C ∧ ∀ (u : Lp X 2 (volume.restrict M.domainOpens))
          (g : Lp ℝ 2 (volume.restrict M.domainOpens)),
          HasWeakDivergenceOn volume M.domainOpens u g → (J u, Jb g) ∈ M.rtDivergenceGraph k := by
  obtain ⟨C, hC, h⟩ := exists_lagrangeProjection_norm_value_and_gradient_le
    (Nat.succ_pos k) σ τ
  refine ⟨C, hC, fun M hσ hτ ↦ ?_⟩
  obtain ⟨I, hmem, hfix, hval, hgrad⟩ := h M hσ hτ
  obtain ⟨J, D, hJ, hj, hd, hD⟩ := M.exists_interval_flux_projection I hmem hfix hval hgrad
  obtain ⟨_, _, R, hR⟩ := exists_hasWeakDivergenceOn_of_measure_ne_top
    (μ := volume) (Ω := M.domainOpens)
    ((measure_mono M.domainOpens_subset_domain).trans_lt M.isCompact_domain.measure_lt_top).ne
  -- D kills the kernel of divergence, so the choice of lift R has no effect.
  refine ⟨J, D ∘L R, hJ, ⟨fun g ↦ (M.rtDivergenceGraph_le_prod k (hd (R g))).2,
    fun g hg ↦ ?_⟩, J.opNorm_le_bound hC hj,
    ContinuousLinearMap.opNorm_le_bound _ hC (fun g ↦ hD _ _ (hR g).1), fun u g hu ↦ ?_⟩
  · have hRg := M.mem_rtDivergenceGraph_one_iff.mpr ⟨(hR g).1, hg⟩
    have he := hd (R g)
    rw [hJ.map_id _ (M.rtDivergenceGraph_le_prod k hRg).1] at he
    exact M.eq_of_mem_rtDivergenceGraph he hRg
  · have hz := hu.sub (hR g).1
    rw [sub_self] at hz
    have hzero := hD (u - R g) 0 (hz.congr_ae (Lp.coeFn_sub _ _).symm (Lp.coeFn_zero ..).symm)
    rw [norm_zero, mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at hzero
    rw [ContinuousLinearMap.comp_apply, ← hzero]
    exact hd u

end TauCeti.SimplicialMesh
