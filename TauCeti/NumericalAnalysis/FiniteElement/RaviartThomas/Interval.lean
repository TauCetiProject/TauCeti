/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.OneDimensional
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interval
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Lifting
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

namespace TauCeti.SimplicialMesh

variable (M : SimplicialMesh 1) {k : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin 1)
local notation "μM" => volume.restrict (M.domainOpens : Set X)
local notation "V" => Lp X 2 μM
local notation "W" => Lp ℝ 2 μM
local notation "e" => OrthonormalBasis.repr (OrthonormalBasis.singleton (Fin 1) ℝ)
local notation "F" => LinearIsometryEquiv.compLpₗᵢ e 2 μM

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
  refine ⟨fun h ↦ ⟨M.hasWeakDivergenceOn_of_mem_rtDivergenceGraph h,
    (M.rtDivergenceGraph_le_prod k h).2⟩, ?_⟩
  rintro ⟨hd, hg⟩
  obtain ⟨v, hv, hgrad⟩ := (LinearIsometryEquiv.hasWeakDivergenceOn_iff_exists_w1p e).mp hd
  have hu := M.mem_rtFamiliesL2_of_mem_lagrangeSubmoduleW1p
    (M.mem_lagrangeSubmoduleW1p_of_gradient_eq hgrad hg)
  rw [hv] at hu
  obtain ⟨q, hq⟩ := M.exists_mem_rtDivergenceGraph_iff.mpr hu
  rwa [Lp.ext (hd.ae_eq (M.hasWeakDivergenceOn_of_mem_rtDivergenceGraph hq))]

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
    rwa [Lp.ext (hd.ae_eq (M.hasWeakDivergenceOn_of_mem_rtDivergenceGraph hg))]
  · obtain ⟨v, rfl, hv⟩ := (LinearIsometryEquiv.hasWeakDivergenceOn_iff_exists_w1p e).mp h
    rw [hD, T.symm.norm_map, T.symm_apply_apply]
    exact (hgrad v).trans_eq (by rw [hv, T.norm_map])

/-- **Bounded commuting projections on interval meshes.** For each degree and fixed
adjacent length ratio bound there is a single L² bound for both projections,
independent of the number of intervals, their sizes and the domain. The pressure
projection sends the weak divergence of any H(div) field to the exact discrete
divergence of its projected flux. -/
theorem exists_boundedCommutingProjection_div_one (k : ℕ) (τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh 1,
      (∀ i j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ≤ τ * (M.cell j).cellDiam) →
      ∃ J : Lp X 2 (volume.restrict M.domainOpens) →L[ℝ] Lp X 2 (volume.restrict M.domainOpens),
      ∃ Jb : Lp ℝ 2 (volume.restrict M.domainOpens) →L[ℝ] Lp ℝ 2 (volume.restrict M.domainOpens),
        LinearMap.IsProj (M.rtFamiliesL2 k) J ∧ LinearMap.IsProj (M.brokenPolyLp 2 k) Jb ∧
        ‖J‖ ≤ C ∧ ‖Jb‖ ≤ C ∧ ∀ (u : Lp X 2 (volume.restrict M.domainOpens))
          (g : Lp ℝ 2 (volume.restrict M.domainOpens)),
          HasWeakDivergenceOn volume M.domainOpens u g → (J u, Jb g) ∈ M.rtDivergenceGraph k := by
  obtain ⟨C, hC, h⟩ := exists_lagrangeProjection_norm_value_and_gradient_le
    (Nat.succ_pos k) τ
  refine ⟨C, hC, fun M hτ ↦ ?_⟩
  obtain ⟨I, hmem, hfix, hval, hgrad⟩ := h M hτ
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
