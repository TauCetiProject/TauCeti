/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Adjoint
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.Analysis.InnerProductSpace.Projection.Moments
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.NumericalAnalysis.FiniteElement.HDivConformity

/-!
# Pressure reconstruction for commuting Raviart–Thomas projections

The two projections in the divergence square can be obtained from a single linear
reconstruction of broken pressures in H¹₀. The reconstruction must preserve pressure
moments and control two norms, the L² norm of its value and the L² norm of its gradient.
The latter is compared to the orthogonal projection of the gradient onto the conforming
flux space. This projection is determined by the pressure moments alone, by integration
by parts.

Conversely, every bounded commuting pair gives such a reconstruction by taking the
adjoint of the pressure projection. The equivalence preserves the bounds, so it can be
applied uniformly to families of meshes. In particular, the orthogonal pressure
projection is ruled out on every nonempty mesh, since its adjoint fixes constants.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Theorem 23.12, p. 296 (the commuting projections).
-/

public section

open MeasureTheory ContinuousLinearMap Submodule
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "μΩ" => volume.restrict (M.domainOpens : Set E)
local notation "V" => Lp E 2 μΩ
local notation "W" => Lp ℝ 2 μΩ
local notation "H" => W1p volume M.domainOpens 2
local notation "H₀" => W1p0 volume M.domainOpens 2
local notation "X" => M.rtFamiliesL2 k
local notation "Q" => M.brokenPolyLp 2 k

/-- The discrete divergence graph is contained in the weak divergence graph. -/
theorem hasWeakDivergenceOn_of_mem_rtDivergenceGraph {v : V} {g : W}
    (h : (v, g) ∈ M.rtDivergenceGraph k) : HasWeakDivergenceOn volume M.domainOpens v g := by
  obtain ⟨w, hw, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp h
  exact M.hasWeakDivergenceOn_of_mem_rtFamilies hw (M.coeFn_brokenPolyFieldToL2 w)
    (M.coeFn_brokenPolyToLp 2 _)

/-- The formal divergence of discrete fields is bounded in L² for each fixed mesh.
Its operator norm need not be bounded under refinement. -/
theorem exists_continuousLinearMap_rtDivergence (k : ℕ) :
    ∃ D : (M.rtFamiliesL2 k) →L[ℝ] W,
      ∀ v : M.rtFamiliesL2 k, ((v : V), D v) ∈ M.rtDivergenceGraph k := by
  choose f hf using fun v : M.rtFamiliesL2 k ↦ M.exists_mem_rtDivergenceGraph_iff.mpr v.property
  let D : (M.rtFamiliesL2 k) →ₗ[ℝ] W :=
    { toFun := f
      map_add' := fun v w ↦ M.eq_of_mem_rtDivergenceGraph (hf (v + w))
        ((M.rtDivergenceGraph k).add_mem (hf v) (hf w))
      map_smul' := fun c v ↦ M.eq_of_mem_rtDivergenceGraph (hf (c • v))
        ((M.rtDivergenceGraph k).smul_mem c (hf v)) }
  exact ⟨D.toContinuousLinearMap, hf⟩

variable {M}

/-- The adjoint of the scalar map of any bounded commuting pair takes values in H¹₀.
The flux map preserves the moments against the resulting gradients if it fixes the
discrete fluxes. Neither map is required to be a projection for the first conclusion. -/
theorem exists_valueL_eq_adjoint_of_mem_rtDivergenceGraph
    {J : V →L[ℝ] V} {Jb : W →L[ℝ] W}
    (hcomm : ∀ (v : V) (g : W), HasWeakDivergenceOn volume M.domainOpens v g →
      (J v, Jb g) ∈ M.rtDivergenceGraph k) (q : W) :
    ∃ u : H₀, W1p0.valueL u = adjoint Jb q ∧
      (LinearMap.IsProj X J → ∀ v : V,
        ⟪J v, W1p.gradient (u : H)⟫ = ⟪v, W1p.gradient (u : H)⟫) := by
  obtain ⟨D, hD⟩ := M.exists_continuousLinearMap_rtDivergence k
  let T := D.comp ((X).orthogonalProjectionOnto.comp J)
  have ht (v : V) (g : W) (hv : HasWeakDivergenceOn volume M.domainOpens v g) :
      T v = Jb g := by
    have hm := (M.rtDivergenceGraph_le_prod k (hcomm v g hv)).1
    apply M.eq_of_mem_rtDivergenceGraph _ (hcomm v g hv)
    simpa only [T, comp_apply, ← starProjection_apply, starProjection_eq_self_iff.mpr hm]
      using hD ((X).orthogonalProjectionOnto (J v))
  obtain ⟨u, hu, hg⟩ := W1p0.exists_valueL_eq_and_gradient_eq_iff
    (μ := volume) (Ω := M.domainOpens) (f := adjoint Jb q) (F := -adjoint T q) |>.mpr
      (fun v g hv ↦ by
        rw [inner_neg_right, adjoint_inner_right, adjoint_inner_right, ht v g hv])
  refine ⟨u, hu, fun hJ v ↦ ?_⟩
  rw [hg, inner_neg_right, inner_neg_right, adjoint_inner_right, adjoint_inner_right]
  simp only [T, comp_apply, hJ.map_id _ (hJ.map_mem v)]

private theorem exists_pressureReconstruction_of_commutingProjection
    {J : V →L[ℝ] V} {Jb : W →L[ℝ] W}
    (hJ : LinearMap.IsProj X J) (hb : LinearMap.IsProj Q Jb)
    (hcomm : ∀ (v : V) (g : W), HasWeakDivergenceOn volume M.domainOpens v g →
      (J v, Jb g) ∈ M.rtDivergenceGraph k) :
    ∃ R : Q →ₗ[ℝ] H₀, ∀ q : Q,
      (Q).starProjection (W1p0.valueL (R q)) = q ∧
      ‖W1p0.valueL (R q)‖ ≤ ‖Jb‖ * ‖q‖ ∧
      ∀ v : V, ⟪J v, W1p.gradient (R q : H)⟫ = ⟪v, W1p.gradient (R q : H)⟫ := by
  choose r hr ht using fun q : Q ↦ exists_valueL_eq_adjoint_of_mem_rtDivergenceGraph hcomm q
  let A := (adjoint Jb).toLinearMap.comp (Q).subtype
  let R := A.codRestrictOfInjective W1p0.valueL.toLinearMap W1p0.valueL_injective
    (fun q ↦ ⟨r q, hr q⟩)
  have hR (q : Q) : W1p0.valueL (R q) = adjoint Jb q := by
    simpa only [R, A, coe_coe, LinearMap.comp_apply, subtype_apply] using
      LinearMap.codRestrictOfInjective_comp_apply A W1p0.valueL.toLinearMap
        W1p0.valueL_injective (fun a ↦ ⟨r a, hr a⟩) q
  have he (q : Q) : R q = r q := W1p0.valueL_injective ((hR q).trans (hr q).symm)
  refine ⟨R, fun q ↦ ⟨?_, ?_, by rw [he]; exact ht q hJ⟩⟩
  · rw [hR q]
    apply eq_starProjection_of_mem_of_inner_eq_zero q.property
    intro w hw
    rw [inner_sub_left, adjoint_inner_left, hb.map_id w hw, sub_self]
  · rw [hR q, ← LinearIsometryEquiv.norm_map adjoint Jb,
      ← Submodule.norm_coe q]
    exact (adjoint Jb).le_opNorm _

variable (M)

/-- **Criterion for L²-bounded commuting projections.** For a common bound `C ≥ 1`,
a pair of projections commuting on all of H(div) exists exactly when there is a
linear reconstruction `R` of broken pressures in H¹₀ preserving all broken polynomial
moments, with L² bound `C` and gradient bounded by `C` times the norm of its
Raviart–Thomas projection. No bound on the discrete divergence operator enters `C`. -/
theorem exists_commutingProjection_iff_exists_pressureReconstruction {C : ℝ} (hC : 1 ≤ C) :
    (∃ J : V →L[ℝ] V, ∃ Jb : W →L[ℝ] W,
      LinearMap.IsProj X J ∧ LinearMap.IsProj Q Jb ∧ ‖J‖ ≤ C ∧ ‖Jb‖ ≤ C ∧
      ∀ (v : V) (g : W), HasWeakDivergenceOn volume M.domainOpens v g →
        (J v, Jb g) ∈ M.rtDivergenceGraph k) ↔
    ∃ R : Q →ₗ[ℝ] H₀, ∀ q : Q,
      (Q).starProjection (W1p0.valueL (R q)) = q ∧ ‖W1p0.valueL (R q)‖ ≤ C * ‖q‖ ∧
      ‖W1p.gradient (R q : H)‖ ≤ C * ‖(X).starProjection (W1p.gradient (R q : H))‖ := by
  let G : H₀ →ₗ[ℝ] V := W1p.gradient.toLinearMap.comp (w1p0Submodule volume
    M.domainOpens 2).toSubmodule.subtype
  have hG (u : H₀) : G u = W1p.gradient (u : H) := by
    simp only [G, LinearMap.comp_apply, subtype_apply, coe_coe]
  constructor
  · rintro ⟨J, Jb, hJ, hb, hn, hnb, hcomm⟩
    obtain ⟨R, hr⟩ := exists_pressureReconstruction_of_commutingProjection hJ hb hcomm
    have ht := ((X).exists_isProj_inner_eq_iff (LinearMap.range (G.comp R)) hC).mp
      ⟨J, hJ, hn, by
        rintro v _ ⟨q, rfl⟩
        rw [LinearMap.comp_apply, hG]
        exact (hr q).2.2 v⟩
    refine ⟨R, fun q ↦ ⟨(hr q).1, (hr q).2.1.trans (by gcongr), ht _ ⟨q, ?_⟩⟩⟩
    rw [LinearMap.comp_apply, hG]
  rintro ⟨R, hr⟩
  obtain ⟨J, hJ, hn, ht⟩ :=
    ((X).exists_isProj_inner_eq_iff (LinearMap.range (G.comp R)) hC).mpr (by
      rintro _ ⟨q, rfl⟩
      rw [LinearMap.comp_apply, hG]
      exact (hr q).2.2)
  let B := W1p0.valueL.toLinearMap.comp R
  have hB (q : Q) : B q = W1p0.valueL (R q) := by rw [LinearMap.comp_apply, coe_coe]
  obtain ⟨Jb, hb, hnb, hs⟩ :=
    ((Q).exists_isProj_inner_eq_iff (LinearMap.range B) hC).mpr (by
      rintro _ ⟨q, rfl⟩
      rw [hB, (hr q).1, norm_coe]
      exact (hr q).2.1)
  refine ⟨J, Jb, hJ, hb, hn, hnb, fun v g hv ↦ ?_⟩
  obtain ⟨p, hp⟩ := M.exists_mem_rtDivergenceGraph_iff.mpr (hJ.map_mem v)
  -- Test the divergence discrepancy against its own reconstruction.
  let q : Q := ⟨p - Jb g, (Q).sub_mem (M.rtDivergenceGraph_le_prod k hp).2 (hb.map_mem g)⟩
  have hf := ht v _ (LinearMap.mem_range_self (G.comp R) q)
  have hw := hs g _ (LinearMap.mem_range_self B q)
  rw [LinearMap.comp_apply, hG, hasWeakDivergenceOn_iff_inner_gradient.mp
    (M.hasWeakDivergenceOn_of_mem_rtDivergenceGraph hp) (R q),
    hasWeakDivergenceOn_iff_inner_gradient.mp hv (R q), neg_inj] at hf
  rw [hB] at hw
  have hz : ⟪(q : W), (q : W)⟫ = 0 := by
    calc
      _ = ⟪(q : W), W1p0.valueL (R q)⟫ := by
        rw [← inner_starProjection_right_of_mem q.property (W1p0.valueL (R q)), (hr q).1]
      _ = 0 := by simp only [q, inner_sub_left, hf, hw, sub_self]
  have he : p = Jb g := sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  rwa [← he]

/-- On a nonempty mesh there is no bounded linear flux map commuting with the broken
orthogonal pressure projection, even without requiring the flux map to fix discrete
fields. Indeed, the pressure adjoint would send the constant one to itself in H¹₀. -/
theorem not_exists_commuting_starProjection_brokenPolyLp
    (hne : (M.domainOpens : Set E).Nonempty) (k : ℕ) :
    ¬ ∃ J : V →L[ℝ] V, ∀ (v : V) (g : W), HasWeakDivergenceOn volume M.domainOpens v g →
      (J v, (M.brokenPolyLp 2 k).starProjection g) ∈ M.rtDivergenceGraph k := by
  rintro ⟨J, hcomm⟩
  let f : H := W1p.const 1
  have hf : W1p.value f ∈ M.brokenPolyLp 2 k := by
    refine M.mem_brokenPolyLp_iff.mpr fun i ↦ ⟨1, by simp, ?_⟩
    filter_upwards [M.ae_restrict_domainOpens_iff.mp (W1p.value_const_ae (p := 2) 1) i] with x hx
    simpa [f] using hx
  obtain ⟨u, hu, -⟩ := exists_valueL_eq_adjoint_of_mem_rtDivergenceGraph hcomm (W1p.value f)
  have he : (u : H) = f := by
    apply W1p.ext_value
    rw [← W1p0.valueL_apply, hu]
    apply ext_inner_left ℝ
    intro x
    rw [adjoint_inner_right, inner_starProjection_left_of_mem hf]
  have hmem : f ∈ w1p0Submodule volume M.domainOpens 2 := he ▸ u.property
  have hb := M.isCompact_domain.isBounded.subset M.domainOpens_subset_domain
  cases d with
  | zero => exact NeZero.ne 0 rfl
  | succ n => exact W1p.const_notMem_w1p0Submodule hne hb one_ne_zero hmem

end TauCeti.SimplicialMesh
