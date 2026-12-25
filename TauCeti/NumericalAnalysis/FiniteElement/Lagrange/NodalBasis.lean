/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# The nodal basis of the zero-boundary Lagrange space and its `L²` stability

At positive degree a Lagrange finite element function in `W^{1,p}_0(Ω)`, for `1 ≤ p < ∞` and the
open domain `Ω` of a mesh, is determined by its values at the global nodes that do not lie on the
boundary, and these values are arbitrary. This gives the nodal basis of the space, in which the
coordinates of a function are its nodal values.

On shape-regular meshes the `L²` norm of a Lagrange function `v` is bounded by its nodal values,
`‖v‖² ≤ C h ^ d ∑ₐ v(a)²`, and if the mesh is also quasi-uniform the two sides are equivalent.
Hence the nodal basis is `L²` stable with constants proportional to `h ^ (d / 2)` and
`h ^ (-d / 2)`, whose product does not depend on the mesh.

## Main definitions

* `TauCeti.SimplicialMesh.lagrangeInteriorNodesEquiv`: the linear equivalence between the
  zero-boundary Lagrange space and the values at the interior nodes.
* `TauCeti.SimplicialMesh.lagrangeNodalBasis`: the nodal basis, indexed by `Fin`.

## Main results

* `TauCeti.SimplicialMesh.lagrangeNodalBasis_apply`: the nodal basis functions have value `1` at
  their own interior node and `0` at the others.
* `TauCeti.SimplicialMesh.norm_sq_lagrangeNodalBasis_equivFun`: the squared Euclidean norm of the
  coordinates is the sum of the squared nodal values.
* `TauCeti.exists_norm_value_sq_le_sum_globalNodes`,
  `TauCeti.exists_sum_globalNodes_sq_le_norm_value_sq`: the norm equivalence.
* `TauCeti.exists_lagrangeNodalBasis_stable`: the `L²` stability of the nodal basis.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 6.2.7, p. 157.
-/

public section

noncomputable section

open Affine MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {d : ℕ}

/-! ### Norm equivalence with nodal values -/

section NormEquivalence

variable [NeZero d]

/-- On shape-regular cells, the values of a polynomial on the closed cell are bounded by its `L²`
norm: `q(x)² ≤ C h_K ^ (-d) ‖q‖²`. -/
private theorem exists_sq_le_mul_norm_value_sq (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (w : W1p volume K.cellOpen 2)
        {q : EuclideanSpace ℝ (Fin d) → ℝ}, q ∈ polynomialsDegLE (Fin d) k →
        ⇑(W1p.value w) =ᵐ[volume.restrict (K.cellOpen : Set (EuclideanSpace ℝ (Fin d)))] q →
        ∀ x ∈ K.closedInterior, K.cellDiam ^ d * q x ^ 2 ≤ C * ‖W1p.value w‖ ^ 2 := by
  obtain ⟨C, hC, hCK⟩ := exists_enorm_apply_le_mul_eLpNorm (d := d) k (p := 2) one_le_two σ
  refine ⟨C ^ 2, by positivity, fun K hK w q hq hw x hx ↦ ?_⟩
  have hh := K.cellDiam_pos
  have hpt := hCK K hK q hq x hx
  rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, ← K.coe_cellOpen,
    ← eLpNorm_congr_ae hw, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    Real.norm_eq_abs] at hpt
  set r : ℝ := -(d * (2 : ℝ≥0∞)⁻¹.toReal) with hr
  have hexp : (K.cellDiam ^ r) ^ 2 * K.cellDiam ^ d = 1 := by
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hh.le, ← Real.rpow_natCast _ d,
      ← Real.rpow_add hh, hr]
    convert Real.rpow_zero _ using 2
    simp
  calc K.cellDiam ^ d * q x ^ 2 = K.cellDiam ^ d * |q x| ^ 2 := by rw [sq_abs]
    _ ≤ K.cellDiam ^ d * (C * K.cellDiam ^ r * ‖W1p.value w‖) ^ 2 := by gcongr
    _ = C ^ 2 * ‖W1p.value w‖ ^ 2 * ((K.cellDiam ^ r) ^ 2 * K.cellDiam ^ d) := by ring
    _ = C ^ 2 * ‖W1p.value w‖ ^ 2 := by rw [hexp, mul_one]

variable {k : ℕ}

open scoped Classical in
/-- On one cell of a shape-regular mesh, the `L²` norm of a Lagrange function is bounded by its
values at the global nodes in that cell. -/
private theorem exists_norm_value_restrictL_sq_le (σ : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (u : W1p volume M.domainOpens 2), ∀ v ∈ M.lagrangeSpace k,
        W1p.value u =ᵐ[volume.restrict M.domainOpens] v → ∀ i,
        ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 ≤
          C * M.meshSize ^ d * ∑ a ∈ (M.finite_globalNodes k).toFinset with
            a ∈ (M.cell i).closedInterior, v a ^ 2 := by
  obtain ⟨C, _, hCK⟩ := exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le
    (d := d) (p := 2) σ k
  refine ⟨C ^ 2, by positivity, fun M hM u v hv huv i ↦ ?_⟩
  set S := ∑ a ∈ (M.finite_globalNodes k).toFinset with a ∈ (M.cell i).closedInterior, v a ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnode (α) : |(M.cellPolynomial k i ⟨v, hv⟩ : EuclideanSpace ℝ (Fin d) → ℝ)
      ((M.cell i).node k α)| ≤ √S := by
    have hmem := (M.cell i).node_mem_closedInterior hk α
    rw [← M.eqOn_cellPolynomial k ⟨v, hv⟩ i hmem]
    refine Real.abs_le_sqrt (Finset.single_le_sum (f := fun a ↦ v a ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.2 ⟨?_, hmem⟩))
    exact (M.finite_globalNodes k).mem_toFinset.2
      (M.range_node_subset_globalNodes k i (mem_range_self α))
  have h := hCK _ (hM i) _ (Submodule.coe_mem _)
    (M.value_restrictL_ae_cellPolynomial ⟨v, hv⟩ huv i) hnode
  have hh := (M.cell i).cellDiam_pos
  have hpow : ((M.cell i).cellDiam ^ ((d : ℝ) / (2 : ℝ≥0∞).toReal)) ^ 2 =
      (M.cell i).cellDiam ^ d := by
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hh.le, ← Real.rpow_natCast _ d]
    simp
  calc _ ≤ (C * (M.cell i).cellDiam ^ ((d : ℝ) / (2 : ℝ≥0∞).toReal) * √S) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ h) 2
        exact le_add_of_nonneg_right (by positivity)
    _ = C ^ 2 * (M.cell i).cellDiam ^ d * S := by
        rw [mul_pow, mul_pow, hpow, Real.sq_sqrt hS]
    _ ≤ C ^ 2 * M.meshSize ^ d * S := by
        gcongr
        rw [Simplex.cellDiam_def]
        exact M.diam_le_meshSize i

/-- **Nodal values bound the `L²` norm.** For every real `σ` and `k ≥ 1` there is `C ≥ 0` such that
on every mesh whose cells satisfy `h_K ≤ σ ρ_K`, a Sobolev function `u` whose value is a Lagrange
function `v` of degree `k` satisfies `‖u‖² ≤ C h ^ d ∑ₐ v(a)²`, where `h` is the mesh size and the
sum runs over the global nodes. -/
theorem exists_norm_value_sq_le_sum_globalNodes (σ : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (u : W1p volume M.domainOpens 2), ∀ v ∈ M.lagrangeSpace k,
        W1p.value u =ᵐ[volume.restrict M.domainOpens] v →
        ‖W1p.value u‖ ^ 2 ≤
          C * M.meshSize ^ d * ∑ a ∈ (M.finite_globalNodes k).toFinset, v a ^ 2 := by
  classical
  obtain ⟨C, hC, hcell⟩ := exists_norm_value_restrictL_sq_le (d := d) σ hk
  refine ⟨C * ⌊(1 + 2 * σ) ^ d⌋₊, by positivity, fun M hM u v hv huv ↦ ?_⟩
  set s := (M.finite_globalNodes k).toFinset
  have hsum : ‖W1p.value u‖ ^ 2 =
      ∑ i, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 := by
    simpa using M.norm_rpow_eq_sum_of_ae_eq two_ne_zero ENNReal.ofNat_ne_top (W1p.value u) _
      fun i ↦ W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) u
  -- Each node lies in boundedly many cells.
  calc ‖W1p.value u‖ ^ 2
      ≤ ∑ i, C * M.meshSize ^ d * ∑ a ∈ s with a ∈ (M.cell i).closedInterior, v a ^ 2 := by
        rw [hsum]
        exact Finset.sum_le_sum fun i _ ↦ hcell M hM u v hv huv i
    _ = C * M.meshSize ^ d *
          ∑ a ∈ s, ({i | a ∈ (M.cell i).closedInterior} : Set _).ncard * v a ^ 2 := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset]
        simp
    _ ≤ C * M.meshSize ^ d * ∑ a ∈ s, ⌊(1 + 2 * σ) ^ d⌋₊ * v a ^ 2 := by
        have := M.meshSize_nonneg
        gcongr with a _
        exact M.ncard_cells_meeting_le hM a
    _ = _ := by rw [← Finset.mul_sum]; ring

open scoped Classical in
/-- On one cell of a shape-regular and quasi-uniform mesh, the values of a Lagrange function at the
global nodes in that cell are bounded by its `L²` norm on the cell. -/
private theorem exists_sum_sq_le_norm_value_restrictL_sq (σ τ : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i, M.meshSize ≤ τ * (M.cell i).cellDiam) →
      ∀ (u : W1p volume M.domainOpens 2), ∀ v ∈ M.lagrangeSpace k,
        W1p.value u =ᵐ[volume.restrict M.domainOpens] v → ∀ i,
        M.meshSize ^ d * ∑ a ∈ (M.finite_globalNodes k).toFinset with
            a ∈ (M.cell i).closedInterior, v a ^ 2 ≤
          C * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 := by
  obtain ⟨C, hC, hCK⟩ := exists_sq_le_mul_norm_value_sq (d := d) σ k
  refine ⟨Fintype.card (LatticeIndex d k) * (|τ| ^ d * C), by positivity,
    fun M hM hτ u v hv huv i ↦ ?_⟩
  set W := ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖
  have hh := M.meshSize_nonneg
  -- There are boundedly many nodes in the cell, and the norm bounds the value at each.
  have hcard : ((M.finite_globalNodes k).toFinset.filter (· ∈ (M.cell i).closedInterior)).card ≤
      Fintype.card (LatticeIndex d k) := by
    refine (Finset.card_le_card (t := Finset.univ.image ((M.cell i).node k)) fun a ha ↦ ?_).trans
      Finset.card_image_le
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at ha
    have : a ∈ range ((M.cell i).node k) := M.globalNodes_inter_closedInterior k hk i ▸ ha
    simpa using this
  have hpt (a) (ha : a ∈ (M.cell i).closedInterior) :
      M.meshSize ^ d * v a ^ 2 ≤ |τ| ^ d * C * W ^ 2 := by
    have h := hCK _ (hM i) _ (Submodule.coe_mem _)
      (M.value_restrictL_ae_cellPolynomial ⟨v, hv⟩ huv i) a ha
    rw [← M.eqOn_cellPolynomial k ⟨v, hv⟩ i ha] at h
    have hle : M.meshSize ≤ |τ| * (M.cell i).cellDiam :=
      (hτ i).trans (mul_le_mul_of_nonneg_right (le_abs_self τ) (M.cell i).cellDiam_nonneg)
    calc M.meshSize ^ d * v a ^ 2 ≤ (|τ| * (M.cell i).cellDiam) ^ d * v a ^ 2 := by gcongr
      _ = |τ| ^ d * ((M.cell i).cellDiam ^ d * v a ^ 2) := by ring
      _ ≤ |τ| ^ d * (C * W ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  rw [Finset.mul_sum, mul_assoc]
  refine (Finset.sum_le_card_nsmul _ _ _ fun a ha ↦ hpt a (Finset.mem_filter.1 ha).2).trans ?_
  rw [nsmul_eq_mul]
  gcongr

/-- **The `L²` norm bounds the nodal values.** For all real `σ`, `τ` and `k ≥ 1` there is `C ≥ 0`
such that on every mesh whose cells satisfy `h_K ≤ σ ρ_K` and `h ≤ τ h_K`, where `h` is the mesh
size, a Sobolev function `u` whose value is a Lagrange function `v` of degree `k` satisfies
`h ^ d ∑ₐ v(a)² ≤ C ‖u‖²`, the sum running over the global nodes. -/
theorem exists_sum_globalNodes_sq_le_norm_value_sq (σ τ : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i, M.meshSize ≤ τ * (M.cell i).cellDiam) →
      ∀ (u : W1p volume M.domainOpens 2), ∀ v ∈ M.lagrangeSpace k,
        W1p.value u =ᵐ[volume.restrict M.domainOpens] v →
        M.meshSize ^ d * ∑ a ∈ (M.finite_globalNodes k).toFinset, v a ^ 2 ≤
          C * ‖W1p.value u‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hcell⟩ := exists_sum_sq_le_norm_value_restrictL_sq (d := d) σ τ hk
  refine ⟨C, hC, fun M hM hτ u v hv huv ↦ ?_⟩
  set s := (M.finite_globalNodes k).toFinset
  have hh := M.meshSize_nonneg
  have hsum : ‖W1p.value u‖ ^ 2 =
      ∑ i, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 := by
    simpa using M.norm_rpow_eq_sum_of_ae_eq two_ne_zero ENNReal.ofNat_ne_top (W1p.value u) _
      fun i ↦ W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) u
  -- Each node lies in at least one cell.
  calc M.meshSize ^ d * ∑ a ∈ s, v a ^ 2
      ≤ M.meshSize ^ d * ∑ a ∈ s, ∑ i with a ∈ (M.cell i).closedInterior, v a ^ 2 := by
        gcongr with a ha
        obtain ⟨i, hi⟩ := M.mem_domain.1 (M.globalNodes_subset_domain k hk
          ((M.finite_globalNodes k).mem_toFinset.1 ha))
        exact Finset.single_le_sum (f := fun _ ↦ v a ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    _ = ∑ i, M.meshSize ^ d * ∑ a ∈ s with a ∈ (M.cell i).closedInterior, v a ^ 2 := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
    _ ≤ _ := by
        rw [hsum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hcell M hM hτ u v hv huv i

end NormEquivalence

/-! ### The nodal basis -/

namespace SimplicialMesh

variable (M : SimplicialMesh d) {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k : ℕ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

variable (p) in
/-- The values of a zero-boundary Lagrange function at the interior nodes, as a linear map; bundled
as `TauCeti.SimplicialMesh.lagrangeInteriorNodesEquiv`. -/
private def lagrangeInteriorNodesMap (hk : 0 < k) :
    M.lagrangeSubmoduleW1p0 k M.domainOpens p →ₗ[ℝ] (M.interiorNodes k → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (inclusion (M.interiorNodes_subset_globalNodes k))) ∘ₗ
    (M.lagrangeNodesEquiv k hk).toLinearMap ∘ₗ (M.lagrangeEquivW1p k p).symm.toLinearMap ∘ₗ
      (W1p0 volume M.domainOpens p).subtype.restrict
        fun _ hu ↦ M.mem_lagrangeSubmoduleW1p0_iff.1 hu

private theorem lagrangeInteriorNodesMap_apply (hk : 0 < k)
    (u : M.lagrangeSubmoduleW1p0 k M.domainOpens p) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ M.lagrangeSpace k)
    (huv : W1p.value ((u : W1p0 volume M.domainOpens p) : W1p volume M.domainOpens p)
      =ᵐ[volume.restrict M.domainOpens] v) (a : M.interiorNodes k) :
    M.lagrangeInteriorNodesMap p hk u a = v a := by
  have h : (M.lagrangeEquivW1p k p).symm ⟨u, M.mem_lagrangeSubmoduleW1p0_iff.1 u.property⟩ =
      ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq _).2
      (Subtype.ext ((M.coe_lagrangeEquivW1p_eq_iff ⟨v, hv⟩ _).2 huv).symm)
  exact (M.lagrangeNodesEquiv_apply k hk _ _).trans (congrArg (fun w ↦ w.val a.val) h)

private theorem lagrangeInteriorNodesMap_bijective (hk : 0 < k) (hp : p ≠ ∞) :
    Function.Bijective (M.lagrangeInteriorNodesMap p hk) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨v, hv, hv0, huv⟩ := (M.mem_lagrangeSubmoduleW1p_and_mem_w1p0Submodule_iff hp).1
      ⟨M.mem_lagrangeSubmoduleW1p0_iff.1 u.property, (u : W1p0 volume M.domainOpens p).property⟩
    have hzero : (⟨v, hv⟩ : M.lagrangeSpace k) = 0 := by
      refine (M.lagrangeNodesEquiv k hk).injective (funext fun a ↦ ?_)
      rw [map_zero, lagrangeNodesEquiv_apply, Pi.zero_apply]
      by_cases ha : a.val ∈ frontier M.domain
      · exact hv0 ha
      · exact (M.lagrangeInteriorNodesMap_apply hk u hv huv
          ⟨a, (M.mem_interiorNodes k).2 ⟨a.property, ha⟩⟩).symm.trans (congrFun hu _)
    refine Subtype.ext (Subtype.ext (W1p.ext_value_ae (huv.trans ?_)))
    have hv0 : v = 0 := by simpa only [Submodule.coe_zero] using congrArg Subtype.val hzero
    rw [hv0]
    exact W1p.value_zero_ae.symm
  · obtain ⟨v, hv, hvc⟩ := M.exists_mem_lagrangeSpace_eqOn_nodes hk
      (fun x ↦ if hx : x ∈ M.interiorNodes k then c ⟨x, hx⟩ else 0)
    have hv0 : EqOn v 0 (frontier M.domain) :=
      (M.eqOn_frontier_iff_eqOn_globalNodes hk hv (zero_mem _)).2 fun x hx ↦ by
        exact (hvc hx.1).trans (dite_eq_right fun h ↦ ((M.mem_interiorNodes k).1 h).2 hx.2)
    obtain ⟨u, hu, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace hp hv hv0
    refine ⟨⟨u, M.mem_lagrangeSubmoduleW1p0_iff.2 (M.mem_lagrangeSubmoduleW1p_iff.2 ⟨v, hv, hu⟩)⟩,
      funext fun a ↦ ?_⟩
    exact (M.lagrangeInteriorNodesMap_apply hk _ hv hu a).trans
      ((hvc (M.interiorNodes_subset_globalNodes k a.property)).trans (dite_eq_left a.property))

/-- **Nodal values of zero-boundary Lagrange functions.** At positive degree and for `p < ∞`, the
Lagrange finite element functions in `W^{1,p}_0(Ω)`, for the open domain `Ω` of the mesh, are
linearly equivalent to the real functions on the interior nodes: a finite element function is sent
to the values of its continuous representative. -/
def lagrangeInteriorNodesEquiv (hΩ : M.domainOpens = Ω) (hk : 0 < k) (hp : p ≠ ∞) :
    M.lagrangeSubmoduleW1p0 k Ω p ≃ₗ[ℝ] (M.interiorNodes k → ℝ) := by
  subst hΩ
  exact LinearEquiv.ofBijective _ (M.lagrangeInteriorNodesMap_bijective hk hp)

/-- The nodal values of a zero-boundary Lagrange finite element function are the values of the
Lagrange function representing it. -/
theorem lagrangeInteriorNodesEquiv_apply (hΩ : M.domainOpens = Ω) (hk : 0 < k) (hp : p ≠ ∞)
    (u : M.lagrangeSubmoduleW1p0 k Ω p) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ M.lagrangeSpace k)
    (huv : W1p.value ((u : W1p0 volume Ω p) : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set _)] v)
    (a : M.interiorNodes k) : M.lagrangeInteriorNodesEquiv hΩ hk hp u a = v a := by
  subst hΩ
  exact M.lagrangeInteriorNodesMap_apply hk u hv huv a

/-- The Lagrange function representing the finite element function with prescribed values `c` at the
interior nodes takes these values there. -/
theorem lagrangeInteriorNodesEquiv_symm_apply (hΩ : M.domainOpens = Ω) (hk : 0 < k) (hp : p ≠ ∞)
    (c : M.interiorNodes k → ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace k)
    (hcv : W1p.value (((M.lagrangeInteriorNodesEquiv hΩ hk hp).symm c : W1p0 volume Ω p) :
      W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set _)] v)
    (a : M.interiorNodes k) : v a = c a := by
  rw [← M.lagrangeInteriorNodesEquiv_apply hΩ hk hp _ hv hcv, LinearEquiv.apply_symm_apply]

/-- The dimension of the zero-boundary Lagrange space is the number of interior nodes. -/
theorem finrank_lagrangeSubmoduleW1p0 (hΩ : M.domainOpens = Ω) (hk : 0 < k) (hp : p ≠ ∞) :
    finrank ℝ (M.lagrangeSubmoduleW1p0 k Ω p) = (M.interiorNodes k).ncard := by
  let := Fintype.ofFinite (M.interiorNodes k)
  rw [(M.lagrangeInteriorNodesEquiv hΩ hk hp).finrank_eq, finrank_fintype_fun_eq_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The **nodal basis** of the Lagrange finite element functions in `W^{1,p}_0(Ω)`, for the open
domain `Ω` of the mesh, at positive degree and for `p < ∞`. The interior nodes are enumerated by
`Finite.equivFinOfCardEq`; the coordinates of a function are its nodal values. -/
def lagrangeNodalBasis (hΩ : M.domainOpens = Ω) (hk : 0 < k) (hp : p ≠ ∞) :
    Basis (Fin (M.interiorNodes k).ncard) ℝ (M.lagrangeSubmoduleW1p0 k Ω p) :=
  (Basis.ofEquivFun (M.lagrangeInteriorNodesEquiv hΩ hk hp)).reindex
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _))

/-- The coordinates of a function in the nodal basis are its values at the interior nodes. -/
@[simp]
theorem lagrangeNodalBasis_repr_apply (hΩ : M.domainOpens = Ω) (hk : 0 < k) (hp : p ≠ ∞)
    (u : M.lagrangeSubmoduleW1p0 k Ω p) (i : Fin (M.interiorNodes k).ncard) :
    (M.lagrangeNodalBasis hΩ hk hp).repr u i =
      M.lagrangeInteriorNodesEquiv hΩ hk hp u
        ((Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm i) := by
  rw [lagrangeNodalBasis, Basis.repr_reindex_apply, Basis.ofEquivFun_repr_apply]

/-- The nodal basis functions are dual to the interior nodes: the `i`-th one has value `1` at the
`i`-th interior node and `0` at the others. -/
@[simp]
theorem lagrangeNodalBasis_apply [DecidableEq (M.interiorNodes k)] (hΩ : M.domainOpens = Ω)
    (hk : 0 < k) (hp : p ≠ ∞) (i : Fin (M.interiorNodes k).ncard) :
    M.lagrangeNodalBasis hΩ hk hp i =
      (M.lagrangeInteriorNodesEquiv hΩ hk hp).symm
        (Pi.single ((Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm i) 1) := by
  rw [lagrangeNodalBasis, Basis.reindex_apply, Basis.coe_ofEquivFun]

/-- The squared Euclidean norm of the coordinates in the nodal basis is the sum of the squared
values of the representing Lagrange function over all global nodes. -/
theorem norm_sq_lagrangeNodalBasis_equivFun (hΩ : M.domainOpens = Ω) (hk : 0 < k) (hp : p ≠ ∞)
    (u : M.lagrangeSubmoduleW1p0 k Ω p) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ M.lagrangeSpace k)
    (huv : W1p.value ((u : W1p0 volume Ω p) : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set _)] v) :
    ‖WithLp.toLp 2 ((M.lagrangeNodalBasis hΩ hk hp).equivFun u)‖ ^ 2 =
      ∑ a ∈ (M.finite_globalNodes k).toFinset, v a ^ 2 := by
  subst hΩ
  -- The representing Lagrange function is unique, so it vanishes on the boundary.
  have hv0 : EqOn v 0 (frontier M.domain) := by
    obtain ⟨w, hw, hw0, huw⟩ := (M.mem_lagrangeSubmoduleW1p_and_mem_w1p0Submodule_iff hp).1
      ⟨M.mem_lagrangeSubmoduleW1p0_iff.1 u.property, (u : W1p0 volume M.domainOpens p).property⟩
    rwa [M.eq_of_ae_eq_of_mem_lagrangeSpace hv hw (huv.symm.trans huw)]
  classical
  let := Fintype.ofFinite (M.interiorNodes k)
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Basis.equivFun_apply, lagrangeNodalBasis_repr_apply,
    M.lagrangeInteriorNodesEquiv_apply rfl hk hp u hv huv]
  rw [Equiv.sum_comp (Finite.equivFinOfCardEq (Nat.card_coe_set_eq (M.interiorNodes k))).symm
      (fun a ↦ v a ^ 2),
    ← Finset.sum_subtype ((M.finite_globalNodes k).toFinset.filter (· ∉ frontier M.domain))
      (fun a ↦ by simp) fun a ↦ v a ^ 2]
  -- The nodes on the boundary do not contribute.
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha ha' ↦ ?_
  have hfr : a ∈ frontier M.domain := by
    by_contra h
    exact ha' (Finset.mem_filter.2 ⟨ha, h⟩)
  rw [hv0 hfr, Pi.zero_apply, sq, mul_zero]

end SimplicialMesh

/-- **`L²` stability of the nodal basis** (Brenner–Scott, Lemma 6.2.7). For all real `σ`, `τ` and
`k ≥ 1` there is `C ≥ 0` such that on every mesh of open domain `Ω` whose cells satisfy
`h_K ≤ σ ρ_K` and `h ≤ τ h_K`, where `h` is the mesh size, the function `∑ xᵢ φᵢ` with coordinates
`x` in the nodal basis of the zero-boundary Lagrange space of degree `k` satisfies
`‖∑ xᵢ φᵢ‖_{L²} ≤ C h ^ (d / 2) ‖x‖` and `‖x‖ ≤ C h ^ (-d / 2) ‖∑ xᵢ φᵢ‖_{L²}`. -/
theorem exists_lagrangeNodalBasis_stable [NeZero d] (σ τ : ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      (∀ i, M.meshSize ≤ τ * (M.cell i).cellDiam) →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : M.domainOpens = Ω)
        (x : Fin (M.interiorNodes k).ncard → ℝ),
        let u : W1p0 volume Ω 2 :=
          (M.lagrangeNodalBasis (p := 2) hΩ hk ENNReal.ofNat_ne_top).equivFun.symm x
        ‖W1p.value (u : W1p volume Ω 2)‖ ≤ C * √(M.meshSize ^ d) * ‖WithLp.toLp 2 x‖ ∧
          ‖WithLp.toLp 2 x‖ ≤ C * (√(M.meshSize ^ d))⁻¹ * ‖W1p.value (u : W1p volume Ω 2)‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_value_sq_le_sum_globalNodes (d := d) σ hk
  obtain ⟨C₂, _, h₂⟩ := exists_sum_globalNodes_sq_le_norm_value_sq (d := d) σ τ hk
  refine ⟨√(max C₁ C₂), Real.sqrt_nonneg _, fun M hM hτ Ω hΩ x ↦ ?_⟩
  subst hΩ
  intro u
  set U := (M.lagrangeNodalBasis (p := 2) rfl hk ENNReal.ofNat_ne_top).equivFun.symm x with hU
  obtain ⟨v, hv, -, huv⟩ :=
    (M.mem_lagrangeSubmoduleW1p_and_mem_w1p0Submodule_iff (p := 2) ENNReal.ofNat_ne_top).1
      ⟨M.mem_lagrangeSubmoduleW1p0_iff.1 U.property, u.property⟩
  have hx : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ a ∈ (M.finite_globalNodes k).toFinset, v a ^ 2 := by
    rw [← M.norm_sq_lagrangeNodalBasis_equivFun rfl hk ENNReal.ofNat_ne_top U hv huv, hU,
      LinearEquiv.apply_symm_apply]
  have hh := pow_nonneg M.meshSize_nonneg d
  have h₁' := h₁ M hM u v hv huv
  have h₂' := h₂ M hM hτ u v hv huv
  rw [← hx] at h₁' h₂'
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (hC₁.trans (le_max_left _ _)), Real.sq_sqrt hh]
    refine h₁'.trans ?_
    gcongr
    exact le_max_left _ _
  · rcases hh.eq_or_lt with h0 | hpos
    · -- A mesh of size zero has no cells, hence no nodes.
      have hnodes : M.globalNodes k = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha ↦ ?_
        obtain ⟨i, -⟩ := (M.mem_globalNodes k).1 ha
        have hpos := (M.cell i).cellDiam_pos.trans_le
          ((M.cell i).cellDiam_def ▸ M.diam_le_meshSize i)
        exact (pow_pos hpos d).ne h0
      have hx0 : ‖WithLp.toLp 2 x‖ = 0 := by
        rw [← sq_eq_zero_iff, hx]
        simp [hnodes]
      rw [hx0]
      positivity
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (hC₁.trans (le_max_left _ _)), inv_pow, Real.sq_sqrt hh]
      rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      refine h₂'.trans ?_
      gcongr
      exact le_max_right _ _

end TauCeti
