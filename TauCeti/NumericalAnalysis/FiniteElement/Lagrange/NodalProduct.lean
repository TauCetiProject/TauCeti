/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Interpolation

/-!
# Nodal interpolation of products with a cutoff function

The product of a Lagrange finite element function `v` with a cutoff function `θ` is not a finite
element function. Its nodal interpolant `I_h(θ v)`, the Lagrange function with the values
`θ(a) v(a)` at the global nodes `a`, is one, and it is linear in `v` and in `θ`. This file defines
it (`TauCeti.SimplicialMesh.nodalMul`) and proves that it is stable in the energy seminorm: on a
cell `K` with `h_K ≤ σ ρ_K`, if `θ` is `L`-Lipschitz on `K`, then for every point `x` of `K`

`‖∇ I_h(θ v)‖_{Lᵖ(K)} ≤ |θ(x)| ‖∇v‖_{Lᵖ(K)} + C L ‖v‖_{Lᵖ(K)}`

with `C` depending only on the dimension, the degree, `p` and `σ`
(`TauCeti.SimplicialMesh.exists_norm_gradient_nodalMul_le`). This is the discrete counterpart of
`∇(θ v) = θ ∇v + v ∇θ`. With `θ` running through a partition of unity it localizes finite element
functions, which is how overlapping domain decomposition methods split them.

For the proof, `I_h(θ v) - θ(x) v` has the values `(θ(a) - θ(x)) v(a)` at the nodes `a` of `K`.
They are at most `L h_K max_K |v|`, and inverse estimates bound the gradient by
`C L ‖v‖_{Lᵖ(K)}`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.4.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) {k : ℕ}

/-- The nodal interpolant `I_h(θ v)` of the product of a function `θ` and a Lagrange function `v`
of positive degree: the Lagrange function with the value `θ a * v a` at each global node `a`. It
is linear in `v`. -/
def nodalMul (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin d) → ℝ) :
    M.lagrangeSpace k →ₗ[ℝ] M.lagrangeSpace k :=
  (M.lagrangeNodesEquiv k hk).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun a : M.globalNodes k ↦ θ a • LinearMap.proj a) ∘ₗ
      (M.lagrangeNodesEquiv k hk).toLinearMap

/-- At a global node, `nodalMul` is the product. -/
@[simp]
theorem nodalMul_apply_of_mem_globalNodes (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : M.lagrangeSpace k) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ M.globalNodes k) :
    (M.nodalMul hk θ v).val a = θ a * v.val a := by
  simp only [nodalMul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [M.lagrangeNodesEquiv_symm_apply k hk _ ⟨a, ha⟩]
  simp

/-- `nodalMul θ v` is the only Lagrange function with the nodal values `θ a * v a`. -/
theorem nodalMul_eq_iff (hk : 0 < k) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v w : M.lagrangeSpace k} :
    M.nodalMul hk θ v = w ↔ ∀ a ∈ M.globalNodes k, w.val a = θ a * v.val a := by
  refine ⟨?_, fun h ↦ (M.lagrangeNodesEquiv k hk).injective (funext fun a ↦ ?_)⟩
  · rintro rfl a ha
    exact M.nodalMul_apply_of_mem_globalNodes hk θ v ha
  · rw [lagrangeNodesEquiv_apply, lagrangeNodesEquiv_apply,
      M.nodalMul_apply_of_mem_globalNodes hk θ v a.property, h a a.property]

/-- `nodalMul` is additive in the multiplier. -/
theorem nodalMul_sum {ι : Type*} (hk : 0 < k) (s : Finset ι)
    (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (v : M.lagrangeSpace k) :
    M.nodalMul hk (∑ j ∈ s, θ j) v = ∑ j ∈ s, M.nodalMul hk (θ j) v := by
  rw [nodalMul_eq_iff]
  intro a ha
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_mul,
    M.nodalMul_apply_of_mem_globalNodes hk _ v ha]

/-- If `θ v` vanishes at the global nodes of a closed cell, then `nodalMul θ v` vanishes on the
closed cell. -/
theorem eqOn_nodalMul_zero_closedInterior (hk : 0 < k) {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : M.lagrangeSpace k} {i : Fin M.numCells}
    (h : ∀ a ∈ M.globalNodes k ∩ (M.cell i).closedInterior, θ a * v.val a = 0) :
    EqOn (M.nodalMul hk θ v).val 0 (M.cell i).closedInterior := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior] at h ⊢
  refine M.eqOn_convexHull_of_eqOn_globalNodes hk (M.nodalMul hk θ v).property (zero_mem _) i
    subset_rfl fun a ha ↦ ?_
  rw [M.nodalMul_apply_of_mem_globalNodes hk θ v ha.1, h a ha, Pi.zero_apply]

/-- If `v` vanishes on the frontier of the mesh region, so does `nodalMul θ v`. -/
theorem eqOn_nodalMul_zero_frontier (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin d) → ℝ)
    {v : M.lagrangeSpace k} (hv : EqOn v.val 0 (frontier M.domain)) :
    EqOn (M.nodalMul hk θ v).val 0 (frontier M.domain) := by
  refine (M.eqOn_frontier_iff_eqOn_globalNodes hk (M.nodalMul hk θ v).property (zero_mem _)).2
    fun a ha ↦ ?_
  rw [M.nodalMul_apply_of_mem_globalNodes hk θ v ha.1, hv ha.2, Pi.zero_apply, mul_zero]

/-- At the Lagrange nodes of a cell on which `θ` is `L`-Lipschitz, `I_h(θ v)` differs from the
multiple of `v` by a value of `θ` on the cell by at most `L h_K B`, if `B` bounds `v` at these
nodes. -/
private theorem abs_cellPolynomial_nodalMul_sub_smul_le (hk : 0 < k) {i : Fin M.numCells}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hθ : LipschitzOnWith L θ (M.cell i).closedInterior) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M.cell i).closedInterior) {v : M.lagrangeSpace k} {B : ℝ}
    (hB : ∀ α, |v.val ((M.cell i).node k α)| ≤ B) (α : LatticeIndex d k) :
    |(M.cellPolynomial k i (M.nodalMul hk θ v - θ x • v)).val ((M.cell i).node k α)| ≤
      L * (M.cell i).cellDiam * B := by
  have hα := (M.cell i).node_mem_closedInterior hk α
  have hval : (M.cellPolynomial k i (M.nodalMul hk θ v - θ x • v)).val ((M.cell i).node k α) =
      (θ ((M.cell i).node k α) - θ x) * v.val ((M.cell i).node k α) := by
    rw [← M.eqOn_cellPolynomial k _ i hα]
    simp only [AddSubgroupClass.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, M.nodalMul_apply_of_mem_globalNodes hk θ v
        (M.range_node_subset_globalNodes k i (mem_range_self α)), sub_mul]
  rw [hval, abs_mul]
  exact mul_le_mul ((hθ.dist_le_mul _ hα _ hx).trans
    (mul_le_mul_of_nonneg_left ((M.cell i).dist_le_cellDiam hα hx) L.coe_nonneg)) (hB α)
    (abs_nonneg _) (mul_nonneg L.coe_nonneg (M.cell i).cellDiam_nonneg)

/-- **Energy stability of nodal cutoffs.** Let `1 ≤ p ≤ ∞` and `0 < k`. For every real `σ` there
is `C ≥ 0` with the following property. Let `K` be a cell with `h_K ≤ σ ρ_K` of a mesh of `ℝᵈ`,
`θ` a function that is `L`-Lipschitz on the closed cell, and `x` a point of the closed cell. Then
every Lagrange function `v` of degree `k` satisfies
`‖∇ I_h(θ v)‖_{Lᵖ(K)} ≤ |θ x| ‖∇v‖_{Lᵖ(K)} + C L ‖v‖_{Lᵖ(K)}`, where `I_h(θ v)` is the nodal
interpolant `nodalMul θ v` of the product. -/
theorem exists_norm_gradient_nodalMul_le [NeZero d] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d) (i : Fin M.numCells),
      (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball →
      ∀ (θ : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0),
        LipschitzOnWith L θ (M.cell i).closedInterior →
        ∀ x ∈ (M.cell i).closedInterior, ∀ v : M.lagrangeSpace k,
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (M.lagrangeEquivW1p k p (M.nodalMul hk θ v) : W1p volume M.domainOpens p))‖ ≤
            |θ x| * ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))‖ +
            C * L * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
              (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p))‖ := by
  obtain ⟨C₁, hC₁, hsup⟩ := exists_abs_apply_le_mul_lpNorm (d := d) k (Fact.out : 1 ≤ p) σ
  obtain ⟨C₂, hC₂, hpoly⟩ :=
    exists_norm_value_add_mul_norm_gradient_le_of_forall_abs_node_le (d := d) (p := p) σ k
  refine ⟨C₂ * C₁, by positivity, fun M i hK θ L hθ x hx v ↦ ?_⟩
  set K := M.cell i
  -- The restriction to `K` of the Sobolev version of a Lagrange function, linear in the function.
  let R : M.lagrangeSpace k →ₗ[ℝ] W1p volume K.cellOpen p :=
    (W1p.restrictL (M.cellOpen_le_domainOpens i)).toLinearMap ∘ₗ
      (M.lagrangeSubmoduleW1p k M.domainOpens p).subtype ∘ₗ (M.lagrangeEquivW1p k p).toLinearMap
  -- Only the definition of `R` is unfolded here, to use its linearity.
  change ‖W1p.gradient (R (M.nodalMul hk θ v))‖ ≤
    |θ x| * ‖W1p.gradient (R v)‖ + C₂ * C₁ * L * ‖W1p.value (R v)‖
  have hh : 0 < K.cellDiam := K.cellDiam_pos
  have hR (w : M.lagrangeSpace k) : W1p.value (R w) =ᵐ[volume.restrict (K.cellOpen : Set _)]
      M.cellPolynomial k i w :=
    M.value_restrictL_ae_cellPolynomial w (M.value_lagrangeEquivW1p_ae w) i
  -- The nodal values of `v` on `K` are bounded by its `Lᵖ` norm.
  have hB (α : LatticeIndex d k) : |v.val (K.node k α)| ≤
      C₁ * K.cellDiam ^ (-((d : ℝ) / p.toReal)) * ‖W1p.value (R v)‖ := by
    have hα : K.node k α ∈ K.closedInterior := K.node_mem_closedInterior hk α
    have h := hsup K hK _ (M.cellPolynomial k i v).property _ hα
    rwa [← M.eqOn_cellPolynomial k v i hα, K.convex_closedInterior.restrict_eq_restrict_interior,
      ← K.coe_cellOpen, ← toReal_eLpNorm, ← eLpNorm_congr_ae (hR v), ← Lp.norm_def] at h
  -- Subtract the multiple of `v` by the value of `θ` at `x`.
  set s := M.nodalMul hk θ v - θ x • v with hs
  -- Inverse estimates bound the gradient of the difference.
  have hs' : ‖W1p.gradient (R s)‖ ≤ C₂ * C₁ * L * ‖W1p.value (R v)‖ := by
    have hnode : ∀ α, |(M.cellPolynomial k i s).val (K.node k α)| ≤ L * K.cellDiam * _ :=
      M.abs_cellPolynomial_nodalMul_sub_smul_le hk hθ hx hB
    have h := hpoly K hK (R s) (M.cellPolynomial k i s).property (hR s) hnode
    refine le_of_mul_le_mul_left ((le_add_of_nonneg_left (norm_nonneg _)).trans (h.trans_eq ?_)) hh
    rw [Real.rpow_neg hh.le]
    field_simp [(Real.rpow_pos_of_pos hh ((d : ℝ) / p.toReal)).ne']
  have hsplit : R (M.nodalMul hk θ v) = θ x • R v + R s := by
    rw [hs, map_sub, map_smul]
    abel
  rw [hsplit, map_add, map_smul]
  exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) hs')

end SimplicialMesh

end TauCeti
