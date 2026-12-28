/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Schwarz.Basic
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.Normed.Ring.StableSequence
import TauCeti.Analysis.InnerProductSpace.ConditionNumber
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.InnerProductSpace.Projection.Nested
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation

/-!
# The overlapping two-level Schwarz method for Lagrange elements

The two-level additive Schwarz method for the Poisson problem adds to the exact local solves in
overlapping subdomains an exact solve in a coarse finite element space. In gradient coordinates the
preconditioned operator is the sum `P = P₀ + ∑_j P_j` of the orthogonal projections onto the coarse
and the local gradient spaces, restricted to the gradient space of the fine mesh. This file
constructs this operator (`TauCeti.SimplicialMesh.lagrangeTwoLevelSchwarz`) and bounds its condition
number, which governs the convergence of the preconditioned conjugate gradient method.

Let the fine mesh refine a coarse mesh of size `H` of the same open domain, both with
`h_K ≤ σ ρ_K`, and let the coarse mesh have connected stars. Let the Lagrange degrees of the coarse
and the fine space be positive. Let every fine cell belong to at most `N` of the finitely many
subdomains, and let the subdomains carry a nodal partition of unity with Lipschitz constant `L`.
Then

* every fine function `u` splits as `u₀ + ∑_j u_j`, with `u₀` in the coarse space and `u_j` in the
  local spaces, so that `‖∇u₀‖² + ∑_j ‖∇u_j‖² ≤ C (N + 1) (1 + L H)² ‖∇u‖²`
  (`TauCeti.SimplicialMesh.exists_add_sum_eq_and_norm_gradient_sq_add_sum_le`);
* the same splitting holds in gradient coordinates
  (`TauCeti.SimplicialMesh.exists_add_sum_eq_and_norm_sq_add_sum_le_of_mem_lagrangeGradientSpace`);
* `P` is invertible, with spectrum in `[(C (N + 1) (1 + L H)²)⁻¹, N + 1]` and condition number at
  most `C (N + 1)² (1 + L H)²`
  (`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le`);
* if the subdomains overlap by a width `δ`, so that `L = c/δ`, the condition number is at most
  `C (N + 1)² (1 + H/δ)²`
  (`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le_div`).

The constants depend only on the dimension, the two degrees, `σ` and `c`. They do not depend on the
mesh sizes, the overlap or the number of subdomains. The bounds hold in every positive dimension,
because the coarse component is a Scott–Zhang approximation, which is stable in the energy norm. In
two and more dimensions the coarse nodal interpolant is not, uniformly in the fine mesh size.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.4, Theorem 7.4.28.
* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Sections 2.2 and 3.1–3.3.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} (M : SimplicialMesh d)

/-! ### The operator -/

section Operator

variable {ι : Type*} [Fintype ι]

/-- The two-level additive Schwarz operator for the Poisson energy, in gradient coordinates. It acts
on the gradient space of the mesh as the sum of the orthogonal projections onto the coarse gradient
space `U` and onto the local gradient spaces of the subdomains `S j`, followed by the projection
back to the gradient space of the mesh. That last projection does nothing if `U` lies in the
gradient space of the mesh (`TauCeti.SimplicialMesh.coe_lagrangeTwoLevelSchwarz_apply`). -/
def lagrangeTwoLevelSchwarz (k : ℕ) (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
    [U.HasOrthogonalProjection] (S : ι → Set (Fin M.numCells)) :
    M.lagrangeGradientSpace k M.domainOpens →L[ℝ] M.lagrangeGradientSpace k M.domainOpens :=
  (U.starProjection + M.lagrangeAdditiveSchwarz k S).compression
    (M.lagrangeGradientSpace k M.domainOpens).subtypeL

variable (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
  [U.HasOrthogonalProjection] (S : ι → Set (Fin M.numCells))

/-- The two-level operator is the compression of the sum of the coarse projection and the additive
Schwarz operator to the gradient space of the mesh. -/
theorem lagrangeTwoLevelSchwarz_def :
    M.lagrangeTwoLevelSchwarz k U S =
      (U.starProjection + M.lagrangeAdditiveSchwarz k S).compression
        (M.lagrangeGradientSpace k M.domainOpens).subtypeL := (rfl)

variable {U} in
/-- For a coarse space inside the gradient space of the mesh, the two-level operator adds the
coarse and the local energy projections. -/
theorem coe_lagrangeTwoLevelSchwarz_apply (hU : U ≤ M.lagrangeGradientSpace k M.domainOpens)
    (g : M.lagrangeGradientSpace k M.domainOpens) :
    (M.lagrangeTwoLevelSchwarz k U S g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) =
      U.starProjection g + ∑ j, (M.localLagrangeGradientSpace k (S j)).starProjection g := by
  rw [← lagrangeAdditiveSchwarz_apply, ← add_apply, lagrangeTwoLevelSchwarz_def]
  refine ContinuousLinearMap.coe_compression_subtypeL_apply _ _ _ ?_
  rw [add_apply]
  exact add_mem (hU (U.starProjection_apply_mem g)) (M.lagrangeAdditiveSchwarz_apply_mem S g)

/-- The bilinear form of the two-level operator is that of the sum of the coarse projection and the
additive Schwarz operator. -/
theorem inner_lagrangeTwoLevelSchwarz_apply (g h : M.lagrangeGradientSpace k M.domainOpens) :
    ⟪M.lagrangeTwoLevelSchwarz k U S g, h⟫_ℝ =
      ⟪(U.starProjection + M.lagrangeAdditiveSchwarz k S) g, h⟫_ℝ := by
  rw [lagrangeTwoLevelSchwarz_def, ContinuousLinearMap.compression_apply_inner,
    Submodule.subtypeL_apply, Submodule.subtypeL_apply]

/-- The two-level operator is positive, and therefore self-adjoint. -/
theorem isPositive_lagrangeTwoLevelSchwarz : (M.lagrangeTwoLevelSchwarz k U S).IsPositive := by
  have hU : U.starProjection.IsPositive :=
    (Submodule.isSymmetricProjection_starProjection U).isPositive
  rw [lagrangeTwoLevelSchwarz_def, ContinuousLinearMap.compression_def]
  exact (hU.add (M.isPositive_lagrangeAdditiveSchwarz S)).adjoint_conj _

/-- For the gradient `g` of a finite element function, the two-level operator gives the gradient of
the sum of the exact coarse and local variational corrections. Here the coarse space is the
zero-boundary Lagrange space of degree `l` of a mesh `M₀` inside that of `M`. -/
theorem gradient_add_sum_eq_lagrangeTwoLevelSchwarz {M₀ : SimplicialMesh d} {l : ℕ}
    (hM₀ : M₀.lagrangeSpace l ≤ M.lagrangeSpace k)
    {g : M.lagrangeGradientSpace k M.domainOpens} {w₀ : W1p0 volume M.domainOpens 2}
    {w : ι → W1p0 volume M.domainOpens 2}
    (hw₀ : PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2) g w₀)
    (hw : ∀ j, PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M.localLagrangeSubmoduleW1p0 k 2 (S j)) g (w j)) :
    W1p.gradient ((w₀ : W1p volume M.domainOpens 2) +
        ∑ j, (w j : W1p volume M.domainOpens 2)) =
      (M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S g :
        Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) := by
  rw [map_add, M.gradient_sum_eq_lagrangeAdditiveSchwarz S hw, lagrangeAdditiveSchwarz_apply,
    M.coe_lagrangeTwoLevelSchwarz_apply S (M₀.lagrangeGradientSpace_le_of_lagrangeSpace_le hM₀ _),
    (M₀.isPivotProjection_lagrangeSubmoduleW1p0_iff.1 hw₀).2]

/-- **The error after one subspace solve.** Let `y - x` be the energy projection of the error
`u - x` onto a subspace `G` of the gradient space of the mesh, as after an exact coarse or local
solve. If `g` is the gradient of `u - x`, then the gradient of `u - y` is `1 - P_G` applied to
`g`. -/
theorem gradient_sub_eq_one_sub_starProjection
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {G : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))} [G.HasOrthogonalProjection]
    (hG : G ≤ M.lagrangeGradientSpace k Ω) {u x y : W1p0 volume Ω 2}
    {g : M.lagrangeGradientSpace k Ω}
    (hg : W1p.gradient ((u - x : W1p0 volume Ω 2) : W1p volume Ω 2) = g)
    (hy : W1p.gradient ((y - x : W1p0 volume Ω 2) : W1p volume Ω 2) =
      G.starProjection (W1p.gradient ((u - x : W1p0 volume Ω 2) : W1p volume Ω 2))) :
    W1p.gradient ((u - y : W1p0 volume Ω 2) : W1p volume Ω 2) =
      ((1 - (G.submoduleOf (M.lagrangeGradientSpace k Ω)).starProjection) g :
        M.lagrangeGradientSpace k Ω) := by
  rw [hg] at hy
  rw [← sub_sub_sub_cancel_right u y x, Submodule.coe_sub, map_sub, hg, hy, sub_apply,
    one_apply_eq_self, Submodule.coe_sub, Submodule.coe_starProjection_submoduleOf hG]

variable {S} in
/-- The norm of the two-level operator is at most `N + 1` if each cell belongs to at most `N`
subdomains. -/
theorem norm_lagrangeTwoLevelSchwarz_le {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) :
    ‖M.lagrangeTwoLevelSchwarz k U S‖ ≤ (N : ℝ) + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  rw [lagrangeTwoLevelSchwarz_def, ContinuousLinearMap.compression_apply,
    Submodule.adjoint_subtypeL, Submodule.subtypeL_apply]
  exact ((M.lagrangeGradientSpace k M.domainOpens).norm_orthogonalProjectionOnto_apply_le
    ((U.starProjection + M.lagrangeAdditiveSchwarz k S) g)).trans
    ((U.starProjection + M.lagrangeAdditiveSchwarz k S).le_of_opNorm_le
      (M.norm_starProjection_add_lagrangeAdditiveSchwarz_le hN U) g)

variable {U S} in
/-- **Lower bound from a splitting.** If the gradient `g` of a finite element function is the sum of
a coarse gradient `g₀` and local gradients `w j` with `‖g₀‖² + ∑ j, ‖w j‖² ≤ K ‖g‖²`, then `‖g‖²` is
at most `K` times the quadratic form of the two-level operator at `g`. -/
theorem norm_sq_le_mul_inner_lagrangeTwoLevelSchwarz {K : ℝ}
    {g : M.lagrangeGradientSpace k M.domainOpens}
    {g₀ : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {w : ι → Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₀ : g₀ ∈ U) (hw : ∀ j, w j ∈ M.localLagrangeGradientSpace k (S j))
    (hsum : g₀ + ∑ j, w j = g) (hK : ‖g₀‖ ^ 2 + ∑ j, ‖w j‖ ^ 2 ≤ K * ‖g‖ ^ 2) :
    ‖g‖ ^ 2 ≤ K * ⟪M.lagrangeTwoLevelSchwarz k U S g, g⟫_ℝ := by
  -- The coarse space joins the family of local spaces as one more member.
  let W : Option ι → Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :=
    fun o ↦ o.elim U fun j ↦ M.localLagrangeGradientSpace k (S j)
  have : ∀ o, CompleteSpace (W o) := by
    rintro (_ | j)
    · exact Submodule.completeSpace_coe_of_hasOrthogonalProjection U
    · exact inferInstanceAs (CompleteSpace (M.localLagrangeGradientSpace k (S j)))
  let v : ∀ o, W o
    | none => ⟨g₀, hg₀⟩
    | some j => ⟨w j, hw j⟩
  have h := norm_sq_le_mul_inner_sum_schwarzOp (Rt := fun o ↦ (W o).subtypeL) (w := v)
    (u := (g : Lp (EuclideanSpace ℝ (Fin d)) 2 _)) (K := K)
    (by rw [Fintype.sum_option]; exact hsum.symm) (by rw [Fintype.sum_option]; exact hK)
  simp only [schwarzOp_subtypeL, Fintype.sum_option] at h
  rw [M.inner_lagrangeTwoLevelSchwarz_apply, lagrangeAdditiveSchwarz_eq_sum_starProjection]
  exact h

end Operator

/-! ### The stable decomposition and the condition number -/

/-- **Stability of the two-level decomposition.** For positive degrees `l`, `k` and every real `σ`
there is `C ≥ 0` with the following property. Let the mesh `M` refine the mesh `M₀` of the same open
domain, with `h_K ≤ σ ρ_K` for every cell of either and with `M₀` having connected stars, and let
every cell of `M` belong to at most `N` of the finitely many sets `S j`, which carry a nodal
partition of unity with Lipschitz constant `L`. Then every Lagrange function `u` of degree `k` on
`M` in `W^{1,2}_0` is the sum of a Lagrange function `u₀` of degree `l` on `M₀` in `W^{1,2}_0` and
functions `u_j` in the local spaces with `‖∇u₀‖² + ∑_j ‖∇u_j‖² ≤ C (N + 1) (1 + L H)² ‖∇u‖²`, where
`H` is the mesh size of `M₀`. -/
theorem exists_add_sum_eq_and_norm_gradient_sq_add_sum_le [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0), M.IsNodalPartitionOfUnity k S θ L →
      ∀ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∃ u₀ ∈ M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2,
        ∃ w : ι → W1p0 volume M.domainOpens 2,
          (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j)) ∧ u₀ + ∑ j, w j = u ∧
          ‖W1p.gradient (u₀ : W1p volume M.domainOpens 2)‖ ^ 2 +
              ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C * (N + 1) * (1 + L * M₀.meshSize) ^ 2 *
              ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 := by
  -- The coarse approximants of degree `min l k` lie in the fine space.
  obtain ⟨A, hA, happrox⟩ := exists_lagrangeSubmoduleW1p0_norm_value_sub_le_mul_norm_gradient
    (d := d) (p := 2) (by simp) (lt_min hl hk) σ
  obtain ⟨B, hB, hsplit⟩ := exists_sum_eq_and_sum_norm_gradient_sq_le (d := d) hk σ
  refine ⟨(1 + A) ^ 2 + B * A ^ 2, by positivity,
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ u hu ↦ ?_⟩
  have hle : M₀.lagrangeSpace (min l k) ≤ M.lagrangeSpace k :=
    (lagrangeSpace_le_of_closedInterior_subset _
      (by rw [← closure_domainOpens, ← closure_domainOpens, hdom]) href).trans
        (M.lagrangeSpace_mono (min_le_right l k))
  obtain ⟨u₀, hu₀, hval, hgrad⟩ := happrox M₀ hdom hσ₀ hM₀ u
  obtain ⟨w, hw, hsum, hwle⟩ := hsplit M hσ S N hN θ L hθ (u - u₀)
    (sub_mem hu (M₀.lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le hle hu₀))
  refine ⟨u₀, M₀.lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le
    (M₀.lagrangeSpace_mono (min_le_left l k)) hu₀, w, hw, by rw [hsum, add_sub_cancel], ?_⟩
  rw [Submodule.coe_sub] at hwle
  set G := ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖
  have hH := M₀.meshSize_nonneg
  have hcoarse : ‖W1p.gradient (u₀ : W1p volume M.domainOpens 2)‖ ≤ (1 + A) * G := by
    rw [map_sub] at hgrad
    linarith [norm_le_norm_add_norm_sub (W1p.gradient (u : W1p volume M.domainOpens 2))
      (W1p.gradient (u₀ : W1p volume M.domainOpens 2))]
  have hLH : 0 ≤ (L : ℝ) * M₀.meshSize := by positivity
  have hfine := calc
    _ ≤ B * N * ((A * G) ^ 2 + L ^ 2 * (A * M₀.meshSize * G) ^ 2) := hwle.trans (by gcongr)
    _ = B * A ^ 2 * N * (1 + (L * M₀.meshSize) ^ 2) * G ^ 2 := by ring
    _ ≤ B * A ^ 2 * (N + 1) * (1 + L * M₀.meshSize) ^ 2 * G ^ 2 := by
      gcongr
      · linarith
      · nlinarith
  have hone : (1 : ℝ) ≤ (N + 1) * (1 + L * M₀.meshSize) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by linarith))
  calc
    _ ≤ (1 + A) ^ 2 * G ^ 2 * ((N + 1) * (1 + L * M₀.meshSize) ^ 2) +
        B * A ^ 2 * (N + 1) * (1 + L * M₀.meshSize) ^ 2 * G ^ 2 := by
      refine add_le_add ?_ hfine
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hcoarse 2).trans
        (le_mul_of_one_le_right (by positivity) hone)
    _ = _ := by ring

/-- **Stability of the two-level decomposition, in gradient coordinates.** Under the hypotheses of
`TauCeti.SimplicialMesh.exists_add_sum_eq_and_norm_gradient_sq_add_sum_le`, every `g` in the
gradient space of the fine mesh is the sum of a coarse gradient `g₀` and local gradients `w_j` with
`‖g₀‖² + ∑_j ‖w_j‖² ≤ C (N + 1) (1 + L H)² ‖g‖²`. The constant can be taken to be at least `1`. -/
theorem exists_add_sum_eq_and_norm_sq_add_sum_le_of_mem_lagrangeGradientSpace [NeZero d] {l : ℕ}
    (hl : 0 < l) (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0), M.IsNodalPartitionOfUnity k S θ L →
      ∀ g ∈ M.lagrangeGradientSpace k M.domainOpens,
        ∃ g₀ ∈ M₀.lagrangeGradientSpace l M.domainOpens,
        ∃ w : ι → Lp (EuclideanSpace ℝ (Fin d)) 2
            (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))),
          (∀ j, w j ∈ M.localLagrangeGradientSpace k (S j)) ∧ g₀ + ∑ j, w j = g ∧
          ‖g₀‖ ^ 2 + ∑ j, ‖w j‖ ^ 2 ≤ C * (N + 1) * (1 + L * M₀.meshSize) ^ 2 * ‖g‖ ^ 2 := by
  obtain ⟨C, hC, hdec⟩ := exists_add_sum_eq_and_norm_gradient_sq_add_sum_le (d := d) hl hk σ
  refine ⟨C + 1, by linarith, fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ g hg ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := M.mem_lagrangeGradientSpace_iff.1 hg
  obtain ⟨u₀, hu₀, w, hw, hsum, hle⟩ := hdec M₀ M hdom href hσ₀ hM₀ hσ S N hN θ L hθ u hu
  refine ⟨_, M₀.mem_lagrangeGradientSpace_iff.2 ⟨u₀, hu₀, rfl⟩, fun j ↦ W1p.gradient (w j),
    fun j ↦ M.mem_localLagrangeGradientSpace_iff.2 ⟨w j, hw j, rfl⟩, ?_, hle.trans ?_⟩
  · rw [← hsum]
    simp [map_sum]
  · gcongr
    linarith

/-- **The condition number of the overlapping two-level Schwarz method**, in terms of the Lipschitz
constant of the partition of unity. For positive degrees `l`, `k` and every real `σ` there is
`C > 0` with the following property. Let the mesh `M` refine the mesh `M₀` of the same open domain,
with `h_K ≤ σ ρ_K` for every cell of either and with `M₀` having connected stars and mesh size `H`.
Let every cell of `M` belong to at most `N` of the finitely many sets `S j`, which carry a nodal
partition of unity with Lipschitz constant `L`. Then the two-level additive Schwarz operator is
invertible, its spectrum lies in `[(C (N + 1) (1 + L H)²)⁻¹, N + 1]` and its condition number is at
most `C (N + 1)² (1 + L H)²`. For `l ≤ k` the coarse space lies in the fine one, and the operator is
the sum of the coarse and the local energy projections. -/
theorem exists_conditionNumber_lagrangeTwoLevelSchwarz_le [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0), M.IsNodalPartitionOfUnity k S θ L →
        let P := M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S
        IsUnit P ∧
          spectrum ℝ P ⊆ Icc (C * (N + 1) * (1 + L * M₀.meshSize) ^ 2)⁻¹ (N + 1) ∧
          conditionNumber P ≤ C * (N + 1) ^ 2 * (1 + L * M₀.meshSize) ^ 2 := by
  obtain ⟨C, hC, hdec⟩ :=
    exists_add_sum_eq_and_norm_sq_add_sum_le_of_mem_lagrangeGradientSpace (d := d) hl hk σ
  have hC0 : 0 < C := one_pos.trans_le hC
  refine ⟨C, hC0, fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ ↦ ?_⟩
  have hH := M₀.meshSize_nonneg
  set K : ℝ := C * (N + 1) * (1 + L * M₀.meshSize) ^ 2 with hKdef
  have hK : 0 < K := by positivity
  -- The stable decomposition bounds the quadratic form from below on the fine gradient space.
  have hcoer (g : M.lagrangeGradientSpace k M.domainOpens) : K⁻¹ * ‖g‖ ^ 2 ≤
      ⟪M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S g, g⟫_ℝ := by
    obtain ⟨g₀, hg₀, w, hw, hsum, hle⟩ :=
      hdec M₀ M hdom href hσ₀ hM₀ hσ S N hN θ L hθ g g.property
    exact (inv_mul_le_iff₀ hK).2 (M.norm_sq_le_mul_inner_lagrangeTwoLevelSchwarz hg₀ hw hsum hle)
  have hnorm := M.norm_lagrangeTwoLevelSchwarz_le (k := k)
    (M₀.lagrangeGradientSpace l M.domainOpens) hN
  have hpos := M.isPositive_lagrangeTwoLevelSchwarz (k := k)
    (M₀.lagrangeGradientSpace l M.domainOpens) S
  refine ⟨ContinuousLinearMap.isUnit_of_coercive _ (inv_pos.2 hK) hcoer,
    fun r hr ↦ ⟨ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner _ hcoer hr,
      (hpos.spectrum_subset_Icc_of_norm_le hnorm hr).2⟩,
    (ContinuousLinearMap.conditionNumber_le_of_coercive (inv_pos.2 hK) hcoer hnorm).trans_eq ?_⟩
  rw [div_inv_eq_mul, hKdef]
  ring

/-- For a Lipschitz constant `L = c/δ`, the factor `1 + L H` of the two-level bounds is at most
`(1 + c) (1 + H/δ)`, where `H` is the mesh size. -/
theorem one_add_div_mul_meshSize_le (c δ : ℝ≥0) :
    1 + ((c / δ : ℝ≥0) : ℝ) * M.meshSize ≤ (1 + c) * (1 + M.meshSize / δ) := by
  have hq : 0 ≤ M.meshSize / δ := div_nonneg M.meshSize_nonneg δ.coe_nonneg
  rw [NNReal.coe_div, div_mul_eq_mul_div, mul_div_assoc]
  nlinarith [c.coe_nonneg]

/-- **The two-level bound** (Brenner–Scott, Theorem 7.4.28). For positive degrees `l`, `k`, every
real `σ` and every `c ≥ 0` there is `C > 0` with the following property. Let the mesh `M` refine the
mesh `M₀` of the same open domain, with `h_K ≤ σ ρ_K` for every cell of either and with `M₀` having
connected stars and mesh size `H`. Let every cell of `M` belong to at most `N` of the finitely many
subdomains `S j`, which overlap by a width `δ`, in the sense that they carry a nodal partition of
unity with Lipschitz constant `c/δ`. Then the two-level additive Schwarz operator, with the coarse
space of degree `l` on `M₀` and the local spaces of degree `k` on `M`, is invertible with condition
number at most `C (N + 1)² (1 + H/δ)²`. The constant `C` depends only on the dimension, `l`, `k`,
`σ` and `c`. -/
theorem exists_conditionNumber_lagrangeTwoLevelSchwarz_le_div [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) (c : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ (c / δ) →
        let P := M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S
        IsUnit P ∧ conditionNumber P ≤ C * (N + 1) ^ 2 * (1 + M₀.meshSize / δ) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    exists_conditionNumber_lagrangeTwoLevelSchwarz_le (d := d) hl hk σ
  refine ⟨C * (1 + c) ^ 2, by positivity,
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ δ hθ ↦ ?_⟩
  obtain ⟨hunit, -, hκ⟩ := h M₀ M hdom href hσ₀ hM₀ hσ S N hN θ (c / δ) hθ
  refine ⟨hunit, hκ.trans ?_⟩
  have hbase := M₀.one_add_div_mul_meshSize_le c δ
  have hpos : 0 ≤ 1 + ((c / δ : ℝ≥0) : ℝ) * M₀.meshSize := by
    have := M₀.meshSize_nonneg
    positivity
  calc _ ≤ C * (N + 1) ^ 2 * ((1 + c) * (1 + M₀.meshSize / δ)) ^ 2 := by gcongr
    _ = _ := by ring

end TauCeti.SimplicialMesh
