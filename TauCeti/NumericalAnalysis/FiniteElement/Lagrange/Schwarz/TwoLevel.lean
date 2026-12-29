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
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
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
  (`TauCeti.SimplicialMesh.exists_add_sum_eq_and_norm_gradient_sq_add_sum_le`), as a consequence of
  a bound that keeps the Lipschitz constants of the single cells
  (`TauCeti.SimplicialMesh.exists_add_sum_eq_and_norm_gradient_sq_add_sum_le_add_sum`);
* `P` is invertible, with spectrum in `[(C (N + 1) (1 + L H)²)⁻¹, N + 1]` and condition number at
  most `C (N + 1)² (1 + L H)²`
  (`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le`);
* if the subdomains overlap by a width `δ`, so that `L = c/δ`, the condition number is at most
  `C (N + 1)² (1 + H/δ)²`
  (`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le_div`).

The step from a stable splitting to the spectrum and the condition number is
`TauCeti.SimplicialMesh.conditionNumber_lagrangeTwoLevelSchwarz_le_of_forall_exists`, which applies
to any coarse mesh and any bound of the splitting.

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

variable {M S} in
/-- **Condition number from a stable splitting.** Let every cell belong to at most `N` of the sets
`S j`, and let every Lagrange function `u` of degree `k` in `W^{1,2}_0` be the sum of a Lagrange
function `u₀` of degree `l` on the mesh `M₀` in `W^{1,2}_0` and functions `u_j` in the local spaces
with `‖∇u₀‖² + ∑_j ‖∇u_j‖² ≤ K ‖∇u‖²`. Then the two-level additive Schwarz operator is invertible,
its spectrum lies in `[K⁻¹, N + 1]` and its condition number is at most `K (N + 1)`. -/
theorem conditionNumber_lagrangeTwoLevelSchwarz_le_of_forall_exists {M₀ : SimplicialMesh d}
    {l N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
      ∃ u₀ ∈ M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2,
      ∃ w : ι → W1p0 volume M.domainOpens 2,
        (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j)) ∧ u₀ + ∑ j, w j = u ∧
        ‖W1p.gradient (u₀ : W1p volume M.domainOpens 2)‖ ^ 2 +
            ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 ≤
          K * ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2) :
    let P := M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S
    IsUnit P ∧ spectrum ℝ P ⊆ Icc K⁻¹ (N + 1) ∧ conditionNumber P ≤ K * (N + 1) := by
  rcases hK.eq_or_lt with rfl | hK
  · -- For `K = 0` every gradient is zero.
    have : Subsingleton (M.lagrangeGradientSpace k M.domainOpens) :=
      subsingleton_of_forall_eq 0 fun g ↦ by
        obtain ⟨u, hu, hug⟩ := M.mem_lagrangeGradientSpace_iff.1 g.property
        obtain ⟨u₀, -, w, -, hsum, hle⟩ := h u hu
        rw [zero_mul] at hle
        have hw : 0 ≤ ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        obtain ⟨h₀, h₁⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg _) hw).1
          (le_antisymm hle (add_nonneg (sq_nonneg _) hw))
        rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _] at h₁
        simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero] at h₀ h₁
        refine Subtype.ext ?_
        rw [← hug, ← hsum]
        simp [map_sum, h₀, h₁]
    refine ⟨isUnit_of_subsingleton _, by simp [spectrum.of_subsingleton], ?_⟩
    simp [conditionNumber_def]
  -- The splitting bounds the quadratic form from below on the gradient space of the mesh.
  have hcoer (g : M.lagrangeGradientSpace k M.domainOpens) : K⁻¹ * ‖g‖ ^ 2 ≤
      ⟪M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S g, g⟫_ℝ := by
    obtain ⟨u, hu, hug⟩ := M.mem_lagrangeGradientSpace_iff.1 g.property
    obtain ⟨u₀, hu₀, w, hw, hsum, hle⟩ := h u hu
    refine (inv_mul_le_iff₀ hK).2 (M.norm_sq_le_mul_inner_lagrangeTwoLevelSchwarz
      (M₀.mem_lagrangeGradientSpace_iff.2 ⟨u₀, hu₀, rfl⟩)
      (fun j ↦ M.mem_localLagrangeGradientSpace_iff.2 ⟨w j, hw j, rfl⟩) ?_ ?_)
    · rw [← hug, ← hsum]
      simp [map_sum]
    · rwa [← Submodule.norm_coe, ← hug]
  have hnorm := M.norm_lagrangeTwoLevelSchwarz_le (k := k)
    (M₀.lagrangeGradientSpace l M.domainOpens) hN
  have hpos := M.isPositive_lagrangeTwoLevelSchwarz (k := k)
    (M₀.lagrangeGradientSpace l M.domainOpens) S
  refine ⟨ContinuousLinearMap.isUnit_of_coercive _ (inv_pos.2 hK) hcoer,
    fun r hr ↦ ⟨ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner _ hcoer hr,
      (hpos.spectrum_subset_Icc_of_norm_le hnorm hr).2⟩,
    (ContinuousLinearMap.conditionNumber_le_of_coercive (inv_pos.2 hK) hcoer hnorm).trans_eq ?_⟩
  rw [div_inv_eq_mul, mul_comm]

end Operator

/-! ### The stable decomposition and the condition number -/

/-- The squared `L²` norm of a function on the domain of a mesh, bounded by its norms on the cells
relative to their diameters. -/
private theorem norm_value_sq_le_meshSize_sq_mul_sum [NeZero d] {M : SimplicialMesh d}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} (hΩ : M.domainOpens = Ω)
    (v : W1p volume Ω 2) : ‖W1p.value v‖ ^ 2 ≤ M.meshSize ^ 2 *
      ∑ i, (‖W1p.value (W1p.restrictL ((M.cellOpen_le_domainOpens i).trans hΩ.le) v)‖ /
        (M.cell i).cellDiam) ^ 2 := by
  subst hΩ
  rw [M.norm_value_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiam : (M.cell i).cellDiam ≤ M.meshSize :=
    (M.cell i).cellDiam_def ▸ M.diam_le_meshSize i
  rw [← mul_pow, mul_div_left_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _)
    ((one_le_div (M.cell i).cellDiam_pos).2 hdiam)) 2

/-- The constants of the coarse part `x₀` and of the rest of a splitting of `x` combine. -/
private theorem norm_sq_add_le_of_norm_sub_sq_le {F : Type*} [SeminormedAddCommGroup F] {x x₀ : F}
    {A B N Q b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N) (hQ : 0 ≤ Q)
    (h : ‖x - x₀‖ ^ 2 ≤ A * ‖x‖ ^ 2) (hb : b ≤ B * N * (‖x - x₀‖ ^ 2 + Q)) :
    ‖x₀‖ ^ 2 + b ≤ (2 * (1 + A) + B * (1 + A)) * (N + 1) * (‖x‖ ^ 2 + Q) := by
  have h₀ : ‖x₀‖ ^ 2 ≤ 2 * (1 + A) * ‖x‖ ^ 2 := by
    have h₁ := norm_sub_le x (x - x₀)
    rw [sub_sub_cancel] at h₁
    linarith [(pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans add_sq_le]
  set G := ‖x‖ ^ 2
  have hG : 0 ≤ G := by positivity
  have h₂ : G ≤ (N + 1) * (G + Q) := by nlinarith [mul_nonneg hN (add_nonneg hG hQ)]
  have h₃ : A * G + Q ≤ (1 + A) * (G + Q) := by nlinarith [mul_nonneg hA hQ]
  calc _ ≤ 2 * (1 + A) * G + B * N * (A * G + Q) := add_le_add h₀ (hb.trans (by gcongr))
    _ ≤ 2 * (1 + A) * ((N + 1) * (G + Q)) + B * (N + 1) * ((1 + A) * (G + Q)) := by
        gcongr
        linarith
    _ = _ := by ring

/-- **The two-level decomposition by a Scott–Zhang approximation and cutoffs.** For positive degrees
`l`, `k` and every real `σ` there is `C ≥ 0` with the following property. Let the mesh `M` refine
the mesh `M₀` of the same open domain, with `h_K ≤ σ ρ_K` for every cell of either and with `M₀`
having connected stars, and let every cell of `M` belong to at most `N` of the finitely many sets
`S j`, which carry a nodal partition of unity with Lipschitz constant `L i` on the cell `i`. Then
every Lagrange function `u` of degree `k` on `M` in `W^{1,2}_0` is the sum of a Lagrange function
`u₀` of degree `l` on `M₀` in `W^{1,2}_0` and functions `u_j` in the local spaces with
`‖∇u₀‖² + ∑_j ‖∇u_j‖² ≤ C (N + 1) (‖∇u‖² + ∑_i L_i² ‖u - u₀‖²_{L²(K_i)})`. Here `‖∇(u - u₀)‖²` and
the sum of `(‖u - u₀‖_{L²(K)} / h_K)²` over the cells `K` of `M₀` are at most `C ‖∇u‖²`. Bounds of
the sum over the cells `i` in terms of `‖∇u‖²` make the decomposition stable. -/
theorem exists_add_sum_eq_and_norm_gradient_sq_add_sum_le_add_sum [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d) (hdom : M₀.domainOpens = M.domainOpens),
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ L →
      ∀ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∃ u₀ ∈ M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2,
        ∃ w : ι → W1p0 volume M.domainOpens 2,
          let e : W1p volume M.domainOpens 2 := u - u₀
          (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j)) ∧ u₀ + ∑ j, w j = u ∧
          ‖W1p.gradient (u₀ : W1p volume M.domainOpens 2)‖ ^ 2 +
              ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C * (N + 1) * (‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 +
              ∑ i, L i ^ 2 *
                ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) e)‖ ^ 2) ∧
          ∑ i, (‖W1p.value (W1p.restrictL ((M₀.cellOpen_le_domainOpens i).trans hdom.le) e)‖ /
              (M₀.cell i).cellDiam) ^ 2 ≤
            C * ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 ∧
          ‖W1p.gradient e‖ ^ 2 ≤ C * ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 := by
  -- The coarse approximants of degree `min l k` lie in the fine space.
  obtain ⟨A, hA, happrox⟩ := exists_lagrangeSubmoduleW1p0_sum_norm_value_sub_div_cellDiam_rpow_le
    (d := d) (p := 2) (by simp) (lt_min hl hk) σ
  obtain ⟨B, hB, hsplit⟩ := exists_sum_eq_and_sum_norm_gradient_sq_le (d := d) hk σ
  refine ⟨2 * (1 + A) + B * (1 + A), by positivity,
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ u hu ↦ ?_⟩
  have hle : M₀.lagrangeSpace (min l k) ≤ M.lagrangeSpace k :=
    (lagrangeSpace_le_of_closedInterior_subset _
      (by rw [← closure_domainOpens, ← closure_domainOpens, hdom]) href).trans
        (M.lagrangeSpace_mono (min_le_right l k))
  obtain ⟨u₀, hu₀, hval, hgrad⟩ := happrox M₀ hdom hσ₀ hM₀ u
  obtain ⟨w, hw, hsum, hwle⟩ := hsplit M hσ S N hN θ L hθ (u - u₀)
    (sub_mem hu (M₀.lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le hle hu₀))
  rw [Submodule.coe_sub] at hwle
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hval hgrad
  have hAC : A ≤ 2 * (1 + A) + B * (1 + A) := by
    linarith [mul_nonneg hB (add_nonneg zero_le_one hA)]
  refine ⟨u₀, M₀.lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le
    (M₀.lagrangeSpace_mono (min_le_left l k)) hu₀, w, hw, by rw [hsum, add_sub_cancel], ?_,
    hval.trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg _)),
    hgrad.trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg _))⟩
  rw [map_sub] at hwle hgrad
  exact norm_sq_add_le_of_norm_sub_sq_le hA hB N.cast_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hgrad hwle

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
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ (fun _ ↦ L) →
      ∀ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∃ u₀ ∈ M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2,
        ∃ w : ι → W1p0 volume M.domainOpens 2,
          (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j)) ∧ u₀ + ∑ j, w j = u ∧
          ‖W1p.gradient (u₀ : W1p volume M.domainOpens 2)‖ ^ 2 +
              ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C * (N + 1) * (1 + L * M₀.meshSize) ^ 2 *
              ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 := by
  obtain ⟨C, hC, hdec⟩ := exists_add_sum_eq_and_norm_gradient_sq_add_sum_le_add_sum (d := d) hl hk σ
  refine ⟨C * (1 + C), by positivity,
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ u hu ↦ ?_⟩
  obtain ⟨u₀, hu₀, w, hw, hsum, hle, hval, -⟩ :=
    hdec M₀ M hdom href hσ₀ hM₀ hσ S N hN θ (fun _ ↦ L) hθ u hu
  refine ⟨u₀, hu₀, w, hw, hsum, hle.trans ?_⟩
  rw [← Finset.mul_sum, ← M.norm_value_sq_eq_sum]
  set G := ‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2
  have _ : 0 ≤ G := by positivity
  have hLH : 0 ≤ (L : ℝ) * M₀.meshSize := mul_nonneg L.coe_nonneg M₀.meshSize_nonneg
  calc _ ≤ C * (N + 1) * (G + L ^ 2 * (M₀.meshSize ^ 2 * (C * G))) := by
        gcongr
        exact (norm_value_sq_le_meshSize_sq_mul_sum hdom _).trans (by gcongr)
    _ = C * (N + 1) * (1 + C * (L * M₀.meshSize) ^ 2) * G := by ring
    _ ≤ C * (N + 1) * ((1 + C) * (1 + L * M₀.meshSize) ^ 2) * G := by
        gcongr
        nlinarith [mul_nonneg hC hLH]
    _ = _ := by ring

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
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ (fun _ ↦ L) →
        let P := M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S
        IsUnit P ∧
          spectrum ℝ P ⊆ Icc (C * (N + 1) * (1 + L * M₀.meshSize) ^ 2)⁻¹ (N + 1) ∧
          conditionNumber P ≤ C * (N + 1) ^ 2 * (1 + L * M₀.meshSize) ^ 2 := by
  obtain ⟨C, hC, hdec⟩ := exists_add_sum_eq_and_norm_gradient_sq_add_sum_le (d := d) hl hk σ
  refine ⟨C + 1, by positivity, fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ ↦ ?_⟩
  have hH := M₀.meshSize_nonneg
  have h := conditionNumber_lagrangeTwoLevelSchwarz_le_of_forall_exists (M := M) (k := k)
    (M₀ := M₀) (l := l) hN (K := (C + 1) * (N + 1) * (1 + L * M₀.meshSize) ^ 2) (by positivity)
    fun u hu ↦ by
      obtain ⟨u₀, hu₀, w, hw, hsum, hle⟩ := hdec M₀ M hdom href hσ₀ hM₀ hσ S N hN θ L hθ u hu
      refine ⟨u₀, hu₀, w, hw, hsum, hle.trans ?_⟩
      gcongr
      linarith
  exact ⟨h.1, h.2.1, h.2.2.trans_eq (by ring)⟩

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
        M.IsNodalPartitionOfUnity k S θ (fun _ ↦ c / δ) →
        let P := M.lagrangeTwoLevelSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S
        IsUnit P ∧ conditionNumber P ≤ C * (N + 1) ^ 2 * (1 + M₀.meshSize / δ) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    exists_conditionNumber_lagrangeTwoLevelSchwarz_le (d := d) hl hk σ
  refine ⟨C * (1 + c) ^ 2, by positivity,
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ δ hθ ↦ ?_⟩
  obtain ⟨hunit, -, hκ⟩ := h M₀ M hdom href hσ₀ hM₀ hσ S N hN θ (c / δ) hθ
  refine ⟨hunit, hκ.trans ?_⟩
  have hq : 0 ≤ M₀.meshSize / δ := div_nonneg M₀.meshSize_nonneg δ.coe_nonneg
  have hbase : 1 + ((c / δ : ℝ≥0) : ℝ) * M₀.meshSize ≤ (1 + c) * (1 + M₀.meshSize / δ) := by
    rw [NNReal.coe_div, div_mul_eq_mul_div, mul_div_assoc]
    nlinarith [c.coe_nonneg]
  have hpos : 0 ≤ 1 + ((c / δ : ℝ≥0) : ℝ) * M₀.meshSize := by
    have := M₀.meshSize_nonneg
    positivity
  calc _ ≤ C * (N + 1) ^ 2 * ((1 + c) * (1 + M₀.meshSize / δ)) ^ 2 := by gcongr
    _ = _ := by ring

end TauCeti.SimplicialMesh
