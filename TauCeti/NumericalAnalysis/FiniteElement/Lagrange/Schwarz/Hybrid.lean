/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Schwarz.TwoLevel
public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.Hybrid
import TauCeti.Analysis.InnerProductSpace.ConditionNumber

/-!
# The hybrid two-level Schwarz method for Lagrange elements

The hybrid Schwarz method for the Poisson problem treats the subdomains additively and the coarse
space multiplicatively. One step solves in the coarse finite element space, adds `τ` times the sum
of the exact local solves in all the subdomains, and solves in the coarse space again. In gradient
coordinates its preconditioned operator is `P = P_c + τ (1 - P_c) (∑_j P_j) (1 - P_c)`, where `P_c`
and the `P_j` are the orthogonal projections onto the coarse and the local gradient spaces. This
file constructs `P` on the gradient space of the fine mesh
(`TauCeti.SimplicialMesh.lagrangeHybridSchwarz`), identifies `1 - P` with the error operator of the
iteration, and bounds both.

Under the hypotheses of the additive method
(`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le`), with a coarse mesh of
size `H`, at most `N` subdomains at each cell and a partition of unity with Lipschitz constant `L`,

* for `τ = 1` the operator `P` is invertible with condition number at most
  `C (N + 1)² (1 + L H)²`, so it can precondition the conjugate gradient method;
* for `0 ≤ τ ≤ 1` with `τ N ≤ 1` the iteration contracts the energy norm by
  `1 - τ / (C (N + 1) (1 + L H)²)`.

The damping `τ` is needed for the second statement, because the additive correction can have norm
`N`.

## Main results

* `TauCeti.SimplicialMesh.gradient_sub_eq_one_sub_lagrangeHybridSchwarz`: the error of one step of
  the method is `1 - P` applied to the error before it.
* `TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeHybridSchwarz_le`: the condition number.
* `TauCeti.SimplicialMesh.exists_norm_one_sub_lagrangeHybridSchwarz_le`: the contraction.
* `TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeHybridSchwarz_le_div` and
  `TauCeti.SimplicialMesh.exists_norm_one_sub_lagrangeHybridSchwarz_le_div`: the same bounds for
  subdomains that overlap by a width `δ`, with `H/δ` in place of `L H`.

## References

* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Chapter 2 and Sections 3.1–3.3.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.4.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} (M : SimplicialMesh d)

section Operator

variable {ι : Type*} [Fintype ι]

/-- The hybrid Schwarz operator for the Poisson energy with damping `τ`, in gradient coordinates: on
the gradient space of the mesh, `P_c + (1 - P_c) (τ ∑_j P_j) (1 - P_c)`, where `P_c` is the
orthogonal projection onto the part of the coarse gradient space `U` in the gradient space of the
mesh, and `P_j` the one onto the local gradient space of `S j`. -/
def lagrangeHybridSchwarz (k : ℕ) (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
    (S : ι → Set (Fin M.numCells)) (τ : ℝ) :
    M.lagrangeGradientSpace k M.domainOpens →L[ℝ] M.lagrangeGradientSpace k M.domainOpens :=
  (τ • (M.lagrangeAdditiveSchwarz k S).compression
    (M.lagrangeGradientSpace k M.domainOpens).subtypeL).hybridCorrection
      (U.submoduleOf (M.lagrangeGradientSpace k M.domainOpens))

variable (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
  (S : ι → Set (Fin M.numCells)) (τ : ℝ)

/-- The hybrid operator is the hybrid correction built from the coarse space and the damped additive
Schwarz operator. -/
theorem lagrangeHybridSchwarz_def :
    M.lagrangeHybridSchwarz k U S τ =
      (τ • (M.lagrangeAdditiveSchwarz k S).compression
        (M.lagrangeGradientSpace k M.domainOpens).subtypeL).hybridCorrection
          (U.submoduleOf (M.lagrangeGradientSpace k M.domainOpens)) := (rfl)

/-- The additive Schwarz operator on the gradient space of the mesh is positive. -/
private theorem isPositive_compression_lagrangeAdditiveSchwarz :
    ((M.lagrangeAdditiveSchwarz k S).compression
      (M.lagrangeGradientSpace k M.domainOpens).subtypeL).IsPositive := by
  rw [ContinuousLinearMap.compression_def]
  exact (M.isPositive_lagrangeAdditiveSchwarz S).adjoint_conj _

variable {S} in
/-- The additive Schwarz operator on the gradient space of the mesh has norm at most `N` if each
cell belongs to at most `N` subdomains. -/
private theorem norm_compression_lagrangeAdditiveSchwarz_le {N : ℕ}
    (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) :
    ‖(M.lagrangeAdditiveSchwarz k S).compression
      (M.lagrangeGradientSpace k M.domainOpens).subtypeL‖ ≤ N := by
  refine (ContinuousLinearMap.norm_compression_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (Submodule.norm_subtypeL_le _))).trans (M.norm_lagrangeAdditiveSchwarz_le hN)

variable {τ} in
/-- The hybrid operator is positive, and therefore self-adjoint. -/
theorem isPositive_lagrangeHybridSchwarz (hτ : 0 ≤ τ) :
    (M.lagrangeHybridSchwarz k U S τ).IsPositive := by
  rw [lagrangeHybridSchwarz_def]
  exact ((M.isPositive_compression_lagrangeAdditiveSchwarz S).smul_of_nonneg hτ).hybridCorrection _

/-- **The error of one step of the hybrid Schwarz method.** Start from `v₀`, let `v₁ - v₀` be the
exact solve for the error `u - v₀` in the coarse space, the zero-boundary Lagrange space of degree
`l` of a mesh `M₀` inside that of `M`, let the `w j` be the exact solves for the error `u - v₁` in
the local spaces of the `S j`, and let `v₂` be the result of a coarse solve after the correction
`v₁ + τ ∑_j w j`. If `g` is the gradient of `u - v₀`, then the gradient of `u - v₂` is `1 - P`
applied to `g`, for the hybrid operator `P` with damping `τ`. -/
theorem gradient_sub_eq_one_sub_lagrangeHybridSchwarz {M₀ : SimplicialMesh d} {l : ℕ}
    (hM₀ : M₀.lagrangeSpace l ≤ M.lagrangeSpace k)
    {u v₀ v₁ v₂ : W1p0 volume M.domainOpens 2} {w : ι → W1p0 volume M.domainOpens 2}
    {g : M.lagrangeGradientSpace k M.domainOpens}
    (hg : W1p.gradient ((u - v₀ : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2) = g)
    (hv₁ : PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2)
      (W1p.gradient ((u - v₀ : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2))
      (v₁ - v₀))
    (hw : ∀ j, PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M.localLagrangeSubmoduleW1p0 k 2 (S j))
      (W1p.gradient ((u - v₁ : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2)) (w j))
    (hv₂ : PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2)
      (W1p.gradient ((u - (v₁ + τ • ∑ j, w j) : W1p0 volume M.domainOpens 2) :
        W1p volume M.domainOpens 2))
      (v₂ - (v₁ + τ • ∑ j, w j))) :
    W1p.gradient ((u - v₂ : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2) =
      ((1 - M.lagrangeHybridSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S τ) g :
        Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) := by
  have hU := M₀.lagrangeGradientSpace_le_of_lagrangeSpace_le hM₀ M.domainOpens
  have h₁ := M.gradient_sub_eq_one_sub_starProjection hU hg
    (M₀.isPivotProjection_lagrangeSubmoduleW1p0_iff.1 hv₁).2
  rw [lagrangeHybridSchwarz_def, ContinuousLinearMap.one_sub_hybridCorrection, mul_apply_eq_comp,
    mul_apply_eq_comp]
  refine M.gradient_sub_eq_one_sub_starProjection hU ?_
    (M₀.isPivotProjection_lagrangeSubmoduleW1p0_iff.1 hv₂).2
  generalize (1 - ((M₀.lagrangeGradientSpace l M.domainOpens).submoduleOf
    (M.lagrangeGradientSpace k M.domainOpens)).starProjection) g = f at h₁ ⊢
  have hsum := M.gradient_sum_eq_lagrangeAdditiveSchwarz S hw
  rw [sub_apply, one_apply_eq_self, smul_apply, ← sub_sub, Submodule.coe_sub, map_sub,
    Submodule.coe_smul, map_smul, Submodule.coe_sum, hsum, h₁,
    Submodule.coe_sub (M.lagrangeGradientSpace k M.domainOpens), Submodule.coe_smul,
    ContinuousLinearMap.coe_compression_subtypeL_apply _ _ _
      (M.lagrangeAdditiveSchwarz_apply_mem S _)]

variable {U S} in
/-- The lower bound of the additive Schwarz operator on the fine functions orthogonal to the coarse
space, from a stable splitting. -/
private theorem norm_sq_le_mul_inner_compression_of_mem_orthogonal {K : ℝ}
    (hK : ∀ g ∈ M.lagrangeGradientSpace k M.domainOpens, ∃ g₀ ∈ U,
      ∃ w : ι → Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))),
        (∀ j, w j ∈ M.localLagrangeGradientSpace k (S j)) ∧ g₀ + ∑ j, w j = g ∧
        ‖g₀‖ ^ 2 + ∑ j, ‖w j‖ ^ 2 ≤ K * ‖g‖ ^ 2)
    {x : M.lagrangeGradientSpace k M.domainOpens}
    (hx : x ∈ (U.submoduleOf (M.lagrangeGradientSpace k M.domainOpens))ᗮ) :
    ‖x‖ ^ 2 ≤ K * ⟪(M.lagrangeAdditiveSchwarz k S).compression
      (M.lagrangeGradientSpace k M.domainOpens).subtypeL x, x⟫_ℝ := by
  let F := M.lagrangeGradientSpace k M.domainOpens
  obtain ⟨g₀, hg₀, w, hw, hsum, hle⟩ := hK x x.property
  have hg₀F : g₀ ∈ F := by
    rw [eq_sub_of_add_eq hsum]
    exact sub_mem x.property (sum_mem fun j _ ↦ M.localLagrangeGradientSpace_le _ (hw j))
  have : FiniteDimensional ℝ ↥(U ⊓ F) := Submodule.finiteDimensional_of_le inf_le_right
  have h := M.norm_sq_le_mul_inner_lagrangeTwoLevelSchwarz (U := U ⊓ F) ⟨hg₀, hg₀F⟩ hw hsum hle
  -- The coarse projection of `x` is zero.
  have h0 : (U ⊓ F).starProjection (x : Lp (EuclideanSpace ℝ (Fin d)) 2 _) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 fun f hf ↦ hx ⟨f, hf.2⟩ hf.1
  rw [inner_lagrangeTwoLevelSchwarz_apply, add_apply, h0, zero_add] at h
  exact h.trans_eq (congrArg (K * ·)
    (ContinuousLinearMap.compression_apply_inner _ F.subtypeL x x).symm)

end Operator

/-- **The condition number of the hybrid two-level Schwarz method.** Under the hypotheses of
`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le`, the hybrid operator
without damping is invertible, its spectrum lies in `[(C (N + 1) (1 + L H)²)⁻¹, max 1 N]` and its
condition number is at most `C (N + 1)² (1 + L H)²`. The upper bound for the spectrum is `max 1 N`,
where the one for the additive method is `N + 1`. -/
theorem exists_conditionNumber_lagrangeHybridSchwarz_le [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0), M.IsNodalPartitionOfUnity k S θ L →
        let P := M.lagrangeHybridSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S 1
        IsUnit P ∧
          spectrum ℝ P ⊆ Icc (C * (N + 1) * (1 + L * M₀.meshSize) ^ 2)⁻¹ (max 1 N) ∧
          conditionNumber P ≤ C * (N + 1) ^ 2 * (1 + L * M₀.meshSize) ^ 2 := by
  obtain ⟨C, hC, hdec⟩ :=
    exists_add_sum_eq_and_norm_sq_add_sum_le_of_mem_lagrangeGradientSpace (d := d) hl hk σ
  refine ⟨C, hC, fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ ↦ ?_⟩
  have hH := M₀.meshSize_nonneg
  set K : ℝ := C * (N + 1) * (1 + L * M₀.meshSize) ^ 2 with hKdef
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by simp))
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hK0 : 0 < K := one_pos.trans_le hK
  have hcoer (g : M.lagrangeGradientSpace k M.domainOpens) : K⁻¹ * ‖g‖ ^ 2 ≤
      ⟪M.lagrangeHybridSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S 1 g, g⟫_ℝ := by
    have h := ContinuousLinearMap.min_one_mul_norm_sq_le_re_inner_hybridCorrection (c := K⁻¹)
      (fun x hx ↦ (inv_mul_le_iff₀ hK0).2 (M.norm_sq_le_mul_inner_compression_of_mem_orthogonal
        (hdec M₀ M hdom href hσ₀ hM₀ hσ S N hN θ L hθ) hx)) g
    rwa [min_eq_right (inv_le_one_of_one_le₀ hK),
      ← one_smul ℝ (ContinuousLinearMap.compression _ _), ← lagrangeHybridSchwarz_def] at h
  have hnorm : ‖M.lagrangeHybridSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S 1‖ ≤
      max 1 (N : ℝ) := by
    rw [lagrangeHybridSchwarz_def, one_smul]
    exact (ContinuousLinearMap.norm_hybridCorrection_le _ _).trans
      (max_le_max_left _ (M.norm_compression_lagrangeAdditiveSchwarz_le hN))
  have hpos := M.isPositive_lagrangeHybridSchwarz (k := k)
    (M₀.lagrangeGradientSpace l M.domainOpens) S zero_le_one
  refine ⟨ContinuousLinearMap.isUnit_of_coercive _ (inv_pos.2 hK0) hcoer,
    fun r hr ↦ ⟨ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner _ hcoer hr,
      (hpos.spectrum_subset_Icc_of_norm_le hnorm hr).2⟩,
    (ContinuousLinearMap.conditionNumber_le_of_coercive (inv_pos.2 hK0) hcoer
      (hnorm.trans (max_le (by simp) (by simp) : max 1 (N : ℝ) ≤ N + 1))).trans_eq ?_⟩
  rw [div_inv_eq_mul, hKdef]
  ring

/-- **Convergence of the hybrid two-level Schwarz method.** Under the hypotheses of
`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le`, and for a damping
`0 ≤ τ ≤ 1` with `τ N ≤ 1`, the error operator `1 - P` of the hybrid method satisfies
`‖1 - P‖ ≤ 1 - τ / (C (N + 1) (1 + L H)²)`. -/
theorem exists_norm_one_sub_lagrangeHybridSchwarz_le [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0), M.IsNodalPartitionOfUnity k S θ L →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → τ * N ≤ 1 →
        ‖1 - M.lagrangeHybridSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S τ‖ ≤
          1 - τ / (C * (N + 1) * (1 + L * M₀.meshSize) ^ 2) := by
  obtain ⟨C, hC, hdec⟩ :=
    exists_add_sum_eq_and_norm_sq_add_sum_le_of_mem_lagrangeGradientSpace (d := d) hl hk σ
  refine ⟨C, hC, fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ L hθ τ hτ hτ1 hτN ↦ ?_⟩
  have hH := M₀.meshSize_nonneg
  set K : ℝ := C * (N + 1) * (1 + L * M₀.meshSize) ^ 2
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by simp))
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hK0 : 0 < K := one_pos.trans_le hK
  rw [lagrangeHybridSchwarz_def]
  refine ContinuousLinearMap.norm_one_sub_hybridCorrection_le
    ((M.isPositive_compression_lagrangeAdditiveSchwarz S).smul_of_nonneg hτ).isSymmetric ?_
    ((div_le_one hK0).2 (hτ1.trans hK)) fun x hx ↦ ?_
  · rw [norm_smul, Real.norm_of_nonneg hτ]
    exact (mul_le_mul_of_nonneg_left (M.norm_compression_lagrangeAdditiveSchwarz_le hN) hτ).trans
      hτN
  · have h := M.norm_sq_le_mul_inner_compression_of_mem_orthogonal
      (hdec M₀ M hdom href hσ₀ hM₀ hσ S N hN θ L hθ) hx
    rw [smul_apply, real_inner_smul_left, RCLike.re_to_real, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hK0).2 h) hτ

/-- **The condition number of the hybrid two-level Schwarz method** for subdomains that overlap by a
width `δ`, in the sense that they carry a nodal partition of unity with Lipschitz constant `c/δ`: it
is at most `C (N + 1)² (1 + H/δ)²`. The constant `C` depends only on the dimension, `l`, `k`, `σ`
and `c`. -/
theorem exists_conditionNumber_lagrangeHybridSchwarz_le_div [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) (c : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ≥0), M.IsNodalPartitionOfUnity k S θ (c / δ) →
        conditionNumber
            (M.lagrangeHybridSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S 1) ≤
          C * (N + 1) ^ 2 * (1 + M₀.meshSize / δ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_conditionNumber_lagrangeHybridSchwarz_le (d := d) hl hk σ
  refine ⟨C * (1 + c) ^ 2, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by simp)),
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ δ hθ ↦
      (h M₀ M hdom href hσ₀ hM₀ hσ S N hN θ (c / δ) hθ).2.2.trans ?_⟩
  have hH := M₀.meshSize_nonneg
  calc _ ≤ C * (N + 1) ^ 2 * ((1 + c) * (1 + M₀.meshSize / δ)) ^ 2 := by
        gcongr
        exact M₀.one_add_div_mul_meshSize_le c δ
    _ = _ := by ring

/-- **Convergence of the hybrid two-level Schwarz method** for subdomains that overlap by a width
`δ`, in the sense that they carry a nodal partition of unity with Lipschitz constant `c/δ`: for a
damping `0 ≤ τ ≤ 1` with `τ N ≤ 1` the error operator satisfies
`‖1 - P‖ ≤ 1 - τ / (C (N + 1) (1 + H/δ)²)`. The constant `C` depends only on the dimension, `l`,
`k`, `σ` and `c`. -/
theorem exists_norm_one_sub_lagrangeHybridSchwarz_le_div [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) (c : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ≥0), M.IsNodalPartitionOfUnity k S θ (c / δ) →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → τ * N ≤ 1 →
        ‖1 - M.lagrangeHybridSchwarz k (M₀.lagrangeGradientSpace l M.domainOpens) S τ‖ ≤
          1 - τ / (C * (N + 1) * (1 + M₀.meshSize / δ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_one_sub_lagrangeHybridSchwarz_le (d := d) hl hk σ
  refine ⟨C * (1 + c) ^ 2, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by simp)),
    fun M₀ M hdom href hσ₀ hM₀ hσ ι _ S N hN θ δ hθ τ hτ hτ1 hτN ↦
      (h M₀ M hdom href hσ₀ hM₀ hσ S N hN θ (c / δ) hθ τ hτ hτ1 hτN).trans
        (sub_le_sub_left ?_ 1)⟩
  have hH := M₀.meshSize_nonneg
  refine div_le_div_of_nonneg_left hτ (by positivity) ?_
  calc _ ≤ C * (N + 1) * ((1 + c) * (1 + M₀.meshSize / δ)) ^ 2 := by
        gcongr
        exact M₀.one_add_div_mul_meshSize_le c δ
    _ = _ := by ring

end TauCeti.SimplicialMesh
