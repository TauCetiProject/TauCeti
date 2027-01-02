/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Schwarz.TwoLevel
public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.Sweep
import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.MultiplicativeSchwarz
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# The multiplicative two-level Schwarz method for Lagrange elements

One step of the multiplicative Schwarz method for the Poisson problem corrects an approximation by
an exact solve in a coarse finite element space, and then by exact local solves in the overlapping
subdomains `S 0, …, S (n - 1)`, one after the other, each for the current residual. In gradient
coordinates the error is multiplied by
`E = (1 - P_{n-1}) ⋯ (1 - P_0) (1 - P_c)`, where `P_c` and the `P_j` are the orthogonal projections
onto the coarse and the local gradient spaces. This file constructs `E` as an operator on the
gradient space of the fine mesh (`TauCeti.SimplicialMesh.lagrangeMultiplicativeSchwarzError`),
identifies it with the error of the iteration, and bounds its norm.

The hypotheses are those of the additive method
(`TauCeti.SimplicialMesh.exists_conditionNumber_lagrangeTwoLevelSchwarz_le`), except that the
overlap is measured by the number `m` of subdomains that share a cell with a given one. This number
bounds the matrix of the strengthened Cauchy–Schwarz inequalities between the local spaces. Then
`‖E‖² ≤ 1 - 1 / (C (m + 1)³ (1 + H/δ)²)` for a coarse mesh of size `H` and subdomains that overlap
by a width `δ`, so the method converges at a rate that does not depend on the fine mesh or on the
number of subdomains.

## Main results

* `TauCeti.SimplicialMesh.isOrtho_localLagrangeGradientSpace`: the gradient spaces of subdomains
  without a common cell are orthogonal.
* `TauCeti.SimplicialMesh.gradient_sub_eq_lagrangeMultiplicativeSchwarzError`: the error of one step
  of the method is `E` applied to the error before it.
* `TauCeti.SimplicialMesh.norm_lagrangeMultiplicativeSchwarzError_sq_le`: the bound in terms of the
  constant of a stable splitting.
* `TauCeti.SimplicialMesh.exists_norm_lagrangeMultiplicativeSchwarzError_sq_le` and
  `TauCeti.SimplicialMesh.exists_norm_lagrangeMultiplicativeSchwarzError_sq_le_div`: the bounds in
  terms of the Lipschitz constant of the partition of unity and of the overlap width.

## References

* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Sections 2.3 and 3.1–3.3, Theorem 2.9.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.4.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} (M : SimplicialMesh d)

/-- The gradient spaces of two subdomains without a common cell are orthogonal. -/
theorem isOrtho_localLagrangeGradientSpace {S S' : Set (Fin M.numCells)} (h : Disjoint S S') :
    M.localLagrangeGradientSpace k S ⟂ M.localLagrangeGradientSpace k S' := by
  -- Each cell belongs to at most one of `S`, `S'`, so `‖f ± g‖² ≤ ‖f‖² + ‖g‖²`.
  have hN (i : Fin M.numCells) : {j : Fin 2 | i ∈ ![S, S'] j}.ncard ≤ 1 := by
    refine (ncard_le_one_iff (toFinite _)).2 fun {a b} ha hb ↦ ?_
    have hi : i ∈ S → i ∉ S' := fun hi ↦ disjoint_left.1 h hi
    fin_cases a <;> fin_cases b <;> simp_all
  have key {f g} (hf : f ∈ M.localLagrangeGradientSpace k S)
      (hg : g ∈ M.localLagrangeGradientSpace k S') : ⟪f, g⟫_ℝ ≤ 0 := by
    have := M.norm_sum_sq_le_of_mem_localLagrangeGradientSpace (k := k) hN (g := ![f, g])
      (Fin.forall_fin_two.2 ⟨hf, hg⟩)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one,
      one_mul, norm_add_sq_real] at this
    linarith
  refine Submodule.isOrtho_iff_inner_eq.2 fun f hf g hg ↦ le_antisymm (key hf hg) ?_
  simpa using key hf (neg_mem hg)

section Operator

variable {n : ℕ}

/-- The error operator of the multiplicative Schwarz method for the Poisson energy, in gradient
coordinates: on the gradient space of the mesh, the product
`(1 - P_{n-1}) ⋯ (1 - P_0) (1 - P_c)`, where `P_c` is the orthogonal projection onto the part of the
coarse gradient space `U` in the gradient space of the mesh, and `P_j` the one onto the local
gradient space of `S j`. The coarse correction comes first. -/
def lagrangeMultiplicativeSchwarzError (k : ℕ) (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
    (S : Fin n → Set (Fin M.numCells)) :
    M.lagrangeGradientSpace k M.domainOpens →L[ℝ] M.lagrangeGradientSpace k M.domainOpens :=
  sweep (Fin.cons (U.submoduleOf (M.lagrangeGradientSpace k M.domainOpens)).starProjection
    fun j ↦ ((M.localLagrangeGradientSpace k (S j)).submoduleOf
      (M.lagrangeGradientSpace k M.domainOpens)).starProjection)

/-- The error operator is the sweep of the coarse projection followed by the local ones. -/
theorem lagrangeMultiplicativeSchwarzError_def (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
    (S : Fin n → Set (Fin M.numCells)) :
    M.lagrangeMultiplicativeSchwarzError k U S =
      sweep (Fin.cons (U.submoduleOf (M.lagrangeGradientSpace k M.domainOpens)).starProjection
        fun j ↦ ((M.localLagrangeGradientSpace k (S j)).submoduleOf
          (M.lagrangeGradientSpace k M.domainOpens)).starProjection) := (rfl)

/-- **The error of one step of the multiplicative Schwarz method.** Start from `v 0`, let
`v 1 - v 0` be the exact solve for the error `u - v 0` in the coarse space, the zero-boundary
Lagrange space of degree `l` of a mesh `M₀` inside that of `M`, and let `v (j + 2) - v (j + 1)` be
the exact solve for the error `u - v (j + 1)` in the local space of `S j`. If `g` is the gradient of
`u - v 0`, then the gradient of `u - v (n + 1)` is the error operator applied to `g`. The solves use
only the energy products of `u` with test functions, which the Poisson problem prescribes when `u`
is its Galerkin solution. -/
theorem gradient_sub_eq_lagrangeMultiplicativeSchwarzError {M₀ : SimplicialMesh d} {l : ℕ}
    (hM₀ : M₀.lagrangeSpace l ≤ M.lagrangeSpace k) (S : Fin n → Set (Fin M.numCells))
    {u : W1p0 volume M.domainOpens 2} {v : ℕ → W1p0 volume M.domainOpens 2}
    {g : M.lagrangeGradientSpace k M.domainOpens}
    (hg : W1p.gradient ((u - v 0 : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2) = g)
    (hcoarse : PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M₀.lagrangeSubmoduleW1p0 l M.domainOpens 2)
      (W1p.gradient ((u - v 0 : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2))
      (v 1 - v 0))
    (hlocal : ∀ j : Fin n, PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M.localLagrangeSubmoduleW1p0 k 2 (S j))
      (W1p.gradient ((u - v (j + 1) : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2))
      (v (j + 2) - v (j + 1))) :
    W1p.gradient ((u - v (n + 1) : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2) =
      (M.lagrangeMultiplicativeSchwarzError k (M₀.lagrangeGradientSpace l M.domainOpens) S g :
        Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) := by
  rw [lagrangeMultiplicativeSchwarzError_def, sweep_def]
  set P : Fin (n + 1) → _ := Fin.cons _ _
  suffices h : ∀ i ≤ n + 1, W1p.gradient ((u - v i : W1p0 volume M.domainOpens 2) :
      W1p volume M.domainOpens 2) = (partialSweep P i g : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) from h _ le_rfl
  intro i hi
  induction i with
  | zero => simpa using hg
  | succ i ih =>
    have ih := ih (by omega)
    have hsucc := partialSweep_succ P ⟨i, by omega⟩
    rw [Fin.val_mk] at hsucc
    rw [hsucc, mul_apply_eq_comp]
    cases i with
    | zero =>
      exact M.gradient_sub_eq_one_sub_starProjection
        (M₀.lagrangeGradientSpace_le_of_lagrangeSpace_le hM₀ _) ih
        (M₀.isPivotProjection_lagrangeSubmoduleW1p0_iff.1 hcoarse).2
    | succ j =>
      exact M.gradient_sub_eq_one_sub_starProjection (M.localLagrangeGradientSpace_le _) ih
        (M.isPivotProjection_localLagrangeSubmoduleW1p0_iff.1 (hlocal ⟨j, by omega⟩)).2

variable {M} in
/-- **The multiplicative Schwarz bound for a given stable splitting.** Let each of the sets `S j`
share a cell with at most `m` of them, itself included, and let every `g` in the gradient space of
the mesh be the sum of some `g₀` in the coarse space `U` and local gradients `w_j` with
`‖g₀‖² + ∑_j ‖w_j‖² ≤ K ‖g‖²`, where `1 ≤ K`. Then the error operator satisfies
`‖E‖² ≤ 1 - 1 / ((2 m² + 1) K)`. -/
theorem norm_lagrangeMultiplicativeSchwarzError_sq_le {U : Submodule ℝ
      (Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))}
    {S : Fin n → Set (Fin M.numCells)} {m : ℕ} {K : ℝ}
    (hm : ∀ j, {j' | (S j ∩ S j').Nonempty}.ncard ≤ m) (hK1 : 1 ≤ K)
    (hK : ∀ g ∈ M.lagrangeGradientSpace k M.domainOpens, ∃ g₀ ∈ U,
      ∃ w : Fin n → Lp (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))),
        (∀ j, w j ∈ M.localLagrangeGradientSpace k (S j)) ∧ g₀ + ∑ j, w j = g ∧
        ‖g₀‖ ^ 2 + ∑ j, ‖w j‖ ^ 2 ≤ K * ‖g‖ ^ 2) :
    ‖M.lagrangeMultiplicativeSchwarzError k U S‖ ^ 2 ≤ 1 - 1 / ((2 * m ^ 2 + 1) * K) := by
  set F := M.lagrangeGradientSpace k M.domainOpens
  let W : Fin (n + 1) → Submodule ℝ F :=
    Fin.cons (U.submoduleOf F) fun j ↦ (M.localLagrangeGradientSpace k (S j)).submoduleOf F
  have hE : M.lagrangeMultiplicativeSchwarzError k U S = sweep fun i ↦ (W i).starProjection := by
    rw [lagrangeMultiplicativeSchwarzError_def]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  have hmW (i : Fin n) : {j : Fin n | ¬ W i.succ ⟂ W j.succ}.ncard ≤ m := by
    refine (ncard_le_ncard fun j hj ↦ ?_).trans (hm i)
    by_contra h
    refine hj (Submodule.isOrtho_iff_inner_eq.2 fun f hf g hg ↦ ?_)
    exact (M.isOrtho_localLagrangeGradientSpace (disjoint_iff_inter_eq_empty.2
      (not_nonempty_iff_eq_empty.1 h))).inner_eq (Submodule.mem_submoduleOf.1 hf)
        (Submodule.mem_submoduleOf.1 hg)
  have hsplit (g : F) : ∃ w : Fin (n + 1) → F, (∀ i, w i ∈ W i) ∧ ∑ i, w i = g ∧
      ∑ i, ‖w i‖ ^ 2 ≤ K * ‖g‖ ^ 2 := by
    obtain ⟨g₀, hg₀, w, hw, hsum, hle⟩ := hK g g.property
    have hwF (j : Fin n) : w j ∈ F := M.localLagrangeGradientSpace_le _ (hw j)
    have hg₀F : g₀ ∈ F := by
      rw [eq_sub_of_add_eq hsum]
      exact sub_mem g.property (sum_mem fun j _ ↦ hwF j)
    refine ⟨Fin.cons ⟨g₀, hg₀F⟩ fun j ↦ ⟨w j, hwF j⟩, fun i ↦ ?_, ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact hg₀
      | succ j => exact hw j
    · ext1
      simpa [Fin.sum_univ_succ] using hsum
    · simpa [Fin.sum_univ_succ] using hle
  have hD : 1 ≤ (2 * (m : ℝ) ^ 2 + 1) * K :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hK1
  rw [hE, ← Real.sq_sqrt (sub_nonneg.2 ((div_le_one (one_pos.trans_le hD)).2 hD))]
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_sqrt_of_forall_sq_norm_le _
    (norm_sweep_starProjection_apply_sq_le hmW hsplit)) 2

end Operator

/-- **Convergence of the multiplicative two-level Schwarz method**, in terms of the Lipschitz
constant of the partition of unity. For positive degrees `l`, `k` and every real `σ` there is
`C ≥ 1` with the following property. Let the mesh `M` refine the mesh `M₀` of the same open domain,
with `h_K ≤ σ ρ_K` for every cell of either and with `M₀` having connected stars and mesh size `H`.
Let each of the finitely many sets `S j` share a cell with at most `m` of them, itself included, and
let them carry a nodal partition of unity with Lipschitz constant `L`. Then the error operator `E`
of the multiplicative Schwarz method, with the coarse space of degree `l` on `M₀` and the local
spaces of degree `k` on `M`, satisfies `‖E‖² ≤ 1 - 1 / (C (m + 1)³ (1 + L H)²)`. -/
theorem exists_norm_lagrangeMultiplicativeSchwarzError_sq_le [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {n : ℕ} (S : Fin n → Set (Fin M.numCells)) (m : ℕ),
        (∀ j, {j' | (S j ∩ S j').Nonempty}.ncard ≤ m) →
      ∀ (θ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0), M.IsNodalPartitionOfUnity k S θ L →
        ‖M.lagrangeMultiplicativeSchwarzError k (M₀.lagrangeGradientSpace l M.domainOpens) S‖ ^ 2 ≤
          1 - 1 / (C * (m + 1) ^ 3 * (1 + L * M₀.meshSize) ^ 2) := by
  obtain ⟨C, hC, hdec⟩ :=
    exists_add_sum_eq_and_norm_sq_add_sum_le_of_mem_lagrangeGradientSpace (d := d) hl hk σ
  refine ⟨2 * C, by linarith, fun M₀ M hdom href hσ₀ hM₀ hσ n S m hm θ L hθ ↦ ?_⟩
  have hH := M₀.meshSize_nonneg
  -- A cell of `S j` lies only in subdomains that meet `S j`, so at most `m` contain it.
  have hN (i : Fin M.numCells) : {j | i ∈ S j}.ncard ≤ m := by
    rcases {j | i ∈ S j}.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · simp [h]
    · exact (ncard_le_ncard (t := {j' | (S j ∩ S j').Nonempty}) fun j' hj' ↦ ⟨i, hj, hj'⟩).trans
        (hm j)
  have hK : 1 ≤ C * (m + 1) * (1 + L * M₀.meshSize) ^ 2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by simp))
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  refine (M.norm_lagrangeMultiplicativeSchwarzError_sq_le hm hK
    (hdec M₀ M hdom href hσ₀ hM₀ hσ S m hN θ L hθ)).trans
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) ?_) 1)
  calc (2 * (m : ℝ) ^ 2 + 1) * (C * (m + 1) * (1 + L * M₀.meshSize) ^ 2)
      ≤ (2 * (m + 1) ^ 2) * (C * (m + 1) * (1 + L * M₀.meshSize) ^ 2) := by
        gcongr
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    _ = _ := by ring

/-- **Convergence of the multiplicative two-level Schwarz method** for subdomains that overlap by a
width `δ`, in the sense that they carry a nodal partition of unity with Lipschitz constant `c/δ`.
Under the other hypotheses of
`TauCeti.SimplicialMesh.exists_norm_lagrangeMultiplicativeSchwarzError_sq_le`, the error operator
satisfies `‖E‖² ≤ 1 - 1 / (C (m + 1)³ (1 + H/δ)²)`. The constant `C` depends only on the dimension,
`l`, `k`, `σ` and `c`; it does not depend on the mesh sizes, the overlap or the number of
subdomains. -/
theorem exists_norm_lagrangeMultiplicativeSchwarzError_sq_le_div [NeZero d] {l : ℕ} (hl : 0 < l)
    (hk : 0 < k) (σ : ℝ) (c : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M₀ M : SimplicialMesh d), M₀.domainOpens = M.domainOpens →
      (∀ i, ∃ j, (M.cell i).closedInterior ⊆ (M₀.cell j).closedInterior) →
      (∀ i, (M₀.cell i).cellDiam ≤ σ * (M₀.cell i).cellInball) → M₀.HasConnectedStars →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {n : ℕ} (S : Fin n → Set (Fin M.numCells)) (m : ℕ),
        (∀ j, {j' | (S j ∩ S j').Nonempty}.ncard ≤ m) →
      ∀ (θ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ (c / δ) →
        ‖M.lagrangeMultiplicativeSchwarzError k (M₀.lagrangeGradientSpace l M.domainOpens) S‖ ^ 2 ≤
          1 - 1 / (C * (m + 1) ^ 3 * (1 + M₀.meshSize / δ) ^ 2) := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_lagrangeMultiplicativeSchwarzError_sq_le (d := d) hl hk σ
  refine ⟨C * (1 + c) ^ 2, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by simp)),
    fun M₀ M hdom href hσ₀ hM₀ hσ n S m hm θ δ hθ ↦
      (h M₀ M hdom href hσ₀ hM₀ hσ S m hm θ (c / δ) hθ).trans (sub_le_sub_left ?_ 1)⟩
  have hH := M₀.meshSize_nonneg
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc _ ≤ C * (m + 1) ^ 3 * ((1 + c) * (1 + M₀.meshSize / δ)) ^ 2 := by
        gcongr
        exact M₀.one_add_div_mul_meshSize_le c δ
    _ = _ := by ring

end TauCeti.SimplicialMesh
