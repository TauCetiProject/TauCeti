/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.OverlappingDecomposition
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents

/-!
# Exact local Schwarz corrections for Lagrange elements

For the Poisson energy, taking the weak gradient identifies a local finite element space with a
finite-dimensional subspace of `L²(Ω; ℝᵈ)`. Orthogonal projection onto this subspace is the exact
local Schwarz correction in energy coordinates. This file constructs that subspace and proves
existence and uniqueness of the corresponding local variational solve.

If each mesh cell belongs to at most `N` local subdomains, the sum of the local energy projections
has norm at most `N` and spectrum in `[0, N]`. Adding an exact coarse energy projection gives the
bounds `N + 1` and `[0, N + 1]`. These are the upper spectral estimates for the overlapping
additive Schwarz method. They require neither shape regularity nor a stable decomposition;
the latter is needed for a positive lower spectral bound.

The operators act on the ambient space of square-integrable vector fields. On gradients of
finite element functions their action is exactly the gradient of the sum of the local solves.
The ambient spectrum can contain zero, including on the orthogonal complement of all the local
gradient spaces.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Sections 7.1 and 7.4, especially the upper estimate in Theorem 7.4.28.
* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Sections 2.2 and 3.1–3.3.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} (M : SimplicialMesh d)

/-- The weak gradients of the local Lagrange functions supported on the cells in `S`, viewed
as a subspace of the square-integrable vector fields on the mesh domain. -/
def localLagrangeGradientSpace (k : ℕ) (S : Set (Fin M.numCells)) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :=
  (M.localLagrangeSubmoduleW1p0 k 2 S).map
    (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)

/-- A vector field lies in the local gradient space exactly when it is the gradient of a
local finite element function. -/
@[simp]
theorem mem_localLagrangeGradientSpace_iff {S : Set (Fin M.numCells)}
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))} :
    g ∈ M.localLagrangeGradientSpace k S ↔
      ∃ u ∈ M.localLagrangeSubmoduleW1p0 k 2 S,
        W1p.gradient u = g := by
  simp [localLagrangeGradientSpace, Submodule.mem_map]

/-- The local gradient spaces are finite-dimensional, so their orthogonal projections exist. -/
instance finiteDimensional_localLagrangeGradientSpace (S : Set (Fin M.numCells)) :
    FiniteDimensional ℝ (M.localLagrangeGradientSpace k S) := by
  unfold localLagrangeGradientSpace
  infer_instance

/-- A local function solves the energy correction problem exactly when its gradient is the
orthogonal projection of the input gradient onto the local gradient space. -/
theorem gradient_eq_localLagrangeGradientSpace_starProjection_iff
    {S : Set (Fin M.numCells)} {u : W1p volume M.domainOpens 2} {w : W1p0 volume M.domainOpens 2}
    (hw : w ∈ M.localLagrangeSubmoduleW1p0 k 2 S) :
    W1p.gradient (w : W1p volume M.domainOpens 2) =
        (M.localLagrangeGradientSpace k S).starProjection
          (W1p.gradient u) ↔
      ∀ v ∈ M.localLagrangeSubmoduleW1p0 k 2 S,
        ⟪W1p.gradient (u - (w : W1p volume M.domainOpens 2)),
          W1p.gradient (v : W1p volume M.domainOpens 2)⟫_ℝ = 0 := by
  constructor
  · intro h v hv
    rw [map_sub, h]
    exact (M.localLagrangeGradientSpace k S).starProjection_inner_eq_zero _ _
      (M.mem_localLagrangeGradientSpace_iff.mpr ⟨v, hv, rfl⟩)
  · intro h
    symm
    apply (M.localLagrangeGradientSpace k S).eq_starProjection_of_mem_of_inner_eq_zero
      (M.mem_localLagrangeGradientSpace_iff.mpr ⟨w, hw, rfl⟩)
    intro g hg
    obtain ⟨v, hv, rfl⟩ := M.mem_localLagrangeGradientSpace_iff.mp hg
    simpa only [map_sub] using h v hv

/-- **The exact local solve.** In positive dimension, every `u ∈ H¹(Ω)` has a unique local
finite element correction `w` satisfying `⟨∇(u - w), ∇v⟩ = 0` for all local test functions `v`.
No Poincaré constant or mesh regularity assumption is needed. -/
theorem existsUnique_localLagrange_energyCorrection [NeZero d] (S : Set (Fin M.numCells))
    (u : W1p volume M.domainOpens 2) :
    ∃! w : W1p0 volume M.domainOpens 2,
      w ∈ M.localLagrangeSubmoduleW1p0 k 2 S ∧
        ∀ v ∈ M.localLagrangeSubmoduleW1p0 k 2 S,
          ⟪W1p.gradient (u - (w : W1p volume M.domainOpens 2)),
            W1p.gradient (v : W1p volume M.domainOpens 2)⟫_ℝ = 0 := by
  obtain ⟨w, hw, heq⟩ := M.mem_localLagrangeGradientSpace_iff.mp
    ((M.localLagrangeGradientSpace k S).starProjection_apply_mem
      (W1p.gradient u))
  refine ExistsUnique.intro w ?_ ?_
  · exact ⟨hw, (M.gradient_eq_localLagrangeGradientSpace_starProjection_iff hw).mp heq⟩
  · intro z hz
    have hzproj := (M.gradient_eq_localLagrangeGradientSpace_starProjection_iff hz.1).mpr hz.2
    apply sub_eq_zero.mp
    apply W1p0.eq_zero_of_gradient_eq_zero (by simp : (2 : ℝ≥0∞) ≠ ∞)
    simp only [Submodule.coe_sub, map_sub, hzproj, heq, sub_self]

/-- **Energy of a sum of local gradients.** A cell overlap of at most `N` bounds the squared
norm of their sum by `N` times the sum of their squared norms. -/
theorem norm_sum_sq_le_of_mem_localLagrangeGradientSpace {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N)
    {g : ι → Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    (hg : ∀ j, g j ∈ M.localLagrangeGradientSpace k (S j)) :
    ‖∑ j, g j‖ ^ 2 ≤ N * ∑ j, ‖g j‖ ^ 2 := by
  choose u hu heq using fun j ↦ M.mem_localLagrangeGradientSpace_iff.mp (hg j)
  have h := M.norm_gradient_sum_sq_le hN (u := fun j ↦ (u j : W1p volume M.domainOpens 2))
    (fun j i hi ↦ by rw [(M.mem_localLagrangeSubmoduleW1p0_iff.mp (hu j)).2 i hi, map_zero])
  simpa only [map_sum, heq] using h

/-- The additive Schwarz operator for the exact local Poisson solves, in gradient coordinates.
It acts on all square-integrable vector fields by the sum of the local energy projections. -/
def lagrangeSchwarz (k : ℕ) {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) :
    Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ j, (M.localLagrangeGradientSpace k (S j)).starProjection

/-- The additive Schwarz operator is the sum of the exact local energy projections. -/
theorem lagrangeSchwarz_def {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) :
    M.lagrangeSchwarz k S = ∑ j, (M.localLagrangeGradientSpace k (S j)).starProjection := (rfl)

/-- Applying the additive Schwarz operator amounts to adding the local energy projections. -/
@[simp]
theorem lagrangeSchwarz_apply {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :
    M.lagrangeSchwarz k S g = ∑ j, (M.localLagrangeGradientSpace k (S j)).starProjection g := by
  rw [lagrangeSchwarz_def, sum_apply]

/-- On gradients, the additive Schwarz operator is the gradient of the sum of the exact local
variational corrections. -/
theorem gradient_sum_eq_lagrangeSchwarz {ι : Type*} [Fintype ι]
    (S : ι → Set (Fin M.numCells)) {u : W1p volume M.domainOpens 2}
    {w : ι → W1p0 volume M.domainOpens 2}
    (hw : ∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j))
    (hsolve : ∀ j, ∀ v ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j),
      ⟪W1p.gradient (u - (w j : W1p volume M.domainOpens 2)),
        W1p.gradient (v : W1p volume M.domainOpens 2)⟫_ℝ = 0) :
    W1p.gradient (∑ j, (w j : W1p volume M.domainOpens 2)) =
      M.lagrangeSchwarz k S (W1p.gradient u) := by
  rw [map_sum, lagrangeSchwarz_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    (M.gradient_eq_localLagrangeGradientSpace_starProjection_iff (hw j)).mpr (hsolve j)

/-- The quadratic form of the additive Schwarz operator is the sum of the energies of the
local corrections. In particular it is nonnegative. -/
theorem inner_lagrangeSchwarz_self {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪M.lagrangeSchwarz k S g, g⟫_ℝ =
      ∑ j, ‖(M.localLagrangeGradientSpace k (S j)).starProjection g‖ ^ 2 := by
  rw [lagrangeSchwarz_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [RCLike.re_to_real, Submodule.starProjection_apply, Submodule.norm_coe] using
    (M.localLagrangeGradientSpace k (S j)).re_inner_starProjection_eq_normSq g

/-- **The overlap bound for the local corrections.** The sum of their energies is at most
`N` times the energy of the input vector field when each cell belongs to at most `N` subdomains. -/
theorem sum_norm_localLagrangeGradientSpace_starProjection_sq_le {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ j, ‖(M.localLagrangeGradientSpace k (S j)).starProjection g‖ ^ 2 ≤ N * ‖g‖ ^ 2 := by
  set P := fun j ↦ (M.localLagrangeGradientSpace k (S j)).starProjection
  set q := ∑ j, ‖P j g‖ ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner : ⟪∑ j, P j g, g⟫_ℝ = q := by
    simpa only [lagrangeSchwarz_apply, P, q] using M.inner_lagrangeSchwarz_self (k := k) S g
  have hsum := M.norm_sum_sq_le_of_mem_localLagrangeGradientSpace hN
    (fun j ↦ (M.localLagrangeGradientSpace k (S j)).starProjection_apply_mem g)
  have hcs : q ≤ ‖∑ j, P j g‖ * ‖g‖ := hinner ▸ real_inner_le_norm _ _
  have hsq := pow_le_pow_left₀ hq hcs 2
  have hmul := mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖g‖)
  rw [mul_pow] at hsq
  rcases hq.eq_or_lt with hq0 | hqpos
  · rw [← hq0]
    positivity
  · apply (mul_le_mul_iff_right₀ hqpos).mp
    dsimp only [P, q] at *
    nlinarith only [hsq, hmul]

/-- **The norm bound for the additive local Schwarz operator.** In gradient coordinates the
sum of the exact local solvers has operator norm at most the maximum cell overlap. -/
theorem norm_lagrangeSchwarz_le {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) :
    ‖M.lagrangeSchwarz k S‖ ≤ N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg N) fun g ↦ ?_
  have h₁ := M.norm_sum_sq_le_of_mem_localLagrangeGradientSpace hN
    (fun j ↦ (M.localLagrangeGradientSpace k (S j)).starProjection_apply_mem g)
  have h₂ := M.sum_norm_localLagrangeGradientSpace_starProjection_sq_le (k := k) hN g
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) N)
  simp only [lagrangeSchwarz_apply]
  nlinarith [norm_nonneg (∑ j, (M.localLagrangeGradientSpace k (S j)).starProjection g),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (norm_nonneg g)]

/-- **The upper spectral bound for exact local Schwarz solvers.** The spectrum in gradient
coordinates lies in `[0, N]` if each cell belongs to at most `N` local subdomains. -/
theorem spectrum_lagrangeSchwarz_subset {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) :
    spectrum ℝ (M.lagrangeSchwarz k S) ⊆ Icc 0 (N : ℝ) := by
  intro μ hμ
  constructor
  · exact ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner _
      (fun g ↦ by
        simp only [zero_mul, RCLike.re_to_real, M.inner_lagrangeSchwarz_self]
        exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hμ
  · exact (le_abs_self μ).trans ((spectrum.norm_le_norm_of_mem hμ).trans
      (M.norm_lagrangeSchwarz_le (k := k) hN))

/-- **The two-level upper norm bound.** Adding an exact coarse energy projection to the local
Schwarz operator raises its overlap bound by at most one. Here `U` is the coarse gradient space. -/
theorem norm_starProjection_add_lagrangeSchwarz_le
    {ι : Type*} [Fintype ι] {S : ι → Set (Fin M.numCells)} {N : ℕ}
    (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N)
    (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
    [U.HasOrthogonalProjection] :
    ‖U.starProjection + M.lagrangeSchwarz k S‖ ≤ (N : ℝ) + 1 := by
  exact (norm_add_le _ _).trans ((add_le_add U.starProjection_norm_le
    (M.norm_lagrangeSchwarz_le (k := k) hN)).trans_eq (add_comm _ _))

/-- **The two-level upper spectral bound.** With an exact coarse solve, the spectrum of the
additive Schwarz operator in gradient coordinates is contained in `[0, N + 1]`. -/
theorem spectrum_starProjection_add_lagrangeSchwarz_subset
    {ι : Type*} [Fintype ι] {S : ι → Set (Fin M.numCells)} {N : ℕ}
    (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N)
    (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
    [U.HasOrthogonalProjection] :
    spectrum ℝ (U.starProjection + M.lagrangeSchwarz k S) ⊆
      Icc 0 ((N : ℝ) + 1) := by
  intro μ hμ
  constructor
  · exact ContinuousLinearMap.spectrum_subset_le_re_of_le_re_inner _
      (fun g ↦ by
        simp only [zero_mul, add_apply, inner_add_left, RCLike.re_to_real,
          M.inner_lagrangeSchwarz_self]
        exact add_nonneg (U.re_inner_starProjection_nonneg g)
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) hμ
  · exact (le_abs_self μ).trans ((spectrum.norm_le_norm_of_mem hμ).trans
      (M.norm_starProjection_add_lagrangeSchwarz_le
        (k := k) hN U))

end TauCeti.SimplicialMesh
