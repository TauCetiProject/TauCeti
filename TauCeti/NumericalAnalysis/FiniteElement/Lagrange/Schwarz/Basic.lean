/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.OverlappingDecomposition
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.AbstractSchwarz
public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.ProjectionSum
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Projection

import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy

/-!
# Exact local Schwarz corrections for Lagrange elements

For the Poisson energy, taking the weak gradient identifies a local finite element space with a
finite-dimensional subspace of `L²(Ω; ℝᵈ)`. Orthogonal projection onto this subspace is the exact
local Schwarz correction in energy coordinates. This file constructs that subspace and identifies
the sum of local variational corrections with the additive Schwarz operator. The local solves
are expressed using `TauCeti.PDE.IsPivotProjection` for the weak gradient map. The operator is an
instance of the abstract `TauCeti.schwarzOp` construction; its bounds specialize the general
projection-sum estimates.

If each mesh cell belongs to at most `N` local subdomains, the sum of the local energy projections
has norm at most `N` and spectrum in `[0, N]`. Adding an exact coarse energy projection gives the
bounds `N + 1` and `[0, N + 1]`. These are the upper spectral estimates for the overlapping
additive Schwarz method. They require neither shape regularity nor a stable decomposition;
the latter is needed for a positive lower spectral bound.

The same construction for a whole finite element space, of the same or of a coarser mesh, is
`TauCeti.SimplicialMesh.lagrangeGradientSpace`; it supplies the coarse spaces of two-level methods.

The operators act on the ambient space of square-integrable vector fields. For any input field
their action is exactly the gradient of the sum of the corresponding local variational solves.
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

/-- The weak gradients of the Lagrange functions of degree `k` in `W^{1,2}_0(Ω)`, viewed as a
subspace of the square-integrable vector fields on `Ω`: the finite element space with the Poisson
energy as inner product. The open set `Ω` is a separate argument, so that the spaces of two meshes
of the same domain are subspaces of one Hilbert space. -/
def lagrangeGradientSpace (k : ℕ) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  (M.lagrangeSubmoduleW1p0 k Ω 2).map
    (W1p.gradient.toLinearMap.comp (W1p0 volume Ω 2).subtype)

/-- The gradient space is the image of the zero-boundary Lagrange space. -/
theorem lagrangeGradientSpace_def (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    M.lagrangeGradientSpace k Ω = (M.lagrangeSubmoduleW1p0 k Ω 2).map
      (W1p.gradient.toLinearMap.comp (W1p0 volume Ω 2).subtype) := (rfl)

/-- A vector field lies in the gradient space exactly when it is the gradient of a zero-boundary
finite element function. -/
@[simp]
theorem mem_lagrangeGradientSpace_iff {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} :
    g ∈ M.lagrangeGradientSpace k Ω ↔
      ∃ u ∈ M.lagrangeSubmoduleW1p0 k Ω 2, W1p.gradient u = g := by
  simp [lagrangeGradientSpace, Submodule.mem_map]

/-- An inclusion of Lagrange spaces, possibly of different meshes and degrees, gives an inclusion of
their gradient spaces. -/
theorem lagrangeGradientSpace_le_of_lagrangeSpace_le {M' : SimplicialMesh d} {l : ℕ}
    (h : M.lagrangeSpace k ≤ M'.lagrangeSpace l)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    M.lagrangeGradientSpace k Ω ≤ M'.lagrangeGradientSpace l Ω :=
  Submodule.map_mono (M.lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le h)

/-- The gradient spaces are finite-dimensional, so their orthogonal projections exist. -/
instance finiteDimensional_lagrangeGradientSpace
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    FiniteDimensional ℝ (M.lagrangeGradientSpace k Ω) := by
  unfold lagrangeGradientSpace
  infer_instance

/-- A variational solve in the zero-boundary Lagrange space has gradient equal to the energy
projection of its data. For a coarse mesh this is the exact coarse solve. -/
theorem isPivotProjection_lagrangeSubmoduleW1p0_iff
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {w : W1p0 volume Ω 2} :
    PDE.IsPivotProjection (W1p.gradient.toLinearMap.comp (W1p0 volume Ω 2).subtype)
      (M.lagrangeSubmoduleW1p0 k Ω 2) g w ↔
      w ∈ M.lagrangeSubmoduleW1p0 k Ω 2 ∧
        W1p.gradient w = (M.lagrangeGradientSpace k Ω).starProjection g := by
  simp only [lagrangeGradientSpace_def]
  exact PDE.isPivotProjection_iff

/-- The weak gradients of the local Lagrange functions supported on the cells in `S`, viewed
as a subspace of the square-integrable vector fields on the mesh domain. -/
def localLagrangeGradientSpace (k : ℕ) (S : Set (Fin M.numCells)) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :=
  (M.localLagrangeSubmoduleW1p0 k 2 S).map
    (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)

/-- The local gradient space is the image of the local zero-boundary Lagrange space. -/
theorem localLagrangeGradientSpace_def (S : Set (Fin M.numCells)) :
    M.localLagrangeGradientSpace k S = (M.localLagrangeSubmoduleW1p0 k 2 S).map
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype) := (rfl)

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

/-- Enlarging the set of allowed mesh cells enlarges its local gradient space. -/
theorem localLagrangeGradientSpace_mono : Monotone (M.localLagrangeGradientSpace k) :=
  fun _ _ h ↦ Submodule.map_mono (M.localLagrangeSubmoduleW1p0_mono h)

/-- The local gradient space of the subdomain of all cells is the gradient space of the mesh. -/
@[simp]
theorem localLagrangeGradientSpace_univ :
    M.localLagrangeGradientSpace k univ = M.lagrangeGradientSpace k M.domainOpens := by
  rw [localLagrangeGradientSpace_def, lagrangeGradientSpace_def, localLagrangeSubmoduleW1p0_univ]

/-- The local gradient spaces lie in the gradient space of the mesh. -/
theorem localLagrangeGradientSpace_le (S : Set (Fin M.numCells)) :
    M.localLagrangeGradientSpace k S ≤ M.lagrangeGradientSpace k M.domainOpens :=
  Submodule.map_mono (M.localLagrangeSubmoduleW1p0_le S)

/-- The local gradient spaces are finite-dimensional, so their orthogonal projections exist. -/
instance finiteDimensional_localLagrangeGradientSpace (S : Set (Fin M.numCells)) :
    FiniteDimensional ℝ (M.localLagrangeGradientSpace k S) := by
  unfold localLagrangeGradientSpace
  infer_instance

/-- A local variational solve has gradient equal to the local energy projection of its data. -/
theorem isPivotProjection_localLagrangeSubmoduleW1p0_iff {S : Set (Fin M.numCells)}
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {w : W1p0 volume M.domainOpens 2} :
    PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M.localLagrangeSubmoduleW1p0 k 2 S) g w ↔
      w ∈ M.localLagrangeSubmoduleW1p0 k 2 S ∧
        W1p.gradient w = (M.localLagrangeGradientSpace k S).starProjection g := by
  simp only [localLagrangeGradientSpace_def]
  exact PDE.isPivotProjection_iff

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
def lagrangeAdditiveSchwarz (k : ℕ) {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) :
    Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ j, schwarzOp (fun j ↦ (M.localLagrangeGradientSpace k (S j)).subtypeL) j

/-- The concrete operator is the abstract additive Schwarz operator for the local inclusions. -/
theorem lagrangeAdditiveSchwarz_def {ι : Type*} [Fintype ι]
    (S : ι → Set (Fin M.numCells)) :
    M.lagrangeAdditiveSchwarz k S =
      ∑ j, schwarzOp (fun j ↦ (M.localLagrangeGradientSpace k (S j)).subtypeL) j := (rfl)

/-- The additive Schwarz operator is the sum of the exact local energy projections. -/
theorem lagrangeAdditiveSchwarz_eq_sum_starProjection {ι : Type*} [Fintype ι]
    (S : ι → Set (Fin M.numCells)) :
    M.lagrangeAdditiveSchwarz k S = ∑ j, (M.localLagrangeGradientSpace k (S j)).starProjection := by
  simp only [lagrangeAdditiveSchwarz_def, schwarzOp_subtypeL]

/-- Applying the additive Schwarz operator amounts to adding the local energy projections. -/
@[simp]
theorem lagrangeAdditiveSchwarz_apply {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :
    M.lagrangeAdditiveSchwarz k S g =
      ∑ j, (M.localLagrangeGradientSpace k (S j)).starProjection g := by
  rw [lagrangeAdditiveSchwarz_eq_sum_starProjection, sum_apply]

/-- Every additive correction belongs to the full fine gradient space. -/
theorem lagrangeAdditiveSchwarz_apply_mem {ι : Type*} [Fintype ι]
    (S : ι → Set (Fin M.numCells))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :
    M.lagrangeAdditiveSchwarz k S g ∈ M.lagrangeGradientSpace k M.domainOpens := by
  rw [lagrangeAdditiveSchwarz_apply]
  exact Submodule.sum_mem _ fun j _ ↦ M.localLagrangeGradientSpace_le _
    ((M.localLagrangeGradientSpace k (S j)).starProjection_apply_mem g)

/-- The additive Schwarz operator is positive, and therefore self-adjoint. -/
theorem isPositive_lagrangeAdditiveSchwarz {ι : Type*} [Fintype ι]
    (S : ι → Set (Fin M.numCells)) : (M.lagrangeAdditiveSchwarz k S).IsPositive := by
  rw [lagrangeAdditiveSchwarz_eq_sum_starProjection]
  exact ContinuousLinearMap.isPositive_sum Finset.univ fun j _ ↦
    (Submodule.isSymmetricProjection_starProjection _).isPositive

/-- For any square-integrable vector field, the additive Schwarz operator is the gradient of
the sum of its exact local variational corrections. -/
theorem gradient_sum_eq_lagrangeAdditiveSchwarz {ι : Type*} [Fintype ι]
    (S : ι → Set (Fin M.numCells))
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {w : ι → W1p0 volume M.domainOpens 2}
    (hw : ∀ j, PDE.IsPivotProjection
      (W1p.gradient.toLinearMap.comp (W1p0 volume M.domainOpens 2).subtype)
      (M.localLagrangeSubmoduleW1p0 k 2 (S j)) g (w j)) :
    W1p.gradient (∑ j, (w j : W1p volume M.domainOpens 2)) =
      M.lagrangeAdditiveSchwarz k S g := by
  rw [map_sum, lagrangeAdditiveSchwarz_apply]
  exact Finset.sum_congr rfl fun j _ ↦
    (M.isPivotProjection_localLagrangeSubmoduleW1p0_iff.mp (hw j)).2

/-- The quadratic form of the additive Schwarz operator is the sum of the energies of the
local corrections. In particular it is nonnegative. -/
theorem inner_lagrangeAdditiveSchwarz_apply_self {ι : Type*} [Fintype ι]
    (S : ι → Set (Fin M.numCells))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪M.lagrangeAdditiveSchwarz k S g, g⟫_ℝ =
      ∑ j, ‖(M.localLagrangeGradientSpace k (S j)).starProjection g‖ ^ 2 := by
  rw [lagrangeAdditiveSchwarz_def]
  simpa only [Submodule.adjoint_subtypeL, Submodule.starProjection_apply, Submodule.norm_coe]
    using inner_sum_schwarzOp_apply_self
      (fun j ↦ (M.localLagrangeGradientSpace k (S j)).subtypeL) g

/-- **The overlap bound for the local corrections.** The sum of their energies is at most
`N` times the energy of the input vector field when each cell belongs to at most `N` subdomains. -/
theorem sum_norm_localLagrangeGradientSpace_starProjection_sq_le {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ j, ‖(M.localLagrangeGradientSpace k (S j)).starProjection g‖ ^ 2 ≤ N * ‖g‖ ^ 2 := by
  exact sum_norm_starProjection_sq_le (Nat.cast_nonneg N)
    (fun _ hg ↦ M.norm_sum_sq_le_of_mem_localLagrangeGradientSpace hN hg) g

/-- **The norm bound for the additive local Schwarz operator.** In gradient coordinates the
sum of the exact local solvers has operator norm at most the maximum cell overlap. -/
theorem norm_lagrangeAdditiveSchwarz_le {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) :
    ‖M.lagrangeAdditiveSchwarz k S‖ ≤ N := by
  rw [lagrangeAdditiveSchwarz_eq_sum_starProjection]
  exact norm_sum_starProjection_le (Nat.cast_nonneg N)
    (fun _ hg ↦ M.norm_sum_sq_le_of_mem_localLagrangeGradientSpace hN hg)

/-- **The upper spectral bound for exact local Schwarz solvers.** The spectrum in gradient
coordinates lies in `[0, N]` if each cell belongs to at most `N` local subdomains. -/
theorem spectrum_lagrangeAdditiveSchwarz_subset {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) :
    spectrum ℝ (M.lagrangeAdditiveSchwarz k S) ⊆ Icc 0 (N : ℝ) := by
  rw [lagrangeAdditiveSchwarz_eq_sum_starProjection]
  exact spectrum_sum_starProjection_subset (Nat.cast_nonneg N)
    (fun _ hg ↦ M.norm_sum_sq_le_of_mem_localLagrangeGradientSpace hN hg)

/-- **The two-level upper norm bound.** Adding an exact coarse energy projection to the local
Schwarz operator raises its overlap bound by at most one. Here `U` is the coarse gradient space. -/
theorem norm_starProjection_add_lagrangeAdditiveSchwarz_le
    {ι : Type*} [Fintype ι] {S : ι → Set (Fin M.numCells)} {N : ℕ}
    (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N)
    (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
    [U.HasOrthogonalProjection] :
    ‖U.starProjection + M.lagrangeAdditiveSchwarz k S‖ ≤ (N : ℝ) + 1 := by
  rw [lagrangeAdditiveSchwarz_eq_sum_starProjection]
  exact norm_starProjection_add_sum_starProjection_le (Nat.cast_nonneg N)
    (fun _ hg ↦ M.norm_sum_sq_le_of_mem_localLagrangeGradientSpace hN hg) U

/-- **The two-level upper spectral bound.** With an exact coarse solve, the spectrum of the
additive Schwarz operator in gradient coordinates is contained in `[0, N + 1]`. -/
theorem spectrum_starProjection_add_lagrangeAdditiveSchwarz_subset
    {ι : Type*} [Fintype ι] {S : ι → Set (Fin M.numCells)} {N : ℕ}
    (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N)
    (U : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))))
    [U.HasOrthogonalProjection] :
    spectrum ℝ (U.starProjection + M.lagrangeAdditiveSchwarz k S) ⊆
      Icc 0 ((N : ℝ) + 1) := by
  rw [lagrangeAdditiveSchwarz_eq_sum_starProjection]
  exact spectrum_starProjection_add_sum_starProjection_subset (Nat.cast_nonneg N)
    (fun _ hg ↦ M.norm_sum_sq_le_of_mem_localLagrangeGradientSpace hN hg) U

end TauCeti.SimplicialMesh
