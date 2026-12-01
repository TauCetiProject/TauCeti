/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Symplectic
public import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
public import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# Path connectedness of the real symplectic group

The real symplectic group is path connected, including in dimension zero. The positive polar
factor contracts through symplectic matrices, joining each matrix to its orthogonal polar factor.
The intersection of the symplectic and orthogonal groups is the realification of the complex
unitary group, which is path connected. Concatenating these paths joins every symplectic matrix
to the identity.

We provide path connectedness both for the native matrix submonoid `Matrix.symplecticGroup`
and for the subgroup `TauCeti.GLSymplectic` of the general linear group, as well as for its
`Fin (n + n)` version `TauCeti.GLSymplecticFin`.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition,
  Oxford University Press, 2017, Section 2.2.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The real symplectic matrices form a path connected set, including in dimension zero. -/
theorem isPathConnected_symplecticGroup :
    IsPathConnected (symplecticGroup n ℝ : Set (Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by
  let f : unitaryGroup n ℂ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun U ↦ (U : Matrix n n ℂ).realify
  have hf : Continuous f :=
    isClosedEmbedding_realify.continuous.comp continuous_subtypeVal
  have hrange : Set.range f =
      ((symplecticGroup n ℝ ⊓ orthogonalGroup (n ⊕ n) ℝ :
        Submonoid (Matrix (n ⊕ n) (n ⊕ n) ℝ)) : Set _) := by
    simp only [symplecticGroup_inf_orthogonalGroup, Submonoid.coe_map, Set.image_eq_range,
      realifyAlgHom_apply, f]
    rfl
  have hconn := isPathConnected_range hf
  rw [hrange] at hconn
  refine ⟨1, (symplecticGroup n ℝ).one_mem, fun {A} hA ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det A).2 (SymplecticGroup.symplectic_det hA)
  have hU : (u.polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈
      (symplecticGroup n ℝ ⊓ orthogonalGroup (n ⊕ n) ℝ :
        Submonoid (Matrix (n ⊕ n) (n ⊕ n) ℝ)) :=
    ⟨SymplecticGroup.polarUnitary_mem hA, u.polarUnitary.property⟩
  exact ((hconn.joinedIn 1 (Submonoid.one_mem _) _ hU).mono
    (fun _ h ↦ h.1)).trans (SymplecticGroup.joinedIn_polarUnitary hA).symm

end Matrix

namespace SymplecticGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The native real matrix symplectic group is path connected, including in dimension zero. -/
instance instPathConnectedSpace : PathConnectedSpace (Matrix.symplecticGroup n ℝ) :=
  isPathConnected_iff_pathConnectedSpace.mp (Matrix.isPathConnected_symplecticGroup n)

end SymplecticGroup

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real symplectic subgroup of the general linear group is path connected. -/
instance instPathConnectedSpaceGLSymplectic : PathConnectedSpace (GLSymplectic n ℝ) :=
  (GLSymplectic.symplecticGroupContinuousMulEquiv n ℝ).surjective.pathConnectedSpace
    (GLSymplectic.symplecticGroupContinuousMulEquiv n ℝ).continuous

/-- The real symplectic group `Sp(2n, ℝ)` on `Fin (n + n)` is path connected. -/
instance instPathConnectedSpaceGLSymplecticFin (m : ℕ) :
    PathConnectedSpace (GLSymplecticFin m ℝ) := by
  rw [GLSymplecticFin_eq_map_reindexGL]
  refine Subgroup.pathConnectedSpace_map _ _ ?_
  rw [MonoidHom.coe_ofClass, ← Matrix.GeneralLinearGroup.coe_reindexContinuousMulEquiv]
  exact (Matrix.GeneralLinearGroup.reindexContinuousMulEquiv ℝ _).continuous

end TauCeti
