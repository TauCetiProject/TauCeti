/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex -/

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.BoundaryIntersectionForm
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Interior
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
import TauCeti.Geometry.Manifold.Orientation.ClosedBall
import TauCeti.Geometry.Manifold.Orientation.Interior
import TauCeti.Geometry.Sphere.Connected

/-!
# The boundary intersection form of the closed four-ball

The empty marked basis gives the integral homology of the boundary using the native
closed-ball orientation and collar.
-/

open AlgebraicTopology CategoryTheory Limits Metric Module Set Topology TauCeti
open scoped Manifold

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev W := closedBall (0 : E) 1
private abbrev M := (𝓡∂ 4).interior W
private abbrev N := (𝓡∂ 4).boundary W
private abbrev i : M → W := Subtype.val
private abbrev f : N → W := Subtype.val
private abbrev L := ModuleCat.of ℤ (ULift.{0} ℤ)
private abbrev BW := TopPair.ofSubset ((range i)ᶜ : Set (TopCat.of W))

private instance : Fact (finrank ℝ E = 4) := ⟨by simp [E]⟩

private def o : HomologicalOrientation M E 4 :=
  Manifold.Orientation.toHomologicalOrientation (n := 3) (by simp [E])
    (Manifold.Orientation.closedBall (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation).interior

private theorem hi : IsOpenEmbedding i :=
  ((𝓡∂ 4).isOpen_interior_of_finiteDimensional W).isOpenEmbedding_subtypeVal

private theorem hif : range i = (range f)ᶜ :=
  (𝓡∂ 4).range_subtypeVal_interior (M := W)

private theorem hf : IsCollared f := isCollared_subtypeVal_boundary_of_compactSpace

private theorem hW (k : ℕ) (hk : k ≠ 0) :
    IsZero (singularHomologyModule ℤ (ULift.{0} ℤ) W k) := by
  have : ContractibleSpace W := contractibleSpace_closedBall zero_le_one
  exact isZero_singularHomologyFunctor_of_contractibleSpace L (TopCat.of W) hk

private def b : Basis (Fin 0) ℤ (singularHomologyModule ℤ (ULift.{0} ℤ) W 2) := by
  have := ModuleCat.isZero_iff_subsingleton.mp (hW 2 (by decide))
  exact Basis.empty _

private abbrev boundaryHomology (n : ℕ) : ModuleCat ℤ :=
  TauCeti.HomologicalOrientation.pairSubspaceHomology BW n

/-- The integral homology of the boundary of the closed unit four-ball, computed from
its empty marked intersection matrix. -/
public theorem TauCeti.closedFourBall_boundary_integralHomologySphere :
    let W := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
    let i : (𝓡∂ 4).interior W → W := Subtype.val
    let h := HomologicalOrientation.pairSubspaceHomology
      (TopPair.ofSubset ((range i)ᶜ : Set (TopCat.of W)))
    Nonempty (h 0 ≃ₗ[ℤ] ℤ) ∧ Nonempty (h 3 ≃ₗ[ℤ] ℤ) ∧
      ∀ k : ℕ, k ≠ 0 → k ≠ 3 → IsZero (h k) := by
  change Nonempty (boundaryHomology 0 ≃ₗ[ℤ] ℤ) ∧ Nonempty (boundaryHomology 3 ≃ₗ[ℤ] ℤ) ∧
    ∀ k : ℕ, k ≠ 0 → k ≠ 3 → IsZero (boundaryHomology k)
  have : Fact (finrank ℝ E = 3 + 1) := ⟨by simp [E]⟩
  have : PathConnectedSpace (sphere (0 : E) 1) :=
    pathConnectedSpace_sphere_of_finrank_eq (n := 2) (by simp [E]) 0 zero_le_one
  have : ConnectedSpace N :=
    (sphereDiffeomorphBoundaryClosedBall (E := E) (n := 3)).toHomeomorph.connectedSpace_iff.mp
      inferInstance
  have hQ : IsUnit (o.boundaryIntersectionMatrix (by simp [E]) hi hif hf b).det := by simp
  exact o.boundary_integralHomologySphere (by simp [E]) hi hif hf
    (F := EuclideanSpace ℝ (Fin 3)) (by simp) b (hW 1 (by decide)) hQ

example (x y : singularHomologyModule ℤ (ULift.{0} ℤ) W 2) :
    o.boundaryIntersectionForm (by simp [E]) hi hif hf x y = 0 := by
  have := ModuleCat.isZero_iff_subsingleton.mp (hW 2 (by decide))
  rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
