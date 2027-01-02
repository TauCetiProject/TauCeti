/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Green.Examples.Disk.Basic
public import TauCeti.Analysis.Green.Comparison.Boundary.Components
import TauCeti.Geometry.Manifold.Orientation.Sum
import TauCeti.Topology.Path.Map

/-!
# Two genuine components in the manifold boundary comparison

The disjoint union of two actual disk-boundary manifolds has two disjoint positive closed
parametrizations. Their area-form integrals add to `2π` through the finite-family comparison.
-/

public section
noncomputable section

open Set Metric MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti.Green

attribute [local instance] finrank_real_complex_fact'

local notation "D" => closedBall (0 : ℂ) 1
local notation "B" => ModelWithCorners.boundary (I := (𝓡∂ (1 + 1))) D
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

local instance : IsManifold (𝓡 1) ω B := isManifold_boundary (n := 1) D

/-- The disjoint union of two disk boundaries, each with its actual outward-first orientation. -/
def twoDiskBoundaryOrientation : Manifold.Orientation (𝓡 1) (B ⊕ B) (Fin 1) :=
  (boundaryOrientation (Manifold.Orientation.closedBall (n := 2) Complex.basisOneI.orientation)).sum
    (boundaryOrientation (Manifold.Orientation.closedBall (n := 2) Complex.basisOneI.orientation))

private def componentInclusion (i : Bool) : B → B ⊕ B :=
  if i then Sum.inr else Sum.inl

private theorem continuous_componentInclusion (i : Bool) : Continuous (componentInclusion i) := by
  cases i
  · exact continuous_inl
  · exact continuous_inr

/-- At either summand, the chosen orientation is the disk's actual induced boundary
orientation. The disjoint-union charts identify the corresponding tangent model spaces. -/
theorem orientationAt_twoDiskBoundaryOrientation (x : B ⊕ B) :
    twoDiskBoundaryOrientation.orientationAt x =
      -- Both summands use this same tangent model; only their base points differ.
      (show Orientation ℝ E₁ (Fin 1) from
        (boundaryOrientation (Manifold.Orientation.closedBall (n := 2)
          Complex.basisOneI.orientation)).orientationAt (Sum.elim id id x)) := by
  cases x with
  | inl x => exact Manifold.Orientation.orientationAt_sum_inl _ _ x
  | inr x => exact Manifold.Orientation.orientationAt_sum_inr _ _ x

/-- The loop once around the boundary of the disk indexed by `i`. -/
private def componentLoop (i : Bool) :=
  unitDiskBoundaryLoop.map (continuous_componentInclusion i)

private theorem extend_componentLoop (i : Bool) :
    (componentLoop i).extend = componentInclusion i ∘ unitDiskBoundaryLoop.extend :=
  funext (Path.extend_map _ _)

/-- The images of the open interval `(0, 1)` under the two loops cover the two boundary circles,
except for the base point of each loop. -/
private theorem iUnion_componentLoop_image :
    (⋃ i, (componentLoop i).extend '' Ioo (0 : ℝ) 1) = (range fun i ↦ componentInclusion i
      (sphereDiffeomorphBoundaryClosedBall (n := 1) (Circle.exp (-Real.pi))))ᶜ := by
  simp only [extend_componentLoop, image_comp, unitDiskBoundaryLoop_image]
  rw [← iSup_eq_iUnion, iSup_bool_eq, union_comm, Bool.range_eq, insert_eq]
  simpa [componentInclusion] using inl_compl_union_inr_compl
    (s := {sphereDiffeomorphBoundaryClosedBall (n := 1) (Circle.exp (-Real.pi))})
    (t := {sphereDiffeomorphBoundaryClosedBall (n := 1) (Circle.exp (-Real.pi))})

/-- The inclusion of either component preserves the orientation. -/
private theorem isOrientationPreservingAt_componentInclusion (i : Bool) (x : B) :
    Manifold.Orientation.IsOrientationPreservingAt
      (boundaryOrientation (Manifold.Orientation.closedBall (n := 2) Complex.basisOneI.orientation))
      twoDiskBoundaryOrientation (componentInclusion i) x := by
  cases i
  · exact Manifold.Orientation.isOrientationPreservingAt_inl _ _ x
  · exact Manifold.Orientation.isOrientationPreservingAt_inr _ _ x

/-- The two loops run in the positive direction, for the orientation of the two boundaries. -/
private theorem exists_componentLoop_positive_tangentEquiv (i : Bool) (z : E₁) :
    ∃ e : E₁ ≃L[ℝ] TangentSpace (𝓡 1) ((componentLoop i).extend (z 0)),
      ∀ _ : z 0 ∈ Ioo (0 : ℝ) 1,
      HasMFDerivAt (𝓡 1) (𝓡 1) (fun w : E₁ ↦ (componentLoop i).extend (w 0)) z
        (e.toContinuousLinearMap.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap) ∧
      Orientation.map (Fin 1) e.toLinearEquiv
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation =
        twoDiskBoundaryOrientation.orientationAt ((componentLoop i).extend (z 0)) := by
  rw [extend_componentLoop]
  by_cases hz : z 0 ∈ Ioo (0 : ℝ) 1
  · obtain ⟨e, hd, ho⟩ := exists_unitDiskBoundaryLoop_positive_tangentEquiv
      (Manifold.Orientation.closedBall (n := 2) Complex.basisOneI.orientation)
      (Manifold.Orientation.map_orientationAt_closedBall (n := 2)
        Complex.basisOneI.orientation) z hz
    have hi := isOrientationPreservingAt_componentInclusion i (unitDiskBoundaryLoop.extend (z 0))
    obtain ⟨e', he', ho'⟩ := hi.exists_map_eq_orientationAt_iff e.toLinearEquiv
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation
    refine ⟨e.trans e', fun _ ↦ ⟨?_, ho'.1 ho⟩⟩
    have h := (mdifferentiableAt_of_isInvertible_mfderiv hi.isInvertible_mfderiv).hasMFDerivAt
    rw [← he'] at h
    have hcomp := HasMFDerivAt.comp z h hd
    -- The two sides differ in the bracketing of a composite of three linear maps.
    exact hcomp
  · exact ⟨(tangentSpaceCastModel (𝓡 1) _).symm, fun h ↦ (hz h).elim⟩

/-- The boundary points of the closed unit disk lie on the unit circle. -/
private theorem coe_mem_sphere (x : B) : (x.val.val : ℂ) ∈ sphere (0 : ℂ) 1 := by
  simpa only [boundary_closedBall, mem_preimage] using x.property

/-- The canonical integral over two actual disk-boundary components is the sum of their
counterclockwise curve integrals. Their planar maps agree, so the sum is twice either integral. The
coefficients need only be continuous on an open set which contains the unit circle. -/
theorem integralTopForm_twoDiskBoundaries (P Q : ℂ → ℝ) {U : Set ℂ} (hU : IsOpen U)
    (hUs : sphere (0 : ℂ) 1 ⊆ U) (hP : ContinuousOn P U) (hQ : ContinuousOn Q U) :
    let f : B ⊕ B → ℂ := Sum.elim (fun x : B ↦ x.val.val) (fun x : B ↦ x.val.val)
    IntegrableTopForm (mpullback (𝓡 1) 𝓘(ℝ, ℂ) f (manifoldOneForm P Q)) ∧
      CurveIntegrable (oneForm P Q)
        (unitDiskBoundaryLoop.map (continuous_subtypeVal.comp continuous_subtypeVal)) ∧
      integralTopForm twoDiskBoundaryOrientation
        (mpullback (𝓡 1) 𝓘(ℝ, ℂ) f (manifoldOneForm P Q)) =
        2 * curveIntegral (oneForm P Q)
          (unitDiskBoundaryLoop.map (continuous_subtypeVal.comp continuous_subtypeVal)) := by
  classical
  let f : B ⊕ B → ℂ := Sum.elim (fun x : B ↦ x.val.val) (fun x : B ↦ x.val.val)
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 f := by
    have h := (contMDiff_subtypeVal_closedBall (n := 2) (k := 1)).comp
      (isSmoothEmbedding_subtypeVal_boundary (n := 1) (k := 1) D).contMDiff
    exact h.sumElim h
  have hrange : range f ⊆ U := by
    rintro _ ⟨x | x, rfl⟩ <;> exact hUs (coe_mem_sphere x)
  have hdisj : Pairwise (fun i j : Bool ↦ Disjoint
      ((componentLoop i).extend '' Ioo (0 : ℝ) 1) ((componentLoop j).extend '' Ioo (0 : ℝ) 1)) := by
    intro i j hij
    simp only [extend_componentLoop, image_comp]
    cases i <;> cases j <;> try contradiction
    · exact disjoint_image_inl_image_inr
    · exact disjoint_image_inl_image_inr.symm
  have hinj (i : Bool) : InjOn (componentLoop i).extend (Ioo (0 : ℝ) 1) := by
    rw [extend_componentLoop]
    cases i
    · exact Sum.inl_injective.comp_injOn unitDiskBoundaryLoop_injOn
    · exact Sum.inr_injective.comp_injOn unitDiskBoundaryLoop_injOn
  choose e he using exists_componentLoop_positive_tangentEquiv
  have hr := integralTopForm_mpullback_eq_sum_curveIntegral
    twoDiskBoundaryOrientation _ _ componentLoop
    f hf P Q U hU hrange hP hQ
    _ (finite_range _) iUnion_componentLoop_image hdisj hinj e
    (fun i z hz ↦ (he i z hz).1) (fun i z hz ↦ (he i z hz).2)
  -- The planar image of either loop is the loop around the disk, seen in the plane.
  have hpath (i : Bool) (θ : ℂ → ℂ →L[ℝ] ℝ) :
      (CurveIntegrable θ ((componentLoop i).map hf.continuous) ↔ CurveIntegrable θ
        (unitDiskBoundaryLoop.map (continuous_subtypeVal.comp continuous_subtypeVal))) ∧
      curveIntegral θ ((componentLoop i).map hf.continuous) = curveIntegral θ
        (unitDiskBoundaryLoop.map (continuous_subtypeVal.comp continuous_subtypeVal)) := by
    have hcongr {g g' : B → ℂ} (h : g = g') (hg : Continuous g) (hg' : Continuous g') :
        (CurveIntegrable θ (unitDiskBoundaryLoop.map hg) ↔
          CurveIntegrable θ (unitDiskBoundaryLoop.map hg')) ∧
        curveIntegral θ (unitDiskBoundaryLoop.map hg) =
          curveIntegral θ (unitDiskBoundaryLoop.map hg') := by
      subst h
      exact ⟨Iff.rfl, rfl⟩
    rw [componentLoop, Path.map_map]
    refine hcongr ?_ _ _
    cases i
    · exact Sum.elim_comp_inl _ _
    · exact Sum.elim_comp_inr _ _
  exact ⟨hr.1, (hpath false _).1.1 (hr.2.1 false), by
    rw [hr.2.2, Fintype.sum_bool, (hpath true _).2, (hpath false _).2, two_mul]⟩

/-- Each genuine boundary component contributes `π`, so the two-component canonical integral
of the area form is nonzero and equals `2π`. -/
theorem integralTopForm_twoDiskBoundaries_area :
    integralTopForm twoDiskBoundaryOrientation
      (mpullback (𝓡 1) 𝓘(ℝ, ℂ)
        (Sum.elim (fun x : B ↦ x.val.val) (fun x : B ↦ x.val.val))
        (manifoldOneForm Examples.areaP Examples.areaQ)) = 2 * Real.pi := by
  rw [(integralTopForm_twoDiskBoundaries Examples.areaP Examples.areaQ isOpen_univ (subset_univ _)
    (Examples.contDiff_areaP (n := 1)).continuous.continuousOn
    (Examples.contDiff_areaQ (n := 1)).continuous.continuousOn).2.2,
    curveIntegral_unitDisk_area]

end TauCeti.Green
