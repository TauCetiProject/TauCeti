/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Intrinsic.Chart
public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic
public import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Bordered
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Analytic realizations of the intrinsic weak equation

For the canonical source structures of Riemann surfaces and bordered Riemann surfaces, the
intrinsic weak pseudoholomorphic equation is exactly the existing analytic-chart predicate.

## Main results

* `TauCeti.isWeakPseudoholomorphicOnGroupoid_iff_isWeakPseudoholomorphicOn`: the interior case.
* `TauCeti.isWeakPseudoholomorphicOnGroupoid_iff_isWeakPseudoholomorphicOnBordered`: the
  bordered case.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix B.
-/

public section

open Complex Filter Function Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

variable {X E H M : Type*} [TopologicalSpace X] [LindelofSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [IsManifold I ∞ M] {ℓ : ℕ∞} {p : ENNReal} {u : X → M} {s : Set X}

section Interior

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  {J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℂ) X ℓ}
  {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofComplexManifold ℂ X).toContMDiff ℓ) J}

/-- On a Riemann surface with its canonical structure, the intrinsic and analytic weak
pseudoholomorphic predicates on an open set are equivalent. -/
theorem isWeakPseudoholomorphicOnGroupoid_iff_isWeakPseudoholomorphicOn (hs : IsOpen s) :
    IsWeakPseudoholomorphicOnGroupoid (contDiffGroupoid 1 𝓘(ℂ)) ν p u s ↔
      IsWeakPseudoholomorphicOn J ν p u s := by
  have hG : IsManifold.maximalAtlas 𝓘(ℂ) 1 X ⊆ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 X :=
    IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero 1 one_ne_zero
  rw [isWeakPseudoholomorphicOnGroupoid_iff_memWkpLocMapOnGroupoid_isWeakCauchyRiemannOn hs hG ?_,
    isWeakPseudoholomorphicOn_iff]
  · have hTerm (φ : OpenPartialHomeomorph X ℂ) (ψ : OpenPartialHomeomorph M E) :
        ν.chartTermExtend φ ψ = ν.chartTerm φ ψ := by
      funext z v
      exact ν.chartTermExtend_apply_eq_chartTerm_apply φ φ ψ (by simp)
        (EventuallyEq.of_eq (by simp)) v
    -- Identify the maximal atlases, the extended chart `φ.extend 𝓘(ℝ, ℂ)` with `φ`, the inverse
    -- model map with the identity, and `chartTermExtend` with `chartTerm`.
    simp only [IsManifold.maximalAtlas, OpenPartialHomeomorph.extend_modelWithCornersSelf,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm, modelWithCornersSelf_coe_symm,
      CompTriple.comp_eq, preimage_inter, hTerm, MemWkpLocMapOn]
  · intro φ hφ z hz
    have hz' : z ∈ φ.target := by simpa using interior_subset hz
    rw [φ.mfderivWithin_extend_symm_of_mem_interior hz]
    rw [OpenPartialHomeomorph.extend_modelWithCornersSelf,
      OpenPartialHomeomorph.coe_toPartialEquiv_symm]
    exact (mfderiv_symm_apply_I_of_mem_maximalAtlas hφ hz').trans
      (SmoothAlmostComplexStructure.toContMDiff_apply _ _ _ _).symm

end Interior

section Bordered

open ClosedUpperHalfPlane

variable [ChartedSpace ClosedUpperHalfPlane X] [HasGroupoid X borderedHolomorphicGroupoid]
  {J : ContMDiffAlmostComplexStructureFamily I M closedUpperHalfPlaneModel X ℓ}
  {ν : InhomogeneousTerm ((SmoothAlmostComplexStructure.ofBorderedHolomorphic X).toContMDiff ℓ) J}

/-- On a bordered Riemann surface with its canonical structure, the intrinsic and bordered
analytic weak predicates are equivalent. Their Sobolev bounds reach the boundary. -/
theorem isWeakPseudoholomorphicOnGroupoid_iff_isWeakPseudoholomorphicOnBordered (hs : IsOpen s) :
    IsWeakPseudoholomorphicOnGroupoid borderedHolomorphicGroupoid ν p u s ↔
      IsWeakPseudoholomorphicOnBordered J ν p u s := by
  have hG := borderedHolomorphicGroupoid_maximalAtlas_subset (M := X) (n := 1) (by simp)
  rw [isWeakPseudoholomorphicOnGroupoid_iff_memWkpLocMapOnGroupoid_isWeakCauchyRiemannOn hs hG ?_,
    isWeakPseudoholomorphicOnBordered_iff]
  intro φ hφ z hz
  have hz' := interior_subset hz
  have hzim : 0 < z.im := interior_subset_setOf_im_pos φ.extend_target_subset_range hz
  rw [φ.mfderivWithin_extend_symm_of_mem_interior hz]
  -- Read the inverse extended chart as `φ.symm ∘ IX.symm` and the structure through `toContMDiff`.
  simpa only [OpenPartialHomeomorph.extend_coe_symm, comp_apply,
    SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply, mul_one] using
    (SmoothAlmostComplexStructure.mfderiv_extend_symm_I_mul_of_mem_maximalAtlas hφ hz' hzim 1)

end Bordered

end TauCeti
