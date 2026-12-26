/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor

/-!
# The grading of the cohomology of a restricted DG module

Let `f : A → B` be a morphism of DG algebras over `R` and `M` a right DG `B`-module. Restriction of
scalars does not change the cohomology of `M`
(`TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv`). This file adds that the identification
`H(f^* M) ≃ H(M)` preserves degrees, so that it restricts to `H^p(f^* M) ≃ H^p(M)` for every `p`,
for the functor `TauCeti.DGRightModuleCat.restrictScalars` between the categories of DG modules. The
unbundled forms are in `TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Cohomology`.

## Main definitions

* `TauCeti.DGRightModuleCat.restrictScalarsCohomologyGradingEquiv`: `H^p(f^* M) ≃ H^p(M)`.

## Main results

* `TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv_mem_cohomologyGrading_iff`: a class of
  `f^* M` has degree `p` exactly when its image in `H(M)` does.

## References

* B. Keller, *Deriving DG categories*, Sections 2 and 6.
-/

public section

namespace TauCeti

namespace DGRightModuleCat

universe uR uA uB uM

variable {R : Type uR} [CommRing R] {A : Type uA} [Ring A] [Algebra R A] {B : Type uB} [Ring B]
  [Algebra R B] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule R B}
  [GradedAlgebra ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA}
  {hB : IsDGAlgebra ℬ dB} (f : DGAlgHom hA hB) (M : DGRightModuleCat.{uR, uB, uM} hB)

/-- **The identification `H(f^* M) ≃ H(M)` preserves degrees**, on the bundled restricted object: a
class of the restricted object has degree `p` exactly when its image does. This is
`TauCeti.IsDGRightModule.restrictScalarsCohomologyEquiv_mem_cohomologyGrading_iff`, stated for
`TauCeti.DGRightModuleCat.restrictScalars`, which is not exposed. -/
@[simp]
theorem restrictScalarsCohomologyEquiv_mem_cohomologyGrading_iff {p : ℤ}
    {x : ((restrictScalars f).obj M).isDGRightModule.Cohomology} :
    restrictScalarsCohomologyEquiv f M x ∈ M.isDGRightModule.cohomologyGrading p ↔
      x ∈ ((restrictScalars f).obj M).isDGRightModule.cohomologyGrading p := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨z, hz, hzx⟩ := M.isDGRightModule.mem_cohomologyGrading.1 hx
    -- The cycle `z` of `M`, read as a cycle of the restricted object.
    have hw : (restrictScalarsEquiv f M).symm (z : M) ∈
        ((restrictScalars f).obj M).isDGRightModule.cycles := by
      rw [IsDGRightModule.mem_cycles, restrictScalarsEquiv_symm_differential,
        M.isDGRightModule.mem_cycles.1 z.property, map_zero]
    refine ((restrictScalars f).obj M).isDGRightModule.mem_cohomologyGrading.2 ⟨⟨_, hw⟩, ?_, ?_⟩
    · rwa [mem_restrictScalars_obj_grading, LinearEquiv.apply_symm_apply]
    · refine (restrictScalarsCohomologyEquiv f M).injective (Eq.trans ?_ hzx)
      rw [restrictScalarsCohomologyEquiv_mk]
      congr 1
      exact Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  · obtain ⟨z, hz, rfl⟩ :=
      ((restrictScalars f).obj M).isDGRightModule.mem_cohomologyGrading.1 hx
    rw [restrictScalarsCohomologyEquiv_mk]
    exact M.isDGRightModule.quotientMk_mem_cohomologyGrading
      ((mem_restrictScalars_obj_grading f M p _).1 hz)

/-- **Restriction of scalars does not change module cohomology in a single degree**, on the bundled
restricted object: the identification `H(f^* M) ≃ H(M)` restricts to `H^p(f^* M) ≃ H^p(M)`. -/
noncomputable def restrictScalarsCohomologyGradingEquiv (p : ℤ) :
    ((restrictScalars f).obj M).isDGRightModule.cohomologyGrading p ≃ₗ[R]
      M.isDGRightModule.cohomologyGrading p :=
  (restrictScalarsCohomologyEquiv f M).ofSubmodules _ _ <| Submodule.ext fun x ↦ by
    rw [Submodule.mem_map_equiv, ← restrictScalarsCohomologyEquiv_mem_cohomologyGrading_iff,
      LinearEquiv.apply_symm_apply]

/-- The identification `H^p(f^* M) ≃ H^p(M)` is the restriction of `H(f^* M) ≃ H(M)`. -/
@[simp]
theorem coe_restrictScalarsCohomologyGradingEquiv_apply (p : ℤ)
    (x : ((restrictScalars f).obj M).isDGRightModule.cohomologyGrading p) :
    (restrictScalarsCohomologyGradingEquiv f M p x : M.isDGRightModule.Cohomology) =
      restrictScalarsCohomologyEquiv f M x :=
  (rfl)

end DGRightModuleCat

end TauCeti
