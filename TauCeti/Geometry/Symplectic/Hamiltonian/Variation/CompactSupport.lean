/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod

/-!
# Hamiltonian vector fields of compactly supported families

Let `(V, ω)` be a finite-dimensional symplectic vector space and `K : P → V → ℝ` a family of
Hamiltonians with compact support in `(a, y)`, such as a smooth variation of compact support of the
Hamiltonian term of Floer data. Then the Hamiltonian vector fields `X_{K(a)}(y)` and their target
derivatives `dX_{K(a)}(y)` have compact support in `(a, y)`
(`TauCeti.SymplecticForm.hasCompactSupport_hamiltonianVectorField_uncurry`,
`TauCeti.SymplecticForm.hasCompactSupport_fderiv_hamiltonianVectorField_uncurry`). For a jointly
`C²` family the vector fields `X_{K(a)}` are differentiable
(`TauCeti.SymplecticForm.differentiable_hamiltonianVectorField_of_contDiff_uncurry`) and their
target derivatives are continuous in `(a, y)`
(`TauCeti.SymplecticForm.continuous_fderiv_hamiltonianVectorField_uncurry`). With compact support
they are then bounded uniformly in `(a, y)`
(`TauCeti.SymplecticForm.exists_bound_fderiv_hamiltonianVectorField`) and uniformly continuous in
`(a, y)`, so the maps `y ↦ dX_{K(a)}(y)` are uniformly equicontinuous over all parameters `a`
(`TauCeti.SymplecticForm.uniformEquicontinuous_fderiv_hamiltonianVectorField`). These are the
uniform controls on the coefficients of a quasilinear Floer section that a compactly supported
variation of the Hamiltonian term preserves.
-/

public section

open Function
open scoped NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Hamiltonian vector fields `X_{K(a)}(y)` of a family `K` of Hamiltonians with compact
support in `(a, y)` have compact support in `(a, y)`. -/
theorem hasCompactSupport_hamiltonianVectorField_uncurry {P : Type*} [TopologicalSpace P]
    (ω : SymplecticForm V) {K : P → V → ℝ} (hK : HasCompactSupport (uncurry K)) :
    HasCompactSupport fun w : P × V ↦ ω.hamiltonianVectorField (K w.1) w.2 := by
  have hd : HasCompactSupport fun w : P × V ↦ fderiv ℝ (K w.1) w.2 :=
    IsCompact.of_isClosed_subset hK (isClosed_tsupport _)
      (tsupport_fderiv_slice_right_subset (𝕜 := ℝ) K)
  simpa only [hamiltonianVectorField_def, comp_def] using
    hd.comp_left (g := fun v ↦ -ω.toBilinForm.toContinuousBilinearMap.inverse v) (by simp)

/-- The target derivatives `dX_{K(a)}(y)` of the Hamiltonian vector fields of a family `K` of
Hamiltonians with compact support in `(a, y)` have compact support in `(a, y)`. -/
theorem hasCompactSupport_fderiv_hamiltonianVectorField_uncurry {P : Type*} [TopologicalSpace P]
    (ω : SymplecticForm V) {K : P → V → ℝ} (hK : HasCompactSupport (uncurry K)) :
    HasCompactSupport fun w : P × V ↦ fderiv ℝ (ω.hamiltonianVectorField (K w.1)) w.2 :=
  IsCompact.of_isClosed_subset (ω.hasCompactSupport_hamiltonianVectorField_uncurry hK)
    (isClosed_tsupport _)
    (tsupport_fderiv_slice_right_subset (𝕜 := ℝ) fun a ↦ ω.hamiltonianVectorField (K a))

/-- The Hamiltonian vector fields `X_{K(a)}` of a jointly `C²` family `K` of Hamiltonians are
differentiable. -/
theorem differentiable_hamiltonianVectorField_of_contDiff_uncurry {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (ω : SymplecticForm V) {K : P → V → ℝ}
    (hK : ContDiff ℝ 2 (uncurry K)) (a : P) : Differentiable ℝ (ω.hamiltonianVectorField (K a)) :=
  ((ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (by norm_num [hK])).comp
    (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero

/-- The target derivatives `dX_{K(a)}(y)` of the Hamiltonian vector fields of a jointly `C²`
family `K` of Hamiltonians are continuous in `(a, y)`. -/
theorem continuous_fderiv_hamiltonianVectorField_uncurry {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ω : SymplecticForm V) {K : P → V → ℝ} (hK : ContDiff ℝ 2 (uncurry K)) :
    Continuous fun w : P × V ↦ fderiv ℝ (ω.hamiltonianVectorField (K w.1)) w.2 :=
  continuous_fderiv_slice_right (f := fun a ↦ ω.hamiltonianVectorField (K a))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (by norm_num [hK]))

/-- **A uniform bound for compactly supported families.** For a jointly `C²` family `K` of
Hamiltonians with compact support in `(a, y)`, the target derivatives `dX_{K(a)}(y)` of the
Hamiltonian vector fields are bounded uniformly in `(a, y)`. -/
theorem exists_bound_fderiv_hamiltonianVectorField {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ω : SymplecticForm V) {K : P → V → ℝ} (hK : ContDiff ℝ 2 (uncurry K))
    (hKc : HasCompactSupport (uncurry K)) :
    ∃ M : ℝ≥0, ∀ a y, ‖fderiv ℝ (ω.hamiltonianVectorField (K a)) y‖ ≤ M := by
  obtain ⟨M, hM⟩ := Continuous.bounded_above_of_compact_support
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hK)
    (ω.hasCompactSupport_fderiv_hamiltonianVectorField_uncurry hKc)
  exact ⟨M.toNNReal, fun a y ↦ (hM (a, y)).trans (Real.le_coe_toNNReal M)⟩

/-- **Uniform equicontinuity of compactly supported families.** For a jointly `C²` family `K` of
Hamiltonians with compact support in `(a, y)`, the target derivatives `y ↦ dX_{K(a)}(y)` of the
Hamiltonian vector fields are uniformly equicontinuous over all `a`. -/
theorem uniformEquicontinuous_fderiv_hamiltonianVectorField {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (ω : SymplecticForm V) {K : P → V → ℝ} (hK : ContDiff ℝ 2 (uncurry K))
    (hKc : HasCompactSupport (uncurry K)) :
    UniformEquicontinuous fun a y ↦ fderiv ℝ (ω.hamiltonianVectorField (K a)) y :=
  (HasCompactSupport.uniformContinuous_of_continuous
    (ω.hasCompactSupport_fderiv_hamiltonianVectorField_uncurry hKc)
    (ω.continuous_fderiv_hamiltonianVectorField_uncurry hK)).uniformEquicontinuous_curry

end TauCeti.SymplecticForm
