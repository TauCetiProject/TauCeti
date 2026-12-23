/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.Geometry.Lie.Discrete
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus

/-!
# Checks: complex conjugation and the preservation clause of Hamiltonian torus data

Hamiltonian torus data (`TauCeti.SmoothTwoForm.HamiltonianTorusData`) for an action of a
commutative Lie group `G` on `(M, σ)` with moment map `μ` ask for three things: every `μ_ξ` is a
smooth function with Hamiltonian vector field the fundamental field `ξ_M`, `μ` is invariant, and
every element of `G` preserves `σ`. This file checks that the last clause does not follow from the
other two when `G` is disconnected.

The Galois group `Gal(ℂ/ℝ) = ℂ ≃ₐ[ℝ] ℂ` has two elements, the identity and complex conjugation
`conj(x + i y) = x - i y` (`TauCeti.zpowers_conjAe_eq_top`), so it is commutative
(`IsCyclic.commGroup`), and its Krull topology is discrete. With the constant charts over the zero
space it is a Lie group of dimension zero (`TauCeti.lieGroup_of_discreteTopology`), acting smoothly
on `ℂ` (`TauCeti.Examples.ComplexConjugation.contMDiffSMul`). Its Lie algebra is zero
(`TauCeti.subsingleton_groupLieAlgebra_of_discreteTopology`), so every map
`μ : ℂ → 𝔤*` (there is only `μ = 0`) is a coadjoint-equivariant moment map
(`TauCeti.Examples.ComplexConjugation.isEquivariantMomentMap`): the moment equation and the
invariance hold. But conjugation reverses the standard area form `σ = dx ∧ dy` of `ℂ`
(`TauCeti.stdComplexSymplecticForm`): it pulls `σ` back to `-σ`
(`TauCeti.Examples.ComplexConjugation.mpullback_conjAe_smul`). So the action carries no
Hamiltonian torus data (`TauCeti.Examples.ComplexConjugation.not_hamiltonianTorusData`).

The group `Gal(ℂ/ℝ)` is disconnected. For a connected group acting on a manifold with a closed form
`σ`, the moment equation makes every fundamental vector field symplectic, and the flows of these
fields generate the action, so the preservation clause then follows from the moment equation.

## References

* Ana Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §22 (Hamiltonian actions).
-/

public section

noncomputable section

open Complex
open scoped Manifold ContDiff

namespace TauCeti.Examples.ComplexConjugation

attribute [local instance] ChartedSpace.ofDiscreteTopology lieGroup_of_discreteTopology

-- `Gal(ℂ/ℝ)` is cyclic, since `ℂ` is a quadratic extension of `ℝ`
-- (`Algebra.IsQuadraticExtension.isCyclic`), hence commutative.
attribute [local instance] IsCyclic.commGroup

/-- `Gal(ℂ/ℝ)` acts on `ℂ` by `ℝ`-linear maps, which are smooth. -/
theorem contMDiffConstSMul : ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ (ℂ ≃ₐ[ℝ] ℂ) ℂ :=
  ⟨fun g ↦ (LinearMap.toContinuousLinearMap g.toLinearMap).contMDiff⟩

attribute [local instance] contMDiffConstSMul

/-- **`Gal(ℂ/ℝ)` acts smoothly on `ℂ`**, as a discrete group whose elements act by smooth maps,
for the constant charts of `Gal(ℂ/ℝ)` over the zero space `Fin 0 → ℝ`. -/
theorem contMDiffSMul : ContMDiffSMul 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℂ) ∞ (ℂ ≃ₐ[ℝ] ℂ) ℂ :=
  contMDiffSMul_of_discreteTopology

attribute [local instance] contMDiffSMul

attribute [local instance] subsingleton_groupLieAlgebra_of_discreteTopology

/-- **The moment equation and the invariance hold.** Since the Lie algebra of `Gal(ℂ/ℝ)` is zero,
every `μ : ℂ → 𝔤*` is a coadjoint-equivariant moment map of its action on `(ℂ, dx ∧ dy)`. -/
theorem isEquivariantMomentMap
    (μ : ℂ → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Fin 0 → ℝ) (ℂ ≃ₐ[ℝ] ℂ))) :
    stdComplexSymplecticForm.constSmooth.IsEquivariantMomentMap μ :=
  SmoothTwoForm.isEquivariantMomentMap_of_subsingleton μ

/-- **Complex conjugation reverses the area form.** Conjugation, acting as the nontrivial element
of `Gal(ℂ/ℝ)`, pulls the standard area form `dx ∧ dy` of `ℂ` back to `-dx ∧ dy`. -/
theorem mpullback_conjAe_smul :
    SmoothForm.mpullback (fun z : ℂ ↦ conjAe • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, Fin 0 → ℝ)) conjAe)
        stdComplexSymplecticForm.constSmooth =
      -stdComplexSymplecticForm.constSmooth := by
  -- Conjugation acts as the continuous linear map `conjCLE`, which reverses `σ`.
  have hf : (fun z : ℂ ↦ conjAe • z) = ⇑(conjCLE : ℂ →L[ℝ] ℂ) :=
    funext fun z ↦ by simp [AlgEquiv.smul_def]
  simp only [hf]
  exact (stdComplexSymplecticForm.mpullback_constSmooth_eq_smul conjCLE (c := -1)
    fun v w ↦ by simp [stdComplexSymplecticForm_apply]; ring).trans
      (neg_one_smul ℝ stdComplexSymplecticForm.constSmooth)

/-- **Conjugation does not preserve the area form** `dx ∧ dy` of `ℂ`. -/
theorem mpullback_conjAe_smul_ne :
    SmoothForm.mpullback (fun z : ℂ ↦ conjAe • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, Fin 0 → ℝ)) conjAe)
        stdComplexSymplecticForm.constSmooth ≠
      stdComplexSymplecticForm.constSmooth := by
  rw [mpullback_conjAe_smul]
  intro h
  -- Evaluate both sides on the tangent vectors `1` and `i` at the origin, where `σ(1, i) = 1`.
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)
  have h₁ := congrArg (fun σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ ↦ σ.eval₂ 0 (e.symm 1) (e.symm I)) h
  simp only [e, SmoothBundleForm.eval₂_neg, SymplecticForm.fromTangentSpace_constSmooth_apply,
    ContinuousLinearEquiv.apply_symm_apply, stdComplexSymplecticForm_apply] at h₁
  norm_num at h₁

/-- **Preservation of the form does not follow from the other clauses.** The action of the
zero-dimensional commutative Lie group `Gal(ℂ/ℝ)` on `(ℂ, dx ∧ dy)` by conjugation carries no
Hamiltonian torus data, for any `μ`, although every `μ` is a coadjoint-equivariant moment map
(`TauCeti.Examples.ComplexConjugation.isEquivariantMomentMap`). -/
theorem not_hamiltonianTorusData
    (μ : ℂ → Module.Dual ℝ (GroupLieAlgebra 𝓘(ℝ, Fin 0 → ℝ) (ℂ ≃ₐ[ℝ] ℂ))) :
    ¬stdComplexSymplecticForm.constSmooth.HamiltonianTorusData μ := by
  rw [SmoothTwoForm.hamiltonianTorusData_iff_of_subsingleton]
  exact fun h ↦ mpullback_conjAe_smul_ne (h conjAe)

end TauCeti.Examples.ComplexConjugation
