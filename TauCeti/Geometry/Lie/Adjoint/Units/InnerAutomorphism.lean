/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Algebra.Lie.GeneralLinear.InnerAutomorphism
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The adjoint action of a real form of `GLₙ(ℂ)` is by inner automorphisms

Let `R` be a finite-dimensional real algebra with `ℂ ⊗ R ≅ Mₙ(ℂ)`, such as `Mₙ(ℝ)`, or `Mₘ(ℍ)` for
`n = 2m`. The complexified Lie algebra of the Lie group `Rˣ` is `𝔤𝔩ₙ(ℂ)`, on which `Rˣ` acts by
conjugation by invertible complex matrices. So `Rˣ` acts by elements of the group `Int 𝔤𝔩ₙ(ℂ)`
(`TauCeti.intLieAlgebra`), although it need not be connected and its elements need not act on the
real Lie algebra by inner automorphisms.

## Main results

* `TauCeti.Lie.exists_mem_intLieAlgebra_complexAd_units_eq_smul`: if `R` is a real form of `Mₙ(ℂ)`,
  then every element of `Rˣ` acts on the complexified Lie algebra by an inner automorphism.
-/

public section

open scoped ContDiff Manifold TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie

variable {n : Type*} [Fintype n]
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

/-- **The unit group of a real form of `Mₙ(ℂ)` acts by inner automorphisms of `𝔤𝔩ₙ(ℂ)`.** Let `R`
be a finite-dimensional real algebra with `ℂ ⊗ R ≅ Mₙ(ℂ)`, such as `Mₙ(ℝ)`, or `Mₘ(ℍ)` for
`n = 2m`. Then every element of the Lie group `Rˣ` acts on its complexified Lie algebra by an inner
automorphism. -/
theorem exists_mem_intLieAlgebra_complexAd_units_eq_smul
    [LieAlgebra ℚ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ)]
    (e : ℂ ⊗[ℝ] R ≃ₐ[ℂ] Matrix n n ℂ) (g : Rˣ) :
    ∃ φ ∈ intLieAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ),
      ∀ x, complexAd 𝓘(ℝ, R) Rˣ g x = φ • x := by
  classical
  have _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let i : R →ₐ[ℝ] Matrix n n ℂ :=
    (e.toAlgHom.restrictScalars ℝ).comp Algebra.TensorProduct.includeRight
  let u : GL n ℂ := Units.map i g
  let f : GroupLieAlgebra 𝓘(ℝ, R) Rˣ →ₗ⁅ℝ⁆ Matrix n n ℂ :=
    i.toLieHom.comp groupLieAlgebraUnitsLieEquiv.toLieHom
  have hf : IsBaseChange ℂ (f : GroupLieAlgebra 𝓘(ℝ, R) Rˣ →ₗ[ℝ] Matrix n n ℂ) :=
    .of_equiv ((groupLieAlgebraUnitsLieEquiv.toLinearEquiv.baseChange ℝ ℂ _ _).trans
      e.toLinearEquiv) fun X ↦ by simp [f, i]
  let E : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ ≃ₗ⁅ℂ⁆ Matrix n n ℂ := hf.lieEquiv
  have hfg (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
      f (tangentAd (I := 𝓘(ℝ, R)) g X) = u * f X * ((u⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    simp only [f, u, LieHom.comp_apply, LieEquiv.coe_toLieHom, AlgHom.coe_toLieHom,
      groupLieAlgebraUnitsLieEquiv_tangentAd, map_mul, Units.coe_map, Units.coe_map_inv,
      MonoidHom.coe_ofClass]
  have hE (x) : E (complexAd 𝓘(ℝ, R) Rˣ g x) = u * E x * ((u⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    induction x with
    | tmul c X =>
      rw [complexAd_tmul, hf.lieEquiv_tmul, hf.lieEquiv_tmul, hfg, mul_smul_comm, smul_mul_assoc]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add, add_mul]
  obtain ⟨φ, hφ, hφu⟩ := Matrix.GeneralLinearGroup.exists_mem_intLieAlgebra_smul_eq u
  rw [← E.map_intLieAlgebra] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  refine ⟨ψ, hψ, fun x ↦ E.toLinearEquiv.injective ?_⟩
  rw [LieEquiv.coe_toLinearEquiv, hE, ← hφu, MulEquiv.coe_toMonoidHom,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.ofLinearEquiv_smul, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, ← LieEquiv.coe_toLinearEquiv E, LinearEquiv.symm_apply_apply,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Units.smul_def, Module.End.smul_def]

end TauCeti.Lie
