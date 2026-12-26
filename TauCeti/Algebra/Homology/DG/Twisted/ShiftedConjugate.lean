/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import TauCeti.Algebra.Homology.DG.Module.Right.Category
public import TauCeti.Algebra.Homology.DG.Twisted.Complex
public import TauCeti.CategoryTheory.Shift.Conjugate

/-!
# Shifted conjugates of maps of twisted complexes

Let `r : X₁ ⟶ X₀` be a map of twisted complexes which acts on the underlying families by a matrix,
`u ↦ (x ↦ e (Σ_z u z · ν z x))`, and let `D₁ : Y₁ ≅ X₁⟦d₁⟧` and `D₀ : Y₀ ≅ X₀⟦d₀⟧` be isomorphisms
of twisted complexes which, in degree `k`, relabel the generators and multiply by the signs
`(-1)^(d₁ k)` and `(-1)^(d₀ k)`, as chain-level Poincaré dualities do. This file computes the
shifted conjugate `CategoryTheory.Iso.shiftedConjugate D₁ D₀ r : Y₁ ⟶ Y₀⟦d₁ - d₀⟧` on the underlying
families: in degree `k` it is given by the relabelled matrix, times the sign
`(-1)^(d₁ k) (-1)^(d₀ (k + d₁ - d₀))`.

## Main results

* `TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_shiftedConjugate_f_apply`: the shifted
  conjugate on the underlying families.
-/

public section

open CategoryTheory

namespace TauCeti.TwistingCocycle

universe uR uA uB uM uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P P' Q Q' : Type uP} [Fintype P] [Fintype P'] [Fintype Q] [Fintype Q']
  {indP : P → ℤ} {indP' : P' → ℤ} {indQ : Q → ℤ} {indQ' : Q' → ℤ}
  {mP : TwistingCocycle 𝒜 dA P indP} {mP' : TwistingCocycle 𝒜 dA P' indP'}
  {mQ : TwistingCocycle ℬ dB Q indQ} {mQ' : TwistingCocycle ℬ dB Q' indQ'}
  {M : DGRightModuleCat.{uR, uB, uM} hB} {N : DGRightModuleCat.{uR, uA, uM} hA}

/-- **The shifted conjugate of a map of twisted complexes on the underlying families.** Suppose that
`r` acts on families by `u ↦ (x ↦ e (Σ_z u z · ν z x))`, that `D₁` relabels the generators along
`σ₁` and multiplies by `(-1)^(d₁ k)` in degree `k`, and that the inverse of `D₀` relabels them along
`σ₀` and multiplies by `(-1)^(d₀ k)`. Then the shifted conjugate of `r` by `D₁` and `D₀` sends a
family `u` of degree `k` to the family whose value at `x` is `e (Σ_z u (σ₁ z) · ν z (σ₀ x))`, times
the sign `(-1)^(d₁ k) (-1)^(d₀ (k + d₁ - d₀))`. -/
theorem twistedCochainComplexXEquiv_shiftedConjugate_f_apply {d₀ d₁ : ℤ}
    (D₁ : mQ'.twistedCochainComplex M.differential M.isDGRightModule ≅
      (mQ.twistedCochainComplex M.differential M.isDGRightModule)⟦d₁⟧)
    (D₀ : mP'.twistedCochainComplex N.differential N.isDGRightModule ≅
      (mP.twistedCochainComplex N.differential N.isDGRightModule)⟦d₀⟧)
    (r : mQ.twistedCochainComplex M.differential M.isDGRightModule ⟶
      mP.twistedCochainComplex N.differential N.isDGRightModule)
    (σ₁ : Q → Q') (σ₀ : P' → P) (ν : Q → P → B) (e : M →ₗ[R] N)
    (hD₁ : ∀ (k : ℤ) (u : (mQ'.twistedCochainComplex M.differential M.isDGRightModule).X k),
      (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting M.isDGRightModule (k + d₁)
        ((D₁.hom.f k).hom u) : Q → M) =
      (d₁ * k).negOnePow • ((twistedCochainComplexXEquiv mQ'.mem_graded mQ'.twisting
        M.isDGRightModule k u : Q' → M) ∘ σ₁))
    (hD₀ : ∀ (k : ℤ)
      (u : ((mP.twistedCochainComplex N.differential N.isDGRightModule)⟦d₀⟧).X k),
      (twistedCochainComplexXEquiv mP'.mem_graded mP'.twisting N.isDGRightModule k
        ((D₀.inv.f k).hom u) : P' → N) =
      (d₀ * k).negOnePow • ((twistedCochainComplexXEquiv mP.mem_graded mP.twisting
        N.isDGRightModule (k + d₀) u : P → N) ∘ σ₀))
    (hr : ∀ (k : ℤ) (u : (mQ.twistedCochainComplex M.differential M.isDGRightModule).X k),
      (twistedCochainComplexXEquiv mP.mem_graded mP.twisting N.isDGRightModule k
        ((r.f k).hom u) : P → N) =
      fun x ↦ e (∑ z, MulOpposite.op (ν z x) • (twistedCochainComplexXEquiv mQ.mem_graded
        mQ.twisting M.isDGRightModule k u : Q → M) z))
    (k : ℤ) (u : (mQ'.twistedCochainComplex M.differential M.isDGRightModule).X k) :
    (twistedCochainComplexXEquiv mP'.mem_graded mP'.twisting N.isDGRightModule (k + (d₁ - d₀))
      (((Iso.shiftedConjugate D₁ D₀ r).f k).hom u) : P' → N) =
      ((d₁ * k).negOnePow * (d₀ * (k + (d₁ - d₀))).negOnePow) • fun x ↦
        e (∑ z, MulOpposite.op (ν z (σ₀ x)) • (twistedCochainComplexXEquiv mQ'.mem_graded
          mQ'.twisting M.isDGRightModule k u : Q' → M) (σ₁ z)) := by
  rw [Iso.shiftedConjugate_def]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorAdd'_hom_app_f']
  rw [hD₀, twistedCochainComplexXEquiv_XIsoOfEq_hom_apply, hr]
  simp_rw [hD₁]
  funext x
  simp only [Function.comp_apply, Pi.smul_apply, Units.smul_def, mul_smul, smul_comm _
    (((d₁ * k).negOnePow : ℤˣ) : ℤ), ← Finset.smul_sum, map_zsmul]

end TauCeti.TwistingCocycle
