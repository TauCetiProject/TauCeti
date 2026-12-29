/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.LieGroup

/-!
# Tests for the complex Lie group of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ` with exponential map `exp : T₀A → A(ℂ)` and period
lattice `Λ ⊆ T₀A`.

* On the orbit space of translation by the periods, the biholomorphism to `A(ℂ)` sends the class of
  `v` to the exponential of the tangent vector `v`, and the class of `2v` to the square of that
  point.
* A homothety `v ↦ c v` of `T₀A` descends to a holomorphic endomorphism of `A(ℂ)` exactly when
  `c Λ ⊆ Λ`. This is the criterion that excludes `c = √2` for the lattice `ℤ + iℤ`.
* The linear map of the trivial homomorphism `A(ℂ) → B(ℂ)` is zero.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.SchemePointTopology
open scoped TauCeti.PointTopology

namespace TauCeti.Examples.AbelianScheme

variable (A B : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of ℂ)))

/-- The class of `v` goes to the exponential of the tangent vector `v`. -/
example (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    A.periodLatticeOrbitRelQuotientDiffeomorph
        (Quotient.mk (AddAction.orbitRel A.periodLattice _) v) =
      (A.tangentExp (AbelianScheme.toAbelianVarietyTangentSpaceEquiv
          A.isUniformization_uniformization v)).toMul := by
  simp

/-- Doubling on the orbit space is squaring on `A(ℂ)`. -/
example (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    A.periodLatticeOrbitRelQuotientDiffeomorph
        (Quotient.mk (AddAction.orbitRel A.periodLattice _) ((2 : ℤ) • v)) =
      A.periodLatticeOrbitRelQuotientDiffeomorph
        (Quotient.mk (AddAction.orbitRel A.periodLattice _) v) ^ (2 : ℤ) := by
  simp only [AbelianScheme.periodLatticeOrbitRelQuotientDiffeomorph_mk, map_zsmul, toMul_zsmul]

/-- Multiplication by `c` on the tangent space descends to a holomorphic endomorphism of `A(ℂ)`
exactly when it preserves the periods. -/
example (c : ℂ) :
    (∃ γ : AbelianScheme.AnalyticHom A A, ∀ v, γ (A.tangentExp v).toMul =
      (A.tangentExp (c • v)).toMul) ↔
      ∀ v ∈ A.tangentPeriodLattice, c • v ∈ A.tangentPeriodLattice := by
  refine ⟨fun ⟨γ, hγ⟩ v hv ↦ ?_, fun h ↦ ⟨AbelianScheme.analyticHomEquiv.symm
    ⟨c • LinearMap.id, h⟩, fun v ↦ ?_⟩⟩
  · rw [AbelianScheme.mem_tangentPeriodLattice_iff] at hv ⊢
    have h := hγ v
    rw [hv, toMul_zero, map_one] at h
    exact Additive.toMul.injective h.symm
  · rw [AbelianScheme.analyticHomEquiv_symm_apply_tangentExp, LinearMap.smul_apply,
      LinearMap.id_apply]

/-- The trivial homomorphism has linear map zero. -/
example : (AbelianScheme.analyticHomEquiv (1 : AbelianScheme.AnalyticHom A B)).val = 0 :=
  (AbelianScheme.eq_analyticHomEquiv _ fun v ↦ by simp).symm

end TauCeti.Examples.AbelianScheme
