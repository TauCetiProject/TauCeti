/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Quadratic
public import TauCeti.Geometry.Symplectic.LinearReduction

import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# Quadratic Hamiltonians on a reduced space

Let `(V, ω)` be a finite-dimensional real symplectic vector space and `U` a coisotropic subspace,
so that `U^ω ⊆ U` and the reduced space `U ⧸ U^ω` carries the reduced symplectic form
(`TauCeti.SymplecticForm.reduction`). A quadratic form `Q` on `V` whose polar form vanishes on
`U^ω × U` descends to the quadratic form `[u] ↦ Q u` on the reduced space
(`TauCeti.SymplecticForm.reducedQuadraticForm`). This file compares the Hamiltonian endomorphisms
and Poisson brackets of such forms before and after reduction.

The Hamiltonian endomorphism `A_Q`, characterized by `ω (A_Q v) w = polar Q v w`, preserves both
`U` and `U^ω`: for `u ∈ U` and `w ∈ U^ω` the pairings `ω (A_Q u) w` and `ω (A_Q w) u` are values
of `polar Q` on `U^ω × U`, which vanish. So `A_Q` induces an endomorphism of `U ⧸ U^ω`, and this is
the Hamiltonian endomorphism of the reduced form for the reduced symplectic form
(`TauCeti.SymplecticForm.hamiltonianEnd_reducedQuadraticForm_mk`). Consequently the Poisson
bracket `{Q, R}(v) = ω (A_Q v) (A_R v)` of two such forms again descends, and reduction commutes
with the bracket: `{Q_red, R_red} = {Q, R}_red`
(`TauCeti.SymplecticForm.quadraticPoissonBracket_reducedQuadraticForm`). In particular forms that
Poisson-commute on `V` have Poisson-commuting reductions, and so their reduced Hamiltonian
endomorphisms commute
(`TauCeti.SymplecticForm.quadraticPoissonBracket_reducedQuadraticForm_eq_zero`).

These are the linear facts behind the transversal Hessians of an integrable system at a point of
positive rank: there `U` is the kernel of the differential of the momentum map, coisotropic because
the components Poisson-commute, and the Hessians of the critical components descend to `U ⧸ U^ω`.

## Main results

* `TauCeti.SymplecticForm.hamiltonianEnd_apply_mem_of_isCoisotropic`,
  `TauCeti.SymplecticForm.hamiltonianEnd_apply_mem_orthogonal`: `A_Q` preserves `U` and `U^ω`.
* `TauCeti.SymplecticForm.hamiltonianEnd_reducedQuadraticForm_mk`: the Hamiltonian endomorphism
  of the reduced form is `[u] ↦ [A_Q u]`.
* `TauCeti.SymplecticForm.polar_quadraticPoissonBracket_eq_zero_of_mem_orthogonal`: the Poisson
  bracket of two forms that descend again descends.
* `TauCeti.SymplecticForm.quadraticPoissonBracket_reducedQuadraticForm`: reduction commutes with
  the Poisson bracket.
* `TauCeti.SymplecticForm.quadraticPoissonBracket_reducedQuadraticForm_eq_zero`: reductions of
  Poisson-commuting forms Poisson-commute.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 6 (quadratic Hamiltonians and `sp(2n)`).
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Section 1.8 (the transversal quadratic forms at a
  singular point).
-/

public section

noncomputable section

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {U : Submodule ℝ V} {Q R : QuadraticForm ℝ V}

/-- For a coisotropic `U` and a quadratic form `Q` whose polar form vanishes on `U^ω × U`, the
Hamiltonian endomorphism `A_Q` maps `U` into itself: `ω (A_Q u) w = polar Q u w = 0` for every
`w ∈ U^ω`, so `A_Q u ∈ U^ω^ω = U`. -/
theorem hamiltonianEnd_apply_mem_of_isCoisotropic (hU : ω.IsCoisotropic U)
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0) {u : V}
    (hu : u ∈ U) : ω.hamiltonianEnd Q u ∈ U := by
  rw [← ω.orthogonal_orthogonal U, mem_orthogonal_iff']
  intro w hw
  rw [apply_hamiltonianEnd, QuadraticMap.polar_comm]
  exact hQ w ⟨isCoisotropic_iff_le.1 hU hw, hw⟩ u hu

/-- For a coisotropic `U` and a quadratic form `Q` whose polar form vanishes on `U^ω × U`, the
Hamiltonian endomorphism `A_Q` maps `U^ω` into itself, since it is skew-adjoint for `ω` and maps
`U` into itself. -/
theorem hamiltonianEnd_apply_mem_orthogonal (hU : ω.IsCoisotropic U)
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0) {w : V}
    (hw : w ∈ ω.orthogonal U) : ω.hamiltonianEnd Q w ∈ ω.orthogonal U :=
  ((LinearMap.mem_skewAdjointSubmodule _).1
    (ω.hamiltonianEnd_mem_skewAdjointLieSubalgebra Q)).apply_mem_orthogonal
      (fun _ hu ↦ ω.hamiltonianEnd_apply_mem_of_isCoisotropic hU hQ hu) hw

/-- **The Hamiltonian endomorphism of a reduced form.** For a coisotropic `U` and a quadratic form
`Q` whose polar form vanishes on `U^ω × U`, the Hamiltonian endomorphism of the reduced form on
`U ⧸ U^ω`, for the reduced symplectic form, is induced by `A_Q`: it sends `[u]` to `[A_Q u]`. -/
@[simp]
theorem hamiltonianEnd_reducedQuadraticForm_mk (hU : ω.IsCoisotropic U)
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0) (u : U) :
    (ω.reduction U).hamiltonianEnd (ω.reducedQuadraticForm U Q hQ) (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk
        ⟨ω.hamiltonianEnd Q u, ω.hamiltonianEnd_apply_mem_of_isCoisotropic hU hQ u.property⟩ := by
  refine (ω.reduction U).eq_of_forall_apply_eq fun y ↦ ?_
  induction y using Submodule.Quotient.induction_on with
  | H v =>
    rw [apply_hamiltonianEnd, polar_reducedQuadraticForm_mk, reduction_mk, apply_hamiltonianEnd]

/-- **The Poisson bracket of forms that descend again descends.** For a coisotropic `U` and
quadratic forms `Q` and `R` whose polar forms vanish on `U^ω × U`, so does the polar form of their
Poisson bracket `{Q, R}(v) = ω (A_Q v) (A_R v)`, because `A_Q` and `A_R` preserve `U` and
`U^ω`. -/
theorem polar_quadraticPoissonBracket_eq_zero_of_mem_orthogonal
    (hU : ω.IsCoisotropic U)
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0)
    (hR : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar R w u = 0) :
    ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U,
      QuadraticMap.polar (ω.quadraticPoissonBracket Q R) w u = 0 := by
  intro w hw u hu
  -- The cross terms `ω (A_Q w) (A_R u)` and `ω (A_Q u) (A_R w)` pair `U^ω` with `U`.
  have h₁ := mem_orthogonal_iff'.1 (ω.hamiltonianEnd_apply_mem_orthogonal hU hQ hw.2) _
    (ω.hamiltonianEnd_apply_mem_of_isCoisotropic hU hR hu)
  have h₂ := mem_orthogonal_iff.1 (ω.hamiltonianEnd_apply_mem_orthogonal hU hR hw.2) _
    (ω.hamiltonianEnd_apply_mem_of_isCoisotropic hU hQ hu)
  simp only [QuadraticMap.polar, quadraticPoissonBracket_apply, map_add, LinearMap.add_apply,
    h₁, h₂]
  ring

/-- **Reduction commutes with the Poisson bracket.** For a coisotropic `U` and quadratic forms `Q`
and `R` whose polar forms vanish on `U^ω × U`, the Poisson bracket of their reductions, for the
reduced symplectic form on `U ⧸ U^ω`, is the reduction of their Poisson bracket. -/
theorem quadraticPoissonBracket_reducedQuadraticForm (hU : ω.IsCoisotropic U)
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0)
    (hR : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar R w u = 0) :
    (ω.reduction U).quadraticPoissonBracket (ω.reducedQuadraticForm U Q hQ)
        (ω.reducedQuadraticForm U R hR) =
      ω.reducedQuadraticForm U (ω.quadraticPoissonBracket Q R)
        (ω.polar_quadraticPoissonBracket_eq_zero_of_mem_orthogonal hU hQ hR) := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    rw [quadraticPoissonBracket_apply, hamiltonianEnd_reducedQuadraticForm_mk ω hU,
      hamiltonianEnd_reducedQuadraticForm_mk ω hU, reduction_mk, reducedQuadraticForm_mk,
      quadraticPoissonBracket_apply]

/-- **Reductions of Poisson-commuting forms Poisson-commute.** For a coisotropic `U` and quadratic
forms `Q` and `R` whose polar forms vanish on `U^ω × U`, if `{Q, R} = 0` then the reductions of `Q`
and `R` to `U ⧸ U^ω` Poisson-commute, so their Hamiltonian endomorphisms commute
(`TauCeti.SymplecticForm.quadraticPoissonBracket_eq_zero_iff`). -/
theorem quadraticPoissonBracket_reducedQuadraticForm_eq_zero (hU : ω.IsCoisotropic U)
    (hQ : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar Q w u = 0)
    (hR : ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U, QuadraticMap.polar R w u = 0)
    (hQR : ω.quadraticPoissonBracket Q R = 0) :
    (ω.reduction U).quadraticPoissonBracket (ω.reducedQuadraticForm U Q hQ)
      (ω.reducedQuadraticForm U R hR) = 0 := by
  rw [quadraticPoissonBracket_reducedQuadraticForm ω hU]
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H u => rw [reducedQuadraticForm_mk, hQR, zero_apply, zero_apply]

end TauCeti.SymplecticForm
