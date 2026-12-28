/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic

/-!
# Invariant vectors of the dual comodule

Let `H` be a Hopf algebra over `R` and let `M` be a finite projective `H`-comodule. This file
describes the invariant vectors of the dual comodule of `M`, and shows that the dual of a comodule
with trivial coaction has trivial coaction.

## Main results

* `TauCeti.Comodule.mem_fixedSubcomodule_dual_iff`: the invariant functionals, in terms of matrix
  coefficients.
* `TauCeti.Comodule.fixedSubcomodule_dual_eq_top`: the dual of a trivial coaction is trivial.
* `TauCeti.Comodule.fixedSubcomodule_corestrict_dual_eq_top`: the version for the restriction along
  a morphism of bialgebras.
-/

public section

universe u v w

namespace TauCeti.Comodule

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

attribute [local instance] dual

/-- **Invariant functionals.** A functional `φ` is an invariant vector of the dual comodule exactly
when the antipode sends each matrix coefficient `c(φ, m)` to the scalar `φ m`. -/
theorem mem_fixedSubcomodule_dual_iff {φ : Module.Dual R M} :
    φ ∈ fixedSubcomodule R H (Module.Dual R M) ↔
      ∀ m, HopfAlgebra.antipode R (matrixCoefficient (C := H) φ m) = φ m • (1 : H) := by
  rw [mem_fixedSubcomodule, dual_coact, ← (dualTensorHom_bijective (R := R)).1.eq_iff,
    LinearMap.ext_iff]
  simp only [dualTensorHom_dualCoact_apply, dualTensorHom_apply]

/-- The dual of a comodule with trivial coaction has trivial coaction. -/
theorem fixedSubcomodule_dual_eq_top (h : fixedSubcomodule R H M = ⊤) :
    fixedSubcomodule R H (Module.Dual R M) = ⊤ := by
  refine Subcomodule.ext fun φ ↦ iff_of_true (mem_fixedSubcomodule_dual_iff.mpr fun m ↦ ?_)
    (Subcomodule.mem_top φ)
  rw [matrixCoefficient_def, fixedSubcomodule_eq_top_iff.mp h m]
  simp

/-- If a comodule has trivial coaction after corestriction along a morphism of bialgebras, then so
does its dual. -/
theorem fixedSubcomodule_corestrict_dual_eq_top {K : Type*} [Semiring K] [HopfAlgebra R K]
    (f : H →ₐc[R] K)
    (h : letI := Corestrict (M := M) f.toCoalgHom; fixedSubcomodule R K M = ⊤) :
    letI := Corestrict (M := Module.Dual R M) f.toCoalgHom
    fixedSubcomodule R K (Module.Dual R M) = ⊤ := by
  rw [corestrict_dual]
  let _ := Corestrict (M := M) f.toCoalgHom
  exact fixedSubcomodule_dual_eq_top h

end TauCeti.Comodule
