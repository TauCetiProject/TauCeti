/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Semilinear maps over a smaller ring, on submodules over a larger ring

Let `S` be a ring over a ring `R`, let `M` be an `S`-module and let `N` be an `S`-submodule of `M`.
A map of `M` that is semilinear over `R` and maps `N` into itself restricts to `N` and induces a map
of `M ⧸ N`. Here `N` and `M ⧸ N` keep their `S`-module structures. More generally the map may go to
a module `M'` over other rings `R'` and `S'`, with a submodule `N'`.

## Main definitions

* `LinearMap.restrictOfTower`: the restriction `N → N'`.
* `LinearMap.mapQOfTower`: the induced map `M ⧸ N → M' ⧸ N'`.
-/

public section

open Submodule

namespace LinearMap

section Restrict

variable {R R' S S' M M' : Type*} [Semiring R] [Semiring R'] [Semiring S] [Semiring S'] [SMul R S]
  [SMul R' S'] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] [AddCommMonoid M']
  [Module R' M'] [Module S' M'] [IsScalarTower R' S' M'] {σ : R →+* R'} {N : Submodule S M}
  {N' : Submodule S' M'}

/-- The restriction to an `S`-submodule `N` and an `S'`-submodule `N'` of a map that is semilinear
over the smaller rings and maps `N` into `N'`. -/
def restrictOfTower (ψ : M →ₛₗ[σ] M') (h : ∀ x ∈ N, ψ x ∈ N') : N →ₛₗ[σ] N' :=
  ψ.restrict (p := N.restrictScalars R) (q := N'.restrictScalars R') h

/-- The restriction `LinearMap.restrictOfTower` has the values of the original map. -/
@[simp]
theorem coe_restrictOfTower_apply (ψ : M →ₛₗ[σ] M') (h : ∀ x ∈ N, ψ x ∈ N') (x : N) :
    (ψ.restrictOfTower h x : M') = ψ x :=
  coe_restrict_apply (p := N.restrictScalars R) (q := N'.restrictScalars R') h x

end Restrict

section Quotient

variable {R R' S S' M M' : Type*} [Ring R] [Ring R'] [Ring S] [Ring S'] [SMul R S] [SMul R' S']
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [AddCommGroup M'] [Module R' M']
  [Module S' M'] [IsScalarTower R' S' M'] {σ : R →+* R'} {N : Submodule S M} {N' : Submodule S' M'}

/-- The map from the quotient by an `S`-submodule `N` to the quotient by an `S'`-submodule `N'`
induced by a map that is semilinear over the smaller rings and maps `N` into `N'`. -/
def mapQOfTower (ψ : M →ₛₗ[σ] M') (h : ∀ x ∈ N, ψ x ∈ N') : (M ⧸ N) →ₛₗ[σ] M' ⧸ N' :=
  ((Submodule.Quotient.restrictScalarsEquiv R' N').toLinearMap.comp
    ((N.restrictScalars R).mapQ (N'.restrictScalars R') ψ
      fun x hx => mem_comap.2 (h x hx))).comp
      (Submodule.Quotient.restrictScalarsEquiv R N).symm.toLinearMap

/-- The induced map `LinearMap.mapQOfTower` sends the class of `x` to the class of `ψ x`. -/
@[simp]
theorem mapQOfTower_mk (ψ : M →ₛₗ[σ] M') (h : ∀ x ∈ N, ψ x ∈ N') (x : M) :
    ψ.mapQOfTower h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ψ x) := by
  simp [mapQOfTower]

end Quotient

end LinearMap
