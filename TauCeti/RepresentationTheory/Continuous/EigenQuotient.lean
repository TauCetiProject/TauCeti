/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.EigenQuotient
public import TauCeti.RepresentationTheory.Continuous.Spanned

/-!
# Continuity of eigenquotients

Continuity of a representation `ρ` of a monoid `Γ` with a topology on a `K`-module `V` is here
that of its matrix coefficients: `g ↦ f (ρ g x)` is continuous for every `K`-linear form `f`. For
a finite projective `V` carrying its module topology over a topological semiring `K`,
`TauCeti.ContinuousRep.ofMatrixCoeff` turns this into joint continuity of the action.

Let `K` and `L` be semirings with `L` a `K`-module. Suppose that addition on `L` is continuous,
that every map `a ↦ a • b` from `K` to `L` is continuous, and that the `K`- and `L`-actions on the
eigenquotient's module commute. If every `V i` is finite projective over `K` with continuous
matrix coefficients, then for every eigenquotient `r` (`TauCeti.IsEigenQuotient`) the maps
`g ↦ l (r g y)`, with `l` any `K`-linear map to `L`, are continuous, as for any representation
spanned by an equivariant family (`TauCeti.continuous_matrixCoeff_of_span_eq_top`).

## Main results

* `TauCeti.IsEigenQuotient.continuous_matrixCoeff`: under these conditions, the matrix
  coefficients of an eigenquotient of finite projective representations with continuous matrix
  coefficients are continuous.
-/

public section

namespace TauCeti

variable {K L Γ ι S : Type*} {V : ι → Type*} [Semiring K] [Semiring L] [Module K L]
  [Monoid Γ] [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
  [TopologicalSpace Γ] [TopologicalSpace K] [TopologicalSpace L] [ContinuousAdd L]
  [∀ i, Module.Projective K (V i)] [∀ i, Module.Finite K (V i)]
  {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)} {θ : S → L}
  {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
  [SMulCommClass K L Q] {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q}

/-- **Continuity of eigenquotients.** Suppose that addition on `L` is continuous, that every map
`a ↦ a • b` from `K` to `L` is continuous, and that the `K`- and `L`-actions on `Q` commute. If
every `V i` is finite projective over `K` and every matrix coefficient `g ↦ f (ρ i g x)` is
continuous, then `g ↦ l (r g y)` is continuous for an eigenquotient `r` and every `K`-linear
`l : Q → L`. -/
theorem IsEigenQuotient.continuous_matrixCoeff (hsmul : ∀ b : L, Continuous fun a : K => a • b)
    (h : IsEigenQuotient ρ T θ r F)
    (hρ : ∀ i (f : Module.Dual K (V i)) (x : V i), Continuous fun g => f (ρ i g x))
    (l : Q →ₗ[K] L) (y : Q) : Continuous fun g => l (r g y) :=
  continuous_matrixCoeff_of_span_eq_top hsmul h.map_apply h.span_eq_top hρ l y

end TauCeti
