/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic

/-!
# Local factoriality of regular toric schemes

When `Φ` is a regular finite fan and `R` is a unique factorization domain, every affine chart
coordinate ring `R[P_σ]` is a mixed polynomial–Laurent ring over `R`, hence factorial
(`TauCeti.Toric.IsRegularCone.uniqueFactorizationMonoid_affineChartRing`). Since every point of
the toric scheme `X_{Φ,R}` lies in some affine chart and stalks of open subschemes agree with
localizations of chart coordinate rings, every local ring of `X_{Φ,R}` is a unique factorization
domain (`TauCeti.Toric.Fan.IsRegular.uniqueFactorizationMonoid_stalk`).

## Main declarations

* `TauCeti.Toric.Fan.IsRegular.uniqueFactorizationMonoid_stalk`: on a regular fan over a unique
  factorization domain, every stalk of `X_{Φ,R}` is a unique factorization domain.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§2.1 and 3.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Proposition 4.2.5.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} {Φ : Fan i}

/-- On a regular fan over a unique factorization domain, every stalk of `X_{Φ,R}` is a unique
factorization domain. -/
theorem IsRegular.uniqueFactorizationMonoid_stalk (hreg : Φ.IsRegular)
    [UniqueFactorizationMonoid R] (x : Φ.finiteFanScheme R) :
    UniqueFactorizationMonoid ((Φ.finiteFanScheme R).presheaf.stalk x) := by
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
  have : UniqueFactorizationMonoid (affineChartRing R Φ.lattice σ.val) :=
    (isRegular_iff.1 hreg σ.val σ.property).uniqueFactorizationMonoid_affineChartRing R Φ.lattice
  exact (asIso ((Φ.affineChartι R σ).stalkMap y)).symm.commRingCatIsoToRingEquiv.toMulEquiv
    |>.uniqueFactorizationMonoid inferInstance

end TauCeti.Toric.Fan
