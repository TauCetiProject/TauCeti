/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.QuadraticAlgebra.Etale
public import TauCeti.RingTheory.LaurentSeries.ArtinSchreier
public import TauCeti.NumberTheory.LocalField.Norm.Quadratic
public import TauCeti.RingTheory.LaurentSeries.LocalField
/-! # An Artin–Schreier extension with a simple pole

Over the binary Laurent series field, `y² + y = X⁻¹` defines a quadratic extension.
The norm of `y` is `X⁻¹`. Lifting norms of `1 + X b y` gives all units of depth two. -/
public noncomputable section
open scoped LaurentSeries
namespace TauCeti.LaurentSeries
local notation "K" => (ZMod 2)⸨X⸩
local notation "t" => (unitX : Kˣ)
local instance : CharP K 2 := (expChar_prime_iff (R := K) Nat.prime_two).mp inferInstance
/-- The quadratic field defined by `y² + y = X⁻¹` over the binary Laurent series. -/
abbrev SimplePoleExtension := QuadraticAlgebra K (t : K)⁻¹ 1
/-- The simple pole extension is separable in characteristic two. -/
instance instIsSeparableSimplePoleExtension : Algebra.IsSeparable K SimplePoleExtension :=
  Algebra.FormallyUnramified.isSeparable _ _
/-- The norm of the Artin–Schreier generator is the inverse uniformizer. -/
theorem norm_omega_simplePoleExtension :
    Algebra.norm K (QuadraticAlgebra.omega : SimplePoleExtension) = (t : K)⁻¹ := by
  simp [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def, CharTwo.neg_eq]
/-- Every unit congruent to one modulo `X²` is a norm. -/
theorem unitFiltration_two_le_normGroup_simplePoleExtension :
    unitFiltration K 2 ≤ normGroup K SimplePoleExtension :=
  (isUniformizer_unitX (ZMod 2)).unitFiltration_two_le_normGroup_quadraticAlgebra_inv_one
end TauCeti.LaurentSeries
