/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Norm.Subgroup
public import TauCeti.RingTheory.Norm.Character
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# The norm character of `K[√a]` is the Hilbert symbol

The quadratic algebra `R[√a] = QuadraticAlgebra R a 0` is free of rank two over `R`, and its
algebra norm `Algebra.norm R` is the elementary norm `x² - a y²`
(`Algebra.norm_quadraticAlgebra_apply`). So the norm group of `R[√a]`, in the sense of
`TauCeti.normCharacter`, is the quadratic norm subgroup `TauCeti.quadraticNormSubgroup a`
(`TauCeti.range_normUnits_quadraticAlgebra`).

Over a field `K`, the Hilbert symbol `(a, b)` is the sign indicator of that subgroup. Hence the
norm character of `K[√a]` is `b ↦ (a, b)` whenever the quadratic norm subgroup has index dividing
two (`TauCeti.normCharacter_quadraticAlgebra_apply`): it is the Hilbert symbol with its first
argument fixed. When `2` is invertible and `a` is a square, `K[√a]` is split, every unit is a norm
and the character is trivial (`TauCeti.normCharacter_quadraticAlgebra_eq_one_of_isSquare`).

## References

* J. S. Milne, *Class Field Theory*, Chapter III, Theorem 4.4 and Remark 4.5.
-/

public section

noncomputable section

namespace TauCeti

/-- **The norm group of `R[√a]` is the quadratic norm subgroup**: the norm of the quadratic algebra
is its elementary norm `x² - a y²`. -/
theorem range_normUnits_quadraticAlgebra {R : Type*} [CommRing R] (a : R) :
    (Algebra.normUnits R : (QuadraticAlgebra R a 0)ˣ →* Rˣ).range = quadraticNormSubgroup a := by
  ext b
  simp only [MonoidHom.mem_range, mem_quadraticNormSubgroup_iff, Units.ext_iff,
    Algebra.coe_normUnits, Algebra.norm_quadraticAlgebra_apply]

variable {K : Type*} [Field K]

/-- **The norm character of `K[√a]` is the Hilbert symbol** `b ↦ (a, b)`, when the quadratic
norm subgroup has index dividing two. -/
theorem normCharacter_quadraticAlgebra (a : Kˣ)
    (h : (quadraticNormSubgroup (a : K)).index ∣ 2) :
    normCharacter K (QuadraticAlgebra K (a : K) 0) = hilbertSymbolHom a h := by
  ext b
  rw [normCharacter_apply_of_index_dvd_two (range_normUnits_quadraticAlgebra (a : K) ▸ h),
    range_normUnits_quadraticAlgebra, hilbertSymbolHom_apply, hilbertSymbol_eq_signIndicator]

/-- The value of the norm character of `K[√a]` at `b` is the Hilbert symbol `(a, b)`, when the
quadratic norm subgroup has index dividing two. -/
theorem normCharacter_quadraticAlgebra_apply (a : Kˣ)
    (h : (quadraticNormSubgroup (a : K)).index ∣ 2) (b : Kˣ) :
    normCharacter K (QuadraticAlgebra K (a : K) 0) b = hilbertSymbol a b := by
  rw [normCharacter_quadraticAlgebra a h, hilbertSymbolHom_apply]

/-- **The norm character of a split `K[√a]` is trivial**: if `2` is invertible and `a` is a
square, every unit of `K` is a norm from `K[√a]`. -/
theorem normCharacter_quadraticAlgebra_eq_one_of_isSquare [Invertible (2 : K)] {a : Kˣ}
    (ha : IsSquare a) : normCharacter K (QuadraticAlgebra K (a : K) 0) = 1 :=
  normCharacter_eq_one_of_range_eq_top <| by
    rw [range_normUnits_quadraticAlgebra, quadraticNormSubgroup_eq_top_of_isSquare ha]

end TauCeti
