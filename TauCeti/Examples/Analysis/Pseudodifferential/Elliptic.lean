/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Elliptic
public import TauCeti.Examples.Analysis.Pseudodifferential.HomogeneousSymbol

/-!
# Checks for elliptic symbols and their inverses

These examples test the conventions of elliptic homogeneous symbols
(`TauCeti.HomogeneousSymbol.IsElliptic`) and of their inverses
(`TauCeti.HomogeneousSymbol.inverse`), the leading term of a parametrix. Each pins down a condition
that a weaker definition would get wrong.

**The inverse of `ξ²`.** On `ℝ`, with values in `ℂ`, the scalar principal term `ξ²` is the
homogeneous symbol `HomogeneousSymbol.normRpow ℝ ℝ ℂ 2` of degree `2`. It is elliptic, and its
inverse is `ξ⁻²`, of degree `-2` (`coefficient_inverse_normRpow_two`):

* at `ξ = 2` the symbol is `4` (`TauCeti.HomogeneousSymbolExample.coefficient_normRpow_two`) and
  its inverse is `1 / 4` (`coefficient_inverse_normRpow_two_two`), and both products are `1`
  (`coefficient_normRpow_two_comp_coefficient_inverse_two`,
  `coefficient_inverse_normRpow_two_comp_coefficient_two`);
* at `ξ = 0` the inverse is assigned the value `0`, like every homogeneous symbol
  (`coefficient_inverse_normRpow_two_zero`). No inverse equation is asserted there: the product
  with the symbol is `0`, not `1` (`coefficient_normRpow_two_comp_coefficient_inverse_zero_ne`).

**Ellipticity and the ranks of the fibres.** Ellipticity asks for invertibility at the nonzero
frequencies only.

* In positive dimension it is substantive: the zero endomorphism of the nonzero fibre `ℂ` is not
  elliptic (`not_isElliptic_zero_complex`), and no symbol from `ℂ` to `ℂ × ℂ`, of ranks `1` and
  `2`, is elliptic (`not_isElliptic_complex_prod`).
* On a zero-dimensional base there is no nonzero covector, so ellipticity is vacuous. The zero
  symbol from `ℂ` to `ℂ × ℂ` is elliptic there (`isElliptic_zero_complex_prod_fin_zero`), although
  the ranks `1` and `2` differ (`finrank_complex_ne_finrank_complex_prod`): ellipticity does not
  force equal ranks without a nonzero frequency.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.1)–(4.6).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

namespace TauCeti.EllipticExample

open HomogeneousSymbol

/-! ### The inverse of `ξ²` -/

section Inverse

/-- Away from `ξ = 0`, the inverse of the symbol `ξ²` on `ℝ` is `ξ⁻²` times the identity. -/
theorem coefficient_inverse_normRpow_two {x ξ : ℝ} (hξ : ξ ≠ 0) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, ξ) =
      (ξ ^ 2)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
  rw [coefficient_inverse, HomogeneousSymbolExample.coefficient_normRpow_two hξ,
    ContinuousLinearMap.inverse_smul_of_isScalarTower, ContinuousLinearMap.inverse_id]

/-- At `ξ = 2` the inverse of `ξ²` is `1 / 4`. -/
theorem coefficient_inverse_normRpow_two_two (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) =
      (1 / 4 : ℝ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [coefficient_inverse_normRpow_two two_ne_zero]
  norm_num

/-- At `ξ = 2`, the symbol `ξ²` composed with its inverse is `4 · (1 / 4) = 1`. -/
theorem coefficient_normRpow_two_comp_coefficient_inverse_two (x : ℝ) :
    (normRpow ℝ ℝ ℂ 2).coefficient (x, 2) ∘L
        ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) =
      ContinuousLinearMap.id ℂ ℂ := by
  rw [HomogeneousSymbolExample.coefficient_normRpow_two two_ne_zero,
    coefficient_inverse_normRpow_two_two]
  ext
  norm_num

/-- At `ξ = 2`, the inverse of `ξ²` composed with `ξ²` is `(1 / 4) · 4 = 1`. -/
theorem coefficient_inverse_normRpow_two_comp_coefficient_two (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 2) ∘L
        (normRpow ℝ ℝ ℂ 2).coefficient (x, 2) =
      ContinuousLinearMap.id ℂ ℂ := by
  rw [HomogeneousSymbolExample.coefficient_normRpow_two two_ne_zero,
    coefficient_inverse_normRpow_two_two]
  ext
  norm_num

/-- At `ξ = 0` the inverse of `ξ²` is assigned the value `0`. -/
theorem coefficient_inverse_normRpow_two_zero (x : ℝ) :
    ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 0) = 0 :=
  zero_covector _ x

/-- At `ξ = 0` no inverse equation holds: `ξ²` composed with its inverse is `0`, not `1`. -/
theorem coefficient_normRpow_two_comp_coefficient_inverse_zero_ne (x : ℝ) :
    (normRpow ℝ ℝ ℂ 2).coefficient (x, 0) ∘L
        ((normRpow ℝ ℝ ℂ 2).inverse (isElliptic_normRpow ℝ ℝ ℂ 2)).coefficient (x, 0) ≠
      ContinuousLinearMap.id ℂ ℂ := fun h ↦ by
  simpa using congr($h 1)

end Inverse

/-! ### Ellipticity and the ranks of the fibres -/

section Rank

variable {m : ℝ}

/-- In positive dimension, the zero endomorphism of the nonzero fibre `ℂ` is not elliptic. -/
theorem not_isElliptic_zero_complex : ¬(0 : HomogeneousSymbol ℝ ℝ ℂ ℂ m).IsElliptic :=
  not_isElliptic_zero

/-- The fibres `ℂ` and `ℂ × ℂ` have the different ranks `1` and `2`. -/
theorem finrank_complex_ne_finrank_complex_prod :
    Module.finrank ℂ ℂ ≠ Module.finrank ℂ (ℂ × ℂ) := by
  simp [Module.finrank_prod]

/-- In positive dimension, no symbol from `ℂ` to `ℂ × ℂ` is elliptic, since the ranks differ. -/
theorem not_isElliptic_complex_prod (a : HomogeneousSymbol ℝ ℝ ℂ (ℂ × ℂ) m) : ¬a.IsElliptic :=
  fun ha ↦ finrank_complex_ne_finrank_complex_prod ha.finrank_eq

/-- On a zero-dimensional base there are no nonzero covectors, so the zero symbol from `ℂ` to
`ℂ × ℂ` is elliptic, although the ranks of the fibres differ. -/
theorem isElliptic_zero_complex_prod_fin_zero :
    (0 : HomogeneousSymbol (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) ℂ (ℂ × ℂ)
      m).IsElliptic :=
  isElliptic_of_subsingleton _

end Rank

end TauCeti.EllipticExample
