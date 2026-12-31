/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cointegral
import TauCeti.Algebra.HopfAlgebra.Cointegral.TensorProduct
import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# The normalized cointegral of the general linear group over a rational algebra

Over a field of characteristic zero `GL_n` is linearly reductive, so its coordinate ring has a left
cointegral with value `1` at the unit. This file constructs such a cointegral over each commutative
`ℚ`-algebra `K`, by extension of scalars from `ℚ`. It is stated for the coordinate ring over `K` and
for the base change to `K` of the coordinate ring over a commutative ring `R`.

## Main results

* `TauCeti.GeneralLinear.exists_isLeftCointegral_apply_one_eq_one_coordinateHopfAlgebra`: the
  cointegral over `K`.
* `TauCeti.GeneralLinear.exists_isLeftCointegral_apply_one_eq_one_baseChange_coordinateHopfAlgebra`:
  the cointegral on the base change of the coordinate ring over `R`.
* `TauCeti.GeneralLinear.exists_isLeftCointegral_apply_one_eq_one_tensorProduct_rat`: the case
  `K = R ⊗ ℚ`, for an arbitrary commutative ring `R`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.l.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable (K : Type*) [CommRing K] [Algebra ℚ K] (n : ℕ)

/-- Over a commutative `ℚ`-algebra `K`, the coordinate ring of `GL_n` has a left cointegral with
value `1` at the unit. -/
theorem exists_isLeftCointegral_apply_one_eq_one_coordinateHopfAlgebra :
    ∃ l : Module.Dual K (coordinateHopfAlgebra K n), IsLeftCointegral l ∧ l 1 = 1 := by
  obtain ⟨l, hl, hl1⟩ :=
    Coalgebra.isLinearlyReductive_iff_exists_isLeftCointegral_apply_one_eq_one.mp
      (isLinearlyReductive_coordinateHopfAlgebra ℚ n)
  let e := (coordinateHopfAlgebraBaseChangeBialgEquiv ℚ K n).symm
  refine exists_isLeftCointegral_apply_one_eq_one_of_coalgEquiv e.toCoalgEquiv (map_one e)
    ⟨_, hl.baseChange K, ?_⟩
  rw [Module.Dual.baseChange_apply_one, hl1, map_one]

/-- Let `K` be a commutative `ℚ`-algebra over a commutative ring `R`. Then the base change to `K` of
the coordinate ring of `GL_n` over `R` has a left cointegral with value `1` at the unit. -/
theorem exists_isLeftCointegral_apply_one_eq_one_baseChange_coordinateHopfAlgebra (R : Type*)
    [CommRing R] [Algebra R K] :
    ∃ l : Module.Dual K (K ⊗[R] coordinateHopfAlgebra R n), IsLeftCointegral l ∧ l 1 = 1 :=
  let e := coordinateHopfAlgebraBaseChangeBialgEquiv R K n
  exists_isLeftCointegral_apply_one_eq_one_of_coalgEquiv e.toCoalgEquiv (map_one e)
    (exists_isLeftCointegral_apply_one_eq_one_coordinateHopfAlgebra K n)

/-- Over a commutative ring `R`, the coordinate ring of `GL_n` has a left cointegral with value `1`
at the unit after base change to `R ⊗ ℚ`, the localization of `R` at the nonzero integers. -/
theorem exists_isLeftCointegral_apply_one_eq_one_tensorProduct_rat (R : Type*) [CommRing R]
    (n : ℕ) :
    ∃ l : Module.Dual (R ⊗[ℤ] ℚ) ((R ⊗[ℤ] ℚ) ⊗[R] coordinateHopfAlgebra R n),
      IsLeftCointegral l ∧ l 1 = 1 :=
  letI : Algebra ℚ (R ⊗[ℤ] ℚ) := Algebra.TensorProduct.rightAlgebra
  exists_isLeftCointegral_apply_one_eq_one_baseChange_coordinateHopfAlgebra _ n R

end TauCeti.GeneralLinear
