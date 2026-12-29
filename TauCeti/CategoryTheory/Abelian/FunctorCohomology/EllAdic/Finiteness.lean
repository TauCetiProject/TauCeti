/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.EllAdic

import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Finiteness

/-!
# Finiteness of `ℓ`-adic cohomology on test rings

The Witt-vector coefficient `ℤ_ℓ` on test rings is objectwise derived `ℓ`-complete.
If the cohomology of a functor with locally constant `𝔽_ℓ` coefficients is finite in degree `n`,
its `ℤ_ℓ` cohomology in degree `n` is finitely generated, and its scalar extension to `ℚ_ℓ`
is finite-dimensional.

## Main results

* `TauCeti.TestRingCat.finite_extWithAction_ellAdicCoeff_of_finite`: integral finiteness.
* `TauCeti.TestRingCat.finiteDimensional_ratTensor_extWithAction_ellAdicCoeff_of_finite`:
  rational finite-dimensionality.

The finiteness step follows `New.Variety.finite_padic_cohomology` in
`grh/src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
(Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open CategoryTheory CategoryTheory.Abelian TauCeti.Abelian
open scoped TensorProduct

universe u t

namespace TauCeti.TestRingCat

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{u})]

/-- If the degree-`n` cohomology with locally constant `𝔽_ℓ` coefficients is finite,
the degree-`n` cohomology with `ℤ_ℓ` coefficients is a finitely generated `ℤ_ℓ`-module. -/
theorem finite_extWithAction_ellAdicCoeff_of_finite
    (N : TestRingCat.{u} ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (hfin : Finite (Ext.{t} N (locallyConstant (ZMod ℓ)) n)) :
    Module.Finite ℤ_[ℓ] (ExtWithAction (Functor.moduleScalarAction (ellAdicCoeff ℓ)) N n) :=
  (modShortExact_ellAdicConstantCoeff ℓ).finite_extWithAction_padicInt
    (Functor.isDerivedComplete_extWithAction (isDerivedComplete_ellAdicCoeff ℓ) N n) hfin

/-- If the degree-`n` cohomology with locally constant `𝔽_ℓ` coefficients is finite,
the degree-`n` cohomology after extending scalars from `ℤ_ℓ` to `ℚ_ℓ` is finite-dimensional. -/
theorem finiteDimensional_ratTensor_extWithAction_ellAdicCoeff_of_finite
    (N : TestRingCat.{u} ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (hfin : Finite (Ext.{t} N (locallyConstant (ZMod ℓ)) n)) :
    FiniteDimensional ℚ_[ℓ]
      (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ExtWithAction (Functor.moduleScalarAction (ellAdicCoeff ℓ)) N n) := by
  let := finite_extWithAction_ellAdicCoeff_of_finite ℓ N n hfin
  infer_instance

end TauCeti.TestRingCat
