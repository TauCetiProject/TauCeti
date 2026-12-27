/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic

import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flatness of the quotient by the fixed vectors

Let `C` be a coalgebra over a commutative ring `R` with a distinguished element `1`, and let `M` be
a right `C`-comodule. The map `m ↦ coact m - m ⊗ 1` identifies the quotient of `M` by its fixed
vectors with a submodule of `M ⊗ C`. If this submodule is flat, then the quotient is flat. If the
quotient is flat, then the fixed vectors stay a submodule of `M` after each change of coefficients,
flat or not.

Over a Dedekind domain, the quotient is flat for every flat `M` and flat `C`, because a submodule of
the flat module `M ⊗ C` is torsion-free.

## Main results

* `TauCeti.Comodule.flat_quotient_fixedSubcomodule_of_flat_range_coactSubTmulOne`: the quotient by
  the fixed vectors is flat if the range of `m ↦ coact m - m ⊗ 1` is flat.
* `TauCeti.Comodule.flat_quotient_fixedSubcomodule`: the quotient by the fixed vectors is flat over
  a Dedekind domain, for flat `M` and `C`.
* `TauCeti.Comodule.lTensor_subtype_fixedSubcomodule_injective`: if the quotient by the fixed
  vectors is flat, the fixed vectors stay a submodule after a change of coefficients.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable (R C M : Type*) [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C] [One C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- The quotient of a comodule by its fixed vectors is flat if the range of `m ↦ coact m - m ⊗ 1` is
flat. -/
theorem flat_quotient_fixedSubcomodule_of_flat_range_coactSubTmulOne
    [Module.Flat R (LinearMap.range (coactSubTmulOne R C M))] :
    Module.Flat R (M ⧸ (fixedSubcomodule R C M).toSubmodule) := by
  rw [← ker_coactSubTmulOne]
  exact Module.Flat.of_linearEquiv (LinearMap.quotKerEquivRange _)

/-- The quotient of a flat comodule over a flat coalgebra by its fixed vectors is flat, over a
Dedekind domain. -/
instance flat_quotient_fixedSubcomodule [IsDedekindDomain R] [Module.Flat R M]
    [Module.Flat R C] : Module.Flat R (M ⧸ (fixedSubcomodule R C M).toSubmodule) :=
  flat_quotient_fixedSubcomodule_of_flat_range_coactSubTmulOne R C M

/-- **Fixed vectors and change of coefficients.** If the quotient of a comodule by its fixed vectors
is flat, the fixed vectors stay a submodule after the tensor product with an arbitrary module. Over
a Dedekind domain, this holds for every flat comodule over a flat coalgebra
(`flat_quotient_fixedSubcomodule`).

Flatness of the quotient cannot be dropped. Let the group `ℤ/2` act on `ℤ ⊕ ℤ/2` by the map
`(a, b) ↦ (a, b + a)`. The fixed vectors are `2ℤ ⊕ ℤ/2`. The vector `(2, 0)` gives a nonzero element
of their tensor product with `ℤ/2`, and its image in `(ℤ ⊕ ℤ/2) ⊗ ℤ/2` is zero. -/
theorem lTensor_subtype_fixedSubcomodule_injective
    [Module.Flat R (M ⧸ (fixedSubcomodule R C M).toSubmodule)]
    (N : Type*) [AddCommGroup N] [Module R N] :
    Function.Injective ((fixedSubcomodule R C M).toSubmodule.subtype.lTensor N) :=
  LinearMap.lTensor_injective_of_exact_of_flat (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    _ (Submodule.injective_subtype _) (LinearMap.exact_subtype_mkQ _) N

end TauCeti.Comodule
