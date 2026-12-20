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

Let `R` be a Dedekind domain, let `C` be a flat coalgebra over `R` with a distinguished element `1`,
and let `M` be a flat right `C`-comodule. The map `m ↦ coact m - m ⊗ 1` embeds the quotient of `M`
by its fixed vectors into `M ⊗ C`. So this quotient is torsion-free, and it is flat. It follows that
the fixed vectors stay a submodule of `M` after each change of coefficients, flat or not.

## Main results

* `TauCeti.Comodule.flat_quotient_fixedSubcomodule`: the quotient by the fixed vectors is flat.
* `TauCeti.Comodule.lTensor_subtype_fixedSubcomodule_injective`: the fixed vectors stay a submodule
  after a change of coefficients.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable (R C M : Type*) [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [One C]
  [AddCommGroup M] [Module R M] [Comodule R C M]
  [IsDedekindDomain R] [Module.Flat R M] [Module.Flat R C]

/-- The quotient of a flat comodule over a flat coalgebra by its fixed vectors is flat, over a
Dedekind domain. -/
instance flat_quotient_fixedSubcomodule :
    Module.Flat R (M ⧸ (fixedSubcomodule R C M).toSubmodule) := by
  have h : (fixedSubcomodule R C M).toSubmodule =
      LinearMap.eqLocus (coact (R := R) (C := C)) ((TensorProduct.mk R M C).flip 1) := by
    ext m
    simp
  rw [h, LinearMap.eqLocus_eq_ker_sub]
  exact Module.Flat.of_linearEquiv (LinearMap.quotKerEquivRange _)

/-- **Fixed vectors and change of coefficients.** Over a Dedekind domain, the fixed vectors of a
flat comodule over a flat coalgebra stay a submodule after the tensor product with an arbitrary
module.

Flatness of the comodule cannot be dropped. Let the group `ℤ/2` act on `ℤ ⊕ ℤ/2` by the map
`(a, b) ↦ (a, b + a)`. The fixed vectors are `2ℤ ⊕ ℤ/2`. The vector `(2, 0)` gives a nonzero element
of their tensor product with `ℤ/2`, and its image in `(ℤ ⊕ ℤ/2) ⊗ ℤ/2` is zero. -/
theorem lTensor_subtype_fixedSubcomodule_injective (N : Type*) [AddCommGroup N] [Module R N] :
    Function.Injective ((fixedSubcomodule R C M).toSubmodule.subtype.lTensor N) :=
  LinearMap.lTensor_injective_of_exact_of_flat (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    _ (Submodule.injective_subtype _) (LinearMap.exact_subtype_mkQ _) N

end TauCeti.Comodule
