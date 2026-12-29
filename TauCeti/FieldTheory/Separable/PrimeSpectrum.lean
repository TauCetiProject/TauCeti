/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.FieldTheory.LinearDisjoint

/-!
# The unique prime of an algebraic extension of constants

If `k` is relatively algebraically closed in `F` and `K / k` is algebraic, then
`K ⊗[k] F` has exactly one prime ideal. The tensor product can have nonzero nilpotents:
relative algebraic closedness does not imply geometric reducedness. Nevertheless every
map from this tensor product to a field has kernel equal to the nilradical.

Over the separable closure of `k` in `K`, the tensor product is a field. Purely
inseparable base change preserves its prime spectrum. This gives the quotient on which
automorphisms act when extending constants, even without separable generation.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §3.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
  [Algebra.IsAlgebraic k K]

/-- An algebraic extension of relatively algebraically closed constants gives a tensor
product with a unique prime ideal, even when that tensor product is not reduced. -/
theorem subsingleton_primeSpectrum_tensorProduct_of_isIntegrallyClosedIn
    (hex : IsIntegrallyClosedIn k F) : Subsingleton (PrimeSpectrum (K ⊗[k] F)) := by
  have : IsDomain (F ⊗[k] separableClosure k K) :=
    isDomain_tensorProduct_of_isIntegrallyClosedIn hex _
  have : IsDomain (separableClosure k K ⊗[k] F) :=
    (Algebra.TensorProduct.comm k _ F).toMulEquiv.isDomain
  let : Field (separableClosure k K ⊗[k] F) :=
    (Algebra.TensorProduct.isField_of_isAlgebraic k _ _ (.inl inferInstance)).toField
  exact (PrimeSpectrum.isHomeomorph_comap_tensorProductMap_of_isPurelyInseparable
    (R := k) (K := separableClosure k K) (S := F) K).injective.subsingleton

end TauCeti
