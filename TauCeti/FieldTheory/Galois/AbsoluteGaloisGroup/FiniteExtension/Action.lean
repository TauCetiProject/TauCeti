/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension

/-!
# The action of an extended Galois automorphism on separable elements

We express the compatibility of the Galois action with the identification of separable
closures as an equality in the ambient algebraic closure.
-/

public section

namespace TauCeti

open IntermediateField

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K) [FiniteDimensional K L]

/-- On the image of a separable element in the algebraic closure, the extended automorphism
acts by transporting the original action along the identification of separable closures. -/
theorem absoluteGaloisGroupExtend_apply_coe_separableClosureRingEquiv
    (τ : Field.absoluteGaloisGroup L) (z : SeparableClosure L) :
    DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (absoluteGaloisGroupExtend K L σ τ)
        (separableClosureRingEquiv K L σ z : AlgebraicClosure K) =
      (separableClosureRingEquiv K L σ (absoluteGaloisGroupRestrictEquiv L τ z) :
        AlgebraicClosure K) :=
  (coe_absoluteGaloisGroupRestrictEquiv_apply K _ (separableClosureRingEquiv K L σ z)).symm.trans
    (congrArg Subtype.val (absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L σ τ z))

end TauCeti
