/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension

/-!
# Identifying algebraic closures compatibly with the Galois embedding

An embedding σ of L into a separable closure of K gives a chosen
identification of separable closures. Its extension to algebraic closures is
`algebraicClosureRingEquiv`.

For finite extensions L/K, this identification intertwines the two Galois actions.
Pure inseparability lets us check this on the separable closure even in positive
characteristic.

For K = ℚₚ and L a completion of a number field, this permits the same
choice of label in the diagram of embeddings and the action on periods.
-/

public section

noncomputable section

namespace TauCeti

open Field.absoluteGaloisGroup

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- The Galois embedding acts through the same identification on the full algebraic closure. -/
theorem absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure L) :
    toAlgEquiv (absoluteGaloisGroupExtend K L σ τ) (algebraicClosureRingEquiv K L σ x) =
      algebraicClosureRingEquiv K L σ (toAlgEquiv τ x) := by
  let e := (algebraicClosureRingEquiv K L σ).toRingHom
  let f := (toAlgEquiv (absoluteGaloisGroupExtend K L σ τ)).toRingEquiv.toRingHom
  let g := (toAlgEquiv τ).toRingEquiv.toRingHom
  -- Agreement on the separable closure suffices by pure inseparability.
  suffices f.comp e = e.comp g from DFunLike.congr_fun this x
  refine IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure L)
    (AlgebraicClosure L) (AlgebraicClosure K) (RingHom.ext fun y ↦ ?_)
  simp only [e, f, g, RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    IntermediateField.algebraMap_apply]
  rw [algebraicClosureRingEquiv_coe,
    ← coe_absoluteGaloisGroupRestrictEquiv_apply L (toAlgEquiv τ) y, algebraicClosureRingEquiv_coe]
  -- The transport formula views both Galois automorphisms as algebra automorphisms directly.
  exact absoluteGaloisGroupExtend_apply_coe_separableClosureRingEquiv K L σ τ y

/-- Compatibility of the inverse identification with the Galois embedding. -/
theorem algebraicClosureRingEquiv_symm_absoluteGaloisGroupExtend_apply [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    (algebraicClosureRingEquiv K L σ).symm
        (toAlgEquiv (absoluteGaloisGroupExtend K L σ τ) x) =
      toAlgEquiv τ ((algebraicClosureRingEquiv K L σ).symm x) := by
  apply (algebraicClosureRingEquiv K L σ).injective
  rw [RingEquiv.apply_symm_apply,
    ← absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv, RingEquiv.apply_symm_apply]

end TauCeti
