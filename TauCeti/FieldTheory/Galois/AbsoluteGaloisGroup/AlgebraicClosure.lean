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
identification of separable closures. Extend that same identification
to algebraic closures. Since the remaining extensions are purely inseparable,
this intertwines the two Galois actions exactly, even in positive characteristic.

For K = ℚₚ and L a completion of a number field, this permits the same
choice of label in the diagram of embeddings and the action on periods.
See GaloisParametersForLAlgebraicRepresentations §§1.3 and 5.2.
-/

public section

noncomputable section

namespace TauCeti

open Field.absoluteGaloisGroup

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

-- Over its separable closure a field's algebraic closure is still algebraically closed
-- and the extension is algebraic.
local instance (F : Type*) [Field F] :
    IsAlgClosure (SeparableClosure F) (AlgebraicClosure F) :=
  ⟨inferInstance, inferInstance⟩

/-- The identification of algebraic closures extending the chosen identification
of separable closures for σ. -/
def algebraicClosureRingEquiv : AlgebraicClosure L ≃+* AlgebraicClosure K :=
  IsAlgClosure.equivOfEquiv _ _ (separableClosureRingEquiv K L σ)

/-- Restriction to the separable closure recovers the original identification. -/
@[simp]
theorem algebraicClosureRingEquiv_coe (x : SeparableClosure L) :
    algebraicClosureRingEquiv K L σ x = separableClosureRingEquiv K L σ x :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ (separableClosureRingEquiv K L σ) x

/-- The identification extends the given embedding of L. -/
@[simp]
theorem algebraicClosureRingEquiv_algebraMap (x : L) :
    algebraicClosureRingEquiv K L σ (algebraMap L (AlgebraicClosure L) x) = σ x := by
  rw [IsScalarTower.algebraMap_apply L (SeparableClosure L) (AlgebraicClosure L),
    IntermediateField.algebraMap_apply, algebraicClosureRingEquiv_coe,
    separableClosureRingEquiv_algebraMap]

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
  change toAlgEquiv (absoluteGaloisGroupExtend K L σ τ) (algebraicClosureRingEquiv K L σ y) =
    algebraicClosureRingEquiv K L σ (toAlgEquiv τ y)
  rw [algebraicClosureRingEquiv_coe, ← coe_absoluteGaloisGroupRestrictEquiv_apply,
    ← coe_absoluteGaloisGroupRestrictEquiv_apply, algebraicClosureRingEquiv_coe]
  exact congrArg Subtype.val (absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L σ τ y)

end TauCeti
