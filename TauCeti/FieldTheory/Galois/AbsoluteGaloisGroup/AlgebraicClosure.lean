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

/-- The inverse identification also restricts to the separable closure. -/
@[simp]
theorem algebraicClosureRingEquiv_symm_coe (x : SeparableClosure K) :
    (algebraicClosureRingEquiv K L σ).symm x = (separableClosureRingEquiv K L σ).symm x := by
  apply (algebraicClosureRingEquiv K L σ).injective
  rw [RingEquiv.apply_symm_apply, algebraicClosureRingEquiv_coe, RingEquiv.apply_symm_apply]

/-- The identification extends the given embedding of L. -/
@[simp]
theorem algebraicClosureRingEquiv_algebraMap (x : L) :
    algebraicClosureRingEquiv K L σ (algebraMap L (AlgebraicClosure L) x) = σ x := by
  rw [IsScalarTower.algebraMap_apply L (SeparableClosure L) (AlgebraicClosure L),
    IntermediateField.algebraMap_apply, algebraicClosureRingEquiv_coe,
    separableClosureRingEquiv_algebraMap]

/-- The inverse identification sends σ x back to x in the algebraic closure of L. -/
@[simp↓]
theorem algebraicClosureRingEquiv_symm_apply_eq_algebraMap (x : L) :
    (algebraicClosureRingEquiv K L σ).symm (σ x) = algebraMap L (AlgebraicClosure L) x := by
  rw [← algebraicClosureRingEquiv_algebraMap K L σ x, RingEquiv.symm_apply_apply]

/-- The identification of algebraic closures fixes the image of K. -/
@[simp]
theorem algebraicClosureRingEquiv_algebraMap_base (c : K) :
    algebraicClosureRingEquiv K L σ (algebraMap K (AlgebraicClosure L) c) =
      algebraMap K (AlgebraicClosure K) c := by
  rw [IsScalarTower.algebraMap_apply K L (AlgebraicClosure L),
    algebraicClosureRingEquiv_algebraMap, σ.commutes]
  rfl

/-- The inverse identification fixes the image of K. -/
@[simp]
theorem algebraicClosureRingEquiv_symm_algebraMap_base (c : K) :
    (algebraicClosureRingEquiv K L σ).symm (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K (AlgebraicClosure L) c := by
  rw [← algebraicClosureRingEquiv_algebraMap_base K L σ c, RingEquiv.symm_apply_apply]

/-- The extension is unique because the remaining field extension is purely inseparable. -/
theorem algebraicClosureRingEquiv_unique (e : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (he : ∀ x : SeparableClosure L, e x = separableClosureRingEquiv K L σ x) :
    e = algebraicClosureRingEquiv K L σ := by
  have h : e.toRingHom = (algebraicClosureRingEquiv K L σ).toRingHom := by
    refine IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure L)
      (AlgebraicClosure L) (AlgebraicClosure K) (RingHom.ext fun y ↦ ?_)
    simpa only [RingHom.comp_apply, RingEquiv.coe_toRingHom, IntermediateField.algebraMap_apply,
      algebraicClosureRingEquiv_coe] using he y
  exact RingEquiv.ext fun x ↦ DFunLike.congr_fun h x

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
  rw [algebraicClosureRingEquiv_coe, ← coe_absoluteGaloisGroupRestrictEquiv_apply,
    ← coe_absoluteGaloisGroupRestrictEquiv_apply, algebraicClosureRingEquiv_coe]
  exact congrArg Subtype.val (absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L σ τ y)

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
