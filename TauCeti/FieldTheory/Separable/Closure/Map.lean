/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.RingHom.PurelyInseparable
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Embeddings of relative separable closures

* `separableClosure.algHomOfAlgHom`: for fields `F ⊆ F'`, an embedding `E → E'` over `F` of an
  extension of `F` into an extension of `F'` restricts to an embedding of the separable closure of
  `F` in `E` into the separable closure of `F'` in `E'`.
* `separableClosure.isPurelyInseparable_val`: an algebraic extension `E / F` is purely inseparable
  over the separable closure of `F` in `E`, stated for the inclusion as a ring homomorphism.
-/

public section

namespace separableClosure

/-- An embedding `ψ : E → E'` over `F` of an extension of `F` into an extension of `F'`, for fields
`F ⊆ F'`, restricts to an embedding of the separable closure of `F` in `E` into the separable
closure of `F'` in `E'`. -/
noncomputable def algHomOfAlgHom {F E E' : Type*} (F' : Type*) [Field F] [Field F'] [Field E]
    [Field E'] [Algebra F F'] [Algebra F E] [Algebra F' E'] [Algebra F E'] [IsScalarTower F F' E']
    (ψ : E →ₐ[F] E') : separableClosure F E →ₐ[F] separableClosure F' E' :=
  (ψ.comp (separableClosure F E).val).codRestrict
    ((separableClosure F' E').toSubalgebra.restrictScalars F) fun x ↦
      le_restrictScalars F F' E' (map_le_of_algHom ψ ⟨x, x.property, rfl⟩)

@[simp]
theorem coe_algHomOfAlgHom_apply {F F' E E' : Type*} [Field F] [Field F'] [Field E]
    [Field E'] [Algebra F F'] [Algebra F E] [Algebra F' E'] [Algebra F E'] [IsScalarTower F F' E']
    (ψ : E →ₐ[F] E') (x : separableClosure F E) : (algHomOfAlgHom F' ψ x : E') = ψ x :=
  (rfl)

/-- An algebraic extension `E` of a field `F` is purely inseparable over the separable closure of
`F` in `E`. -/
theorem isPurelyInseparable_val (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] : (separableClosure F E).val.toRingHom.IsPurelyInseparable :=
  RingHom.isPurelyInseparable_algebraMap_iff.2 (isPurelyInseparable F E)

end separableClosure
