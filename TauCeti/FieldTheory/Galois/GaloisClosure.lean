/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.FieldTheory.Galois.Restriction
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Order.PartialSups
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Normal.Closure

/-!
# The normal closure of a finite intermediate field

In a normal extension `K/k`, the normal closure of a finite separable intermediate field `L` is
finite and Galois over `k`. This file records it as an element of
`FiniteGaloisIntermediateField k K` (`FiniteGaloisIntermediateField.normalClosure`), the smallest
one containing `L` (`FiniteGaloisIntermediateField.normalClosure_le_iff`). In particular every
finite intermediate field of a Galois extension lies in a finite Galois one, which is how
statements about the finite Galois subextensions of an infinite Galois extension reach its other
finite subextensions. When `K/k` is not assumed normal, the same holds inside each Galois
subextension.

## Main definitions

* `FiniteGaloisIntermediateField.normalClosure k L`: the normal closure of `L`, as a finite Galois
  intermediate field.

## Main results

* `FiniteGaloisIntermediateField.le_normalClosure`: `L` lies in its normal closure.
* `FiniteGaloisIntermediateField.normalClosure_le_iff`: the normal closure of `L` is the smallest
  finite Galois intermediate field containing `L`.
* `AlgHom.exists_finiteGaloisIntermediateField_val_comp_eq_and_nonempty_algHom`: for a finite
  extension `L/k` embedded in a separably closed Galois extension of `k`, every finite separable
  extension of `L` embeds in a finite Galois intermediate field containing `L`.
* `FiniteGaloisIntermediateField.exists_pow_ringExpChar_pow_mem`: in a normal extension, every
  element has a power `x ^ q ^ n`, `q` the exponential characteristic, in a finite Galois
  intermediate field.
* `FiniteGaloisIntermediateField.exists_orderHom_iSup_eq_top`: a Galois extension of a countable
  field is the union of an increasing sequence of finite Galois subextensions.
* `IntermediateField.exists_finiteGaloisIntermediateField_le_mem`: in any extension, every element
  of a Galois subextension `L` lies in a finite Galois subextension contained in `L`.
* `IntermediateField.fixingSubgroup_normalClosure`: in a normal extension, the subgroup fixing
  the normal closure of `L` is the normal core of the subgroup fixing `L`.
* `IntermediateField.normalClosure_fixedField`: in a finite Galois extension, the normal closure
  of the fixed field of `H` is the fixed field of the normal core of `H`.
-/

public section

namespace FiniteGaloisIntermediateField

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] [Normal k K]
  (L : IntermediateField k K) [FiniteDimensional k L] [Algebra.IsSeparable k L]

/-- **The normal closure of a finite separable intermediate field** `L` of a normal extension
`K/k`, as a finite Galois intermediate field. It is the smallest finite Galois intermediate field
containing `L` (`normalClosure_le_iff`). -/
noncomputable def normalClosure : FiniteGaloisIntermediateField k K where
  toIntermediateField := IntermediateField.normalClosure k L K
  finiteDimensional := normalClosure.is_finiteDimensional k L K
  isGalois := IsGalois.normalClosure_of_isSeparable k L K

/-- The underlying intermediate field of `normalClosure k L` is the normal closure of `L`. -/
@[simp]
theorem normalClosure_toIntermediateField :
    (normalClosure k L).toIntermediateField = IntermediateField.normalClosure k L K :=
  (rfl)

/-- A finite intermediate field lies in its normal closure. -/
theorem le_normalClosure : L ≤ (normalClosure k L).toIntermediateField :=
  IntermediateField.le_normalClosure L

variable {k L} in
/-- **The universal property of the normal closure**: it lies in a finite Galois intermediate
field `M` exactly when `L` does. -/
theorem normalClosure_le_iff {M : FiniteGaloisIntermediateField k K} :
    normalClosure k L ≤ M ↔ L ≤ M.toIntermediateField :=
  IntermediateField.normalClosure_le_iff_of_normal

/-- Let `K/k` be a Galois extension with `K` separably closed, let `L/k` be a finite extension with
an embedding `ι : L → K`, and let `R/L` be a finite separable extension. Then some finite Galois
intermediate field `M` contains `ι(L)` and an `L`-isomorphic copy of `R`. -/
theorem _root_.AlgHom.exists_finiteGaloisIntermediateField_val_comp_eq_and_nonempty_algHom
    {k K L : Type*} [Field k] [Field K] [Algebra k K] [IsGalois k K] [IsSepClosed K] [Field L]
    [Algebra k L] [FiniteDimensional k L] (ι : L →ₐ[k] K)
    (R : Type*) [Field R] [Algebra L R] [FiniteDimensional L R] [Algebra.IsSeparable L R] :
    ∃ (M : FiniteGaloisIntermediateField k K) (j : L →ₐ[k] M),
      M.toIntermediateField.val.comp j = ι ∧
        letI := j.toRingHom.toAlgebra
        Nonempty (R →ₐ[L] M) := by
  let _ := ι.toRingHom.toAlgebra
  have : IsScalarTower k L K := .of_algHom ι
  let f : R →ₐ[L] K := IsSepClosed.lift
  have : FiniteDimensional L f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
  let E : IntermediateField k K := f.fieldRange.restrictScalars k
  have : FiniteDimensional k E := FiniteDimensional.trans k L f.fieldRange
  let M := normalClosure k E
  have hE : E ≤ M.toIntermediateField := le_normalClosure k E
  let j : L →ₐ[k] M := ι.codRestrict M.toIntermediateField.toSubalgebra fun x ↦
    hE (f.fieldRange.algebraMap_mem x)
  refine ⟨M, j, AlgHom.ext fun _ ↦ rfl, ⟨?_⟩⟩
  let _ := j.toRingHom.toAlgebra
  exact
    { f.toRingHom.codRestrict M.toIntermediateField.toSubalgebra fun x ↦ hE ⟨x, rfl⟩ with
      commutes' := fun x ↦ Subtype.ext (f.commutes x) }

section Elements

open IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Normal k K]

/-- **Every element of a normal extension has a power in a finite Galois intermediate field.**
In a normal extension `K/k`, every `x` has a power `x ^ q ^ n`, where `q` is the exponential
characteristic of `k`, lying in a finite Galois intermediate field: such a power is separable over
`k`, and the normal closure of the field it generates is finite Galois over `k`. In characteristic
zero `q = 1`, so `x` itself lies in a finite Galois intermediate field. -/
theorem exists_pow_ringExpChar_pow_mem (x : K) :
    ∃ (M : FiniteGaloisIntermediateField k K) (n : ℕ),
      x ^ ringExpChar k ^ n ∈ M.toIntermediateField := by
  have : ExpChar (separableClosure k K) (ringExpChar k) :=
    expChar_of_injective_algebraMap (algebraMap k (separableClosure k K)).injective _
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem (separableClosure k K) (ringExpChar k) x
  have hsep : IsSeparable k (y : K) := mem_separableClosure_iff.mp y.property
  have := adjoin.finiteDimensional hsep.isIntegral
  have := (isSeparable_adjoin_simple_iff_isSeparable k K).mpr hsep
  refine ⟨normalClosure k k⟮(y : K)⟯, n, ?_⟩
  rw [← hy]
  exact le_normalClosure k _ (mem_adjoin_simple_self k (y : K))

end Elements

/-- **A Galois extension of a countable field is the union of an increasing sequence of finite
Galois subextensions.** -/
theorem exists_orderHom_iSup_eq_top (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] [Countable k]
    [IsGalois k Ω] : ∃ K : ℕ →o FiniteGaloisIntermediateField k Ω,
      ⨆ n, (K n : IntermediateField k Ω) = ⊤ := by
  have : Countable Ω := Set.countable_univ_iff.mp <|
    (Algebraic.countable k Ω).mono fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨e, he⟩ := exists_surjective_nat Ω
  let f (n : ℕ) : FiniteGaloisIntermediateField k Ω := adjoin k {e n}
  refine ⟨partialSups f, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he x
  exact le_iSup (fun n ↦ (partialSups f n : IntermediateField k Ω)) n
    (adjoin_simple_le_iff.mp (le_partialSups f n))

end FiniteGaloisIntermediateField

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **A Galois subextension is the union of its finite Galois subextensions.** Every element of a
Galois subextension `L` of an extension `K/k`, finite or not, lies in a finite Galois subextension
contained in `L`. The extension `K/k` need not be normal. -/
theorem exists_finiteGaloisIntermediateField_le_mem (L : IntermediateField k K) [IsGalois k L]
    {x : K} (hx : x ∈ L) :
    ∃ M : FiniteGaloisIntermediateField k K,
      M.toIntermediateField ≤ L ∧ x ∈ M.toIntermediateField := by
  have hsep : IsSeparable k x := le_separableClosure k K L hx
  have hsplits : ((minpoly k x).map (algebraMap k K)).Splits :=
    minpoly_eq (⟨x, hx⟩ : L) ▸ (Normal.splits inferInstance (⟨x, hx⟩ : L)).of_algHom L.val
  have : FiniteDimensional k k⟮x⟯ := adjoin.finiteDimensional hsep.isIntegral
  have : IsGalois k (normalClosure k k⟮x⟯ K) :=
    TauCeti.isGalois_normalClosure_adjoin_simple hsep hsplits
  exact ⟨.mk (normalClosure k k⟮x⟯ K),
    TauCeti.normalClosure_le_iff_le_of_normal.mpr (adjoin_simple_le_iff.mpr hx),
    le_normalClosure _ (mem_adjoin_simple_self k x)⟩

/-- **The subgroup fixing a normal closure is a normal core.** In a normal extension `K/k`, the
subgroup fixing the normal closure of an intermediate field `L` is the largest normal subgroup
fixing `L`, that is, the normal core of the subgroup fixing `L`. -/
theorem fixingSubgroup_normalClosure [Normal k K] (L : IntermediateField k K) :
    (normalClosure k L K).fixingSubgroup = L.fixingSubgroup.normalCore := by
  -- The subgroup fixing the normal closure is normal (`IntermediateField.fixingSubgroup_normal`),
  -- so it lies in the normal core.
  refine le_antisymm (Subgroup.normal_le_normalCore.2 (fixingSubgroup_le (le_normalClosure L)))
    ?_
  -- The fixed field of the normal core is normal over `k` (`IntermediateField.normal_fixedField`)
  -- and contains `L`, so it contains the normal closure of `L`.
  rw [← le_fixedField_iff_le_fixingSubgroup, normalClosure_le_iff_of_normal,
    le_fixedField_iff_le_fixingSubgroup]
  exact Subgroup.normalCore_le _

/-- **The normal closure of a fixed field.** In a finite Galois extension `K/k`, the normal
closure of the fixed field of a subgroup `H` of `Gal(K/k)` is the fixed field of the normal core
of `H`. -/
theorem normalClosure_fixedField [IsGalois k K] [FiniteDimensional k K] (H : Subgroup Gal(K/k)) :
    normalClosure k (fixedField H) K = fixedField H.normalCore := by
  rw [← IsGalois.fixedField_fixingSubgroup (normalClosure k (fixedField H) K),
    fixingSubgroup_normalClosure, fixingSubgroup_fixedField]

end IntermediateField
