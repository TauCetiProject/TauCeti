/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.Galois.SubfieldDictionary
public import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.FieldTheory.IntermediateField.Lift

/-!
# Normal closures of a number field

The subfield dictionary of a number field `K` is read off the set of embeddings `K →ₐ[ℚ] M` into
a field `M` large enough to contain every conjugate of `K`, rather than off an unnamed ambient
field. `NormalClosureData K M` is the data exhibiting such an `M`: a chosen embedding of `K` into
a Galois extension `M / ℚ` whose embedded images generate `M`.

The action on those embeddings, and the facts the dictionary rests on — transitivity over a
normal extension, faithfulness when the images generate, and the count of embeddings for a finite
separable extension — are general field theory and live in
`TauCeti/FieldTheory/Normal/Embeddings.lean`, with the underlying postcomposition action in
`TauCeti/Algebra/GroupAction/AlgHom.lean`; the subfield dictionary of an embedded field is
`AlgHom.intermediateFieldEquivSubgroup` in `TauCeti/FieldTheory/Galois/SubfieldDictionary.lean`.
This file supplies the number-field packaging, so that a consumer with a `NormalClosureData`
can feed the generation half of `isNormalClosure`, `d.embedding`, and the Galois property
`NormalClosureData.isGalois` to those general results.

## Main definitions

* `TauCeti.NumberField.NormalClosureData`: data exhibiting `M` as a normal closure of a number
  field `K` over `ℚ`.

## Main results

* `TauCeti.NumberField.NormalClosureData.isGalois`: such an `M` is Galois over `ℚ`.

* `IntermediateField.exists_common_galois_model`: two embedded number fields have copies in
  one finite Galois overfield that preserve their inclusion relation.
* `TauCeti.exists_isGalois_tower`: two finite separable extensions `F/K` and `M/K` lie in one
  finite Galois extension of `K` containing `F`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §2 and §9.
-/

public section

open scoped NumberField

namespace TauCeti.NumberField

/-- Data exhibiting `M` as a **normal closure** of a number field `K` over `ℚ`: a chosen
embedding of `K` into `M`, together with Mathlib's `IsNormalClosure ℚ K M`.

`IsNormalClosure` carries both halves that the dictionary needs — the minimal polynomials of `K`
split in `M`, and the embedded images generate `M`. The generation half is what gives the
permutation representation on `K →ₐ[ℚ] M` a trivial kernel; without it `M` could be strictly
larger than the compositum of the conjugates of `K`. No separate Galois assumption on `M / ℚ` is
required: `NumberField M` supplies finiteness and separability, and the splitting half of
`isNormalClosure` supplies normality.

The general consequences are stated in `TauCeti/FieldTheory/Normal/Embeddings.lean` and are used
directly: `(Algebra.IsAlgebraic.isNormalClosure_iff.mp d.isNormalClosure).2` feeds
`TauCeti.FieldTheory.eq_one_of_forall_smul_eq` and
`TauCeti.FieldTheory.faithfulSMul_of_normalClosure_eq_top`, after which `smul_left_injective'`
gives injectivity of the permutation representation; `d.embedding` feeds
`MulAction.orbit_eq_univ` and supplies the `Nonempty` hypothesis of `AlgHom.card_of_normal`. -/
@[ext]
structure NormalClosureData (K M : Type*) [Field K] [NumberField K] [Field M]
    [NumberField M] where
  /-- The chosen embedding of `K` into the closure. -/
  embedding : K →ₐ[ℚ] M
  /-- `M` is a normal closure of `K` over `ℚ`, in Mathlib's sense. -/
  isNormalClosure : IsNormalClosure ℚ K M

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]

/-- **A normal closure of a number field is Galois over `ℚ`.** This is the hypothesis under
which `AlgHom.intermediateFieldEquivSubgroup` applies to `d.embedding`, giving the subfields of `K`
as the subgroups of `Gal(M/ℚ)` containing the stabilizer of `d.embedding`. -/
theorem NormalClosureData.isGalois (d : NormalClosureData K M) : IsGalois ℚ M :=
  -- Normality is the splitting half of `isNormalClosure`; separability is automatic in
  -- characteristic zero.
  have := d.isNormalClosure
  { to_normal := IsNormalClosure.normal (K := K) }

end TauCeti.NumberField

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Two number fields in a common extension of `K` have isomorphic copies in a finite Galois
extension of `K` with the same inclusion relation. -/
theorem exists_common_galois_model (E F : IntermediateField K Ω)
    [NumberField E] [NumberField F] :
    ∃ (N : IntermediateField K (AlgebraicClosure K)) (_ : NumberField N) (_ : IsGalois K N)
      (E' F' : IntermediateField K N), Nonempty (E ≃ₐ[K] E') ∧ Nonempty (F ≃ₐ[K] F') ∧
        (E ≤ F ↔ E' ≤ F') := by
  have : CharZero K := (algebraMap K E).charZero
  have : NumberField K := NumberField.of_tower ℚ E K
  let S := E ⊔ F
  let N := normalClosure K S (AlgebraicClosure K)
  let f := (normalClosure.algHomEquiv K S (AlgebraicClosure K)).symm
    (IsAlgClosed.lift : S →ₐ[K] AlgebraicClosure K)
  have hE : E ≤ S := le_sup_left
  have hF : F ≤ S := le_sup_right
  refine ⟨N, NumberField.of_module_finite K N, inferInstance,
    (restrict hE).map f, (restrict hF).map f,
    ⟨(restrictAlgEquiv hE).trans ((restrict hE).equivMap f)⟩,
    ⟨(restrictAlgEquiv hF).trans ((restrict hF).equivMap f)⟩, ?_⟩
  rw [map_le_map_iff, ← lift_le_lift_iff (a := restrict hE) (b := restrict hF),
    lift_restrict, lift_restrict]

end IntermediateField

namespace TauCeti

universe u

/-- **A common finite Galois extension.** Finite separable extensions `F/K` and `M/K` lie in a
field `L`, in the universe of `F`, that is finite Galois over `K` and Galois over `F`: the normal
closure over `K` of the compositum of `F` and `M` in `Fᵃˡᵍ`. -/
theorem exists_isGalois_tower (K : Type*) [Field K] (F : Type u) [Field F] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] (M : Type*) [Field M] [Algebra K M]
    [FiniteDimensional K M] [Algebra.IsSeparable K M] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra F L) (_ : IsScalarTower K F L)
      (_ : FiniteDimensional K L) (_ : IsGalois K L) (_ : IsGalois F L),
      Nonempty (M →ₐ[K] L) := by
  let Ω := AlgebraicClosure F
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K F Ω
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  let iF : F →ₐ[K] Ω := IsScalarTower.toAlgHom K F Ω
  let iM : M →ₐ[K] Ω := IsAlgClosed.lift
  have : FiniteDimensional K iF.fieldRange := iF.toLinearMap.finiteDimensional_range
  have : FiniteDimensional K iM.fieldRange := iM.toLinearMap.finiteDimensional_range
  have : Algebra.IsSeparable K iF.fieldRange :=
    Algebra.IsSeparable.of_algHom K F (AlgEquiv.ofInjectiveField iF).symm.toAlgHom
  have : Algebra.IsSeparable K iM.fieldRange :=
    Algebra.IsSeparable.of_algHom K M (AlgEquiv.ofInjectiveField iM).symm.toAlgHom
  let E₀ : IntermediateField K Ω := iF.fieldRange ⊔ iM.fieldRange
  let L₀ := IntermediateField.normalClosure K E₀ Ω
  have hE : E₀ ≤ L₀ := IntermediateField.le_normalClosure E₀
  have hF : ∀ x : F, algebraMap F Ω x ∈ L₀ := fun x ↦ hE (le_sup_left (a := iF.fieldRange)
    (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))
  have hM : iM.fieldRange ≤ L₀ := le_sup_right.trans hE
  let : Algebra F L₀ := ((algebraMap F Ω).codRestrict L₀ hF).toAlgebra
  have : IsScalarTower K F L₀ := IsScalarTower.of_algebraMap_eq fun k ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K F Ω k)
  have : IsGalois F L₀ := IsGalois.tower_top_of_isGalois K F L₀
  exact ⟨L₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨(IntermediateField.inclusion hM).comp (AlgEquiv.ofInjectiveField iM).toAlgHom⟩⟩

end TauCeti

end
