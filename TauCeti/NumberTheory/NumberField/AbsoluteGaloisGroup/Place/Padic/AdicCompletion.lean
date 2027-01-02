/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixingSubgroupModel
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField

/-!
# The decomposition group at a place as the Galois group of the completion

Let `K` be a number field, `Ω` a normal extension of `K`, `e : Ω →+* ℚ_pᵃˡᵍ` an embedding, and
`A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` it induces, above the finite place `v` of `K` induced by `e`
on `K`. For `Ω = AlgebraicClosure K`, every place of `Ω` above `p` is of this form
(`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`).

The embedding `e` extends to a continuous `ℚ_p`-embedding `K_v → ℚ_pᵃˡᵍ`
(`RingHom.adicCompletionAlgHom`), over which `ℚ_pᵃˡᵍ` is an algebraic closure of
`K_v`; this gives a `ℚ_p`-isomorphism `ι : K_vᵃˡᵍ ≃ ℚ_pᵃˡᵍ` extending it
(`TauCeti.PadicAlgCl.algebraicClosureEquiv`). Conjugation by `ι` identifies `G_{K_v}` with the
subgroup of `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `ι(K_v)`, which is the subgroup fixing `e(K)` since `K` is
dense in `K_v`. If `Ω` is solvably closed, `TauCeti.PadicAlgCl.decompositionSubgroupEquiv`
identifies that subgroup with the decomposition group `D_A`. The composite is an isomorphism of
topological groups `G_{K_v} ≃ D_A`
(`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`), intertwined with `e` and `ι`.

The statements use the `ℚ_p`-algebra structure on `K_v` given by
`IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver`, activated locally.

## Main definitions

* `TauCeti.PadicAlgCl.algebraicClosureEquiv K e`: a `ℚ_p`-isomorphism `K_vᵃˡᵍ ≃ ℚ_pᵃˡᵍ` extending
  the extension `RingHom.adicCompletionAlgHom` of `e` to `K_v`.
* `TauCeti.PadicAlgCl.toAlgebraicClosureAdicCompletion K e`: the `K`-embedding
  `ι⁻¹ ∘ e : Ω → K_vᵃˡᵍ`.
* `TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup K e`: the isomorphism of
  topological groups `G_{K_v} ≃ D_A`.

## Main results

* `TauCeti.PadicAlgCl.isIntegral_adicCompletionIntegers_iff_norm_algebraicClosureEquiv_le_one`:
  the elements of `K_vᵃˡᵍ` integral over the integers of `K_v` are those that `ι` maps to norm at
  most `1`.
* `TauCeti.PadicAlgCl.isIntegral_toAlgebraicClosureAdicCompletion_iff`: `ι⁻¹ ∘ e` induces the same
  place of `Ω` as `e`.
* `TauCeti.PadicAlgCl.fixingSubgroup_fieldRange_algebraicClosureEquiv`: the subgroup of
  `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `ι(K_v)` is the subgroup fixing `e(K)`.
* `TauCeti.PadicAlgCl.apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply`: the image of
  `τ ∈ G_{K_v}` in `D_A` acts on `Ω` as `ι ∘ τ ∘ ι⁻¹` acts on `e(Ω)`.
* `toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply`:
  `ι⁻¹ ∘ e` carries the action of `D_A` on `Ω` to the action of `G_{K_v}` on `K_vᵃˡᵍ`.

## Provenance

The isomorphism is the one along which the local Artin map is transported to `D_A` in
`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap`, whose provenance
section gives the corresponding constructions of grh-lean.
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField PadicAlgCl

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- `ℚ_pᵃˡᵍ` as an algebra over `K_v` through the extension of `e` to `K_v`. -/
private abbrev adicCompletionAlgebra : Algebra Kᵥ (PadicAlgCl p) :=
  ((e.comp (algebraMap K Ω)).adicCompletionAlgHom p).toRingHom.toAlgebra

private theorem isScalarTower_adicCompletionAlgebra :
    letI := adicCompletionAlgebra K e
    IsScalarTower ℚ_[p] Kᵥ (PadicAlgCl p) :=
  letI := adicCompletionAlgebra K e
  IsScalarTower.of_algebraMap_eq fun x ↦
    (((e.comp (algebraMap K Ω)).adicCompletionAlgHom p).commutes x).symm

private theorem isAlgClosure_adicCompletionAlgebra :
    letI := adicCompletionAlgebra K e
    IsAlgClosure Kᵥ (PadicAlgCl p) :=
  letI := adicCompletionAlgebra K e
  haveI := isScalarTower_adicCompletionAlgebra K e
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _⟩

/-- **`ℚ_pᵃˡᵍ` as an algebraic closure of `K_v`.** A `ℚ_p`-isomorphism from the algebraic closure
of `K_v` onto `ℚ_pᵃˡᵍ` that restricts to the extension `RingHom.adicCompletionAlgHom` of `e` on
`K_v` (`TauCeti.PadicAlgCl.algebraicClosureEquiv_algebraMap`). -/
def algebraicClosureEquiv : AlgebraicClosure Kᵥ ≃ₐ[ℚ_[p]] PadicAlgCl p :=
  letI := adicCompletionAlgebra K e
  haveI := isScalarTower_adicCompletionAlgebra K e
  haveI := isAlgClosure_adicCompletionAlgebra K e
  (IsAlgClosure.equiv Kᵥ (AlgebraicClosure Kᵥ) (PadicAlgCl p)).restrictScalars ℚ_[p]

/-- `algebraicClosureEquiv K e` restricts to the extension of `e` on `K_v`. -/
@[simp]
theorem algebraicClosureEquiv_algebraMap (x : Kᵥ) :
    algebraicClosureEquiv K e (algebraMap Kᵥ (AlgebraicClosure Kᵥ) x) =
      (e.comp (algebraMap K Ω)).adicCompletionAlgHom p x := by
  unfold algebraicClosureEquiv
  -- the `K_v`-algebra structure of the definition, whose `algebraMap` is the extension of `e`
  let := adicCompletionAlgebra K e
  exact AlgEquiv.commutes _ x

/-- **The integers of the algebraic closure of `K_v`.** An element of `K_vᵃˡᵍ` is integral over the
ring of integers of `K_v` exactly when its image under `algebraicClosureEquiv K e` has norm at most
`1`. -/
theorem isIntegral_adicCompletionIntegers_iff_norm_algebraicClosureEquiv_le_one
    {y : AlgebraicClosure Kᵥ} :
    IsIntegral (((e.comp (algebraMap K Ω)).padicPrime p).adicCompletionIntegers K) y ↔
      ‖algebraicClosureEquiv K e y‖ ≤ 1 := by
  let σ := e.comp (algebraMap K Ω)
  -- the extension of `e` to `K_v` has norm at most `1` exactly on the integers of `K_v`
  have hσ (x : Kᵥ) : ‖σ.adicCompletionAlgHom p x‖ ≤ 1 ↔
      x ∈ (σ.padicPrime p).adicCompletionIntegers K := by
    rw [RingHom.coe_adicCompletionAlgHom, RingHom.norm_adicCompletionExtension_le_one_iff]
  constructor
  · -- the integers of `ℚ_pᵃˡᵍ` contain the image of those of `K_v`, and are integrally closed
    intro hy
    let f : (σ.padicPrime p).adicCompletionIntegers K →+* integerValuationSubring p :=
      ((σ.adicCompletionAlgHom p).toRingHom.comp
        ((σ.padicPrime p).adicCompletionIntegers K).subtype).codRestrict _ fun x ↦
          mem_integerValuationSubring.mpr ((hσ x).mpr x.property)
    have h := hy.map_of_comp_eq f (algebraicClosureEquiv K e).toRingEquiv.toRingHom <|
      RingHom.ext fun x ↦ (algebraicClosureEquiv_algebraMap K e x).symm
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    exact mem_integerValuationSubring.mp (hz ▸ z.property)
  · -- an element of norm at most `1` is integral over `ℤ_p`, which maps to the integers of `K_v`
    intro hy
    let f : ℤ_[p] →+* (σ.padicPrime p).adicCompletionIntegers K :=
      ((algebraMap ℚ_[p] Kᵥ).comp PadicInt.Coe.ringHom).codRestrict _ fun x ↦ by
        rw [← hσ, RingHom.comp_apply, AlgHom.commutes, norm_algebraMap']
        exact x.property
    have h := (isIntegral_of_norm_le_one hy).map_of_comp_eq f
      (algebraicClosureEquiv K e).symm.toRingEquiv.toRingHom <|
        RingHom.ext fun x ↦ ((algebraicClosureEquiv K e).symm.commutes x).symm
    simpa using h

/-- **`Ω` inside the algebraic closure of `K_v`.** The `K`-embedding `ι⁻¹ ∘ e : Ω → K_vᵃˡᵍ`, where
`ι = algebraicClosureEquiv K e`. -/
def toAlgebraicClosureAdicCompletion : Ω →ₐ[K] AlgebraicClosure Kᵥ where
  toRingHom := (algebraicClosureEquiv K e).symm.toRingEquiv.toRingHom.comp e
  commutes' k := (AlgEquiv.symm_apply_eq _).mpr <| by
    rw [IsScalarTower.algebraMap_apply K Kᵥ (AlgebraicClosure Kᵥ),
      algebraicClosureEquiv_algebraMap, RingHom.adicCompletionAlgHom_algebraMap, RingHom.comp_apply]

/-- `toAlgebraicClosureAdicCompletion K e` is `ι⁻¹ ∘ e`, where `ι = algebraicClosureEquiv K e`. -/
@[simp]
theorem toAlgebraicClosureAdicCompletion_apply (x : Ω) :
    toAlgebraicClosureAdicCompletion K e x = (algebraicClosureEquiv K e).symm (e x) :=
  (rfl)

/-- **The embedding `ι⁻¹ ∘ e` induces the place of `e`.** The image of `x` in `K_vᵃˡᵍ` is integral
over the ring of integers of `K_v` exactly when `e x` has norm at most `1`. -/
theorem isIntegral_toAlgebraicClosureAdicCompletion_iff {x : Ω} :
    IsIntegral (((e.comp (algebraMap K Ω)).padicPrime p).adicCompletionIntegers K)
      (toAlgebraicClosureAdicCompletion K e x) ↔ ‖e x‖ ≤ 1 := by
  rw [isIntegral_adicCompletionIntegers_iff_norm_algebraicClosureEquiv_le_one,
    toAlgebraicClosureAdicCompletion_apply, AlgEquiv.apply_symm_apply]

/-- **The Galois group over `ι(K_v)` is the Galois group over `e(K)`.** The subgroup of
`Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing the image of `K_v` under `algebraicClosureEquiv K e` is the subgroup
fixing `e(K)`. -/
theorem fixingSubgroup_fieldRange_algebraicClosureEquiv :
    ((algebraicClosureEquiv K e : AlgebraicClosure Kᵥ →ₐ[ℚ_[p]] PadicAlgCl p).comp
        (IsScalarTower.toAlgHom ℚ_[p] Kᵥ (AlgebraicClosure Kᵥ))).fieldRange.fixingSubgroup =
      (adjoin ℚ_[p] (Set.range (e ∘ algebraMap K Ω))).fixingSubgroup := by
  ext g
  rw [mem_fixingSubgroup_adjoin_range_iff_of_denseRange K e
    (HeightOneSpectrum.denseRange_algebraMap K _)
    ((e.comp (algebraMap K Ω)).continuous_adicCompletionAlgHom p)
    ((e.comp (algebraMap K Ω)).adicCompletionAlgHom_algebraMap p),
    IntermediateField.mem_fixingSubgroup_iff]
  simp

variable [Normal K Ω] [IsSolvablyClosed Ω]

/-- **The decomposition group at a place of `Ω` as the absolute Galois group of the completion.**
For the place `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` of `Ω` above the place `v` of `K` induced by `e`, the
isomorphism of topological groups `G_{K_v} ≃ D_A` sending `τ` to the automorphism of `Ω` that
`e` intertwines with `ι ∘ τ ∘ ι⁻¹`, where `ι = algebraicClosureEquiv K e`
(`TauCeti.PadicAlgCl.apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply`). -/
def absoluteGaloisGroupEquivDecompositionSubgroup :
    Field.absoluteGaloisGroup Kᵥ ≃ₜ*
      ((integerValuationSubring p).comap e).decompositionSubgroup K :=
  ((algebraicClosureEquiv K e).restrictScalarsAutCongr Kᵥ).trans <|
    ({ MulEquiv.subgroupCongr (fixingSubgroup_fieldRange_algebraicClosureEquiv K e) with
        continuous_toFun := continuous_subtypeVal.subtype_mk _
        continuous_invFun := continuous_subtypeVal.subtype_mk _ } :
      _ ≃ₜ* _).trans (decompositionSubgroupEquiv K e).symm

/-- `decompositionSubgroupEquiv K e` takes the image of `τ ∈ G_{K_v}` in `D_A` to the conjugate
`ι ∘ τ ∘ ι⁻¹`, where `ι = algebraicClosureEquiv K e`. -/
@[simp]
theorem coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup
    (τ : Field.absoluteGaloisGroup Kᵥ) :
    (decompositionSubgroupEquiv K e (absoluteGaloisGroupEquivDecompositionSubgroup K e τ) :
      PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) =
      ((algebraicClosureEquiv K e).restrictScalarsAutCongr Kᵥ τ : _) :=
  congrArg Subtype.val ((decompositionSubgroupEquiv K e).apply_symm_apply _)

/-- The image in `D_A` of `τ ∈ G_{K_v}` acts on `Ω` as `ι ∘ τ ∘ ι⁻¹` acts on `e(Ω)`, where
`ι = algebraicClosureEquiv K e`. -/
@[simp]
theorem apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply
    (τ : Gal(AlgebraicClosure Kᵥ/Kᵥ)) (x : Ω) :
    e ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) x) =
      algebraicClosureEquiv K e (τ ((algebraicClosureEquiv K e).symm (e x))) := by
  rw [← decompositionSubgroupEquiv_apply_apply,
    coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup K e τ]
  exact AlgEquiv.restrictScalarsAutCongr_apply_apply _ (algebraicClosureEquiv K e) τ (e x)

/-- The embedding `ι⁻¹ ∘ e : Ω → K_vᵃˡᵍ` carries the action of `D_A` on `Ω` to the action of
`G_{K_v}` on `K_vᵃˡᵍ`, along `absoluteGaloisGroupEquivDecompositionSubgroup`. -/
theorem toAlgebraicClosureAdicCompletion_absoluteGaloisGroupEquivDecompositionSubgroup_apply
    (τ : Gal(AlgebraicClosure Kᵥ/Kᵥ)) (x : Ω) :
    toAlgebraicClosureAdicCompletion K e
        ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) x) =
      τ (toAlgebraicClosureAdicCompletion K e x) := by
  rw [toAlgebraicClosureAdicCompletion_apply, toAlgebraicClosureAdicCompletion_apply,
    AlgEquiv.symm_apply_eq]
  exact apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τ x

end TauCeti.PadicAlgCl
