/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixingSubgroupModel
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Continuous
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Topology

/-!
# The local Artin map at a place of a solvably closed extension

Let `K` be a number field, `Ω` a solvably closed normal extension of `K`,
`e : Ω →+* ℚ_pᵃˡᵍ` an embedding, and `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` it induces, above the
finite place `v` of `K` induced by `e` on `K`. For `Ω = AlgebraicClosure K`, every place of `Ω`
above `p` is of this form (`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`).

The embedding `e` extends to a continuous `ℚ_p`-embedding `K_v → ℚ_pᵃˡᵍ`
(`RingHom.adicCompletionAlgHom`), over which `ℚ_pᵃˡᵍ` is an algebraic closure of
`K_v`; this gives a `ℚ_p`-isomorphism `ι : K_vᵃˡᵍ ≃ ℚ_pᵃˡᵍ` extending it
(`TauCeti.PadicAlgCl.algebraicClosureEquiv`). Conjugation by `ι` identifies `G_{K_v}` with the
subgroup of `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `ι(K_v)`, which is the subgroup fixing `e(K)` since `K` is
dense in `K_v`; and `TauCeti.PadicAlgCl.decompositionSubgroupEquiv` identifies that subgroup with
the decomposition group `D_A`. The composite is an isomorphism of topological groups
`G_{K_v} ≃ D_A` (`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup`), intertwined
with `e` and `ι`.

Transporting the geometric local Artin map of `K_v` along it gives

```text
Art_A = geometricArtinMapAt K e : K_vˣ →* D_A^ab,
```

with values in the topological abelianization of `D_A`. Its normalization is inherited from
`TauCeti.ClassFieldTheory.geometricArtinMap`: a uniformizer goes to the class of the image of the
inverse of an arithmetic Frobenius lift in `G_{K_v}`
(`TauCeti.ClassFieldTheory.isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer`).

The isomorphism `G_{K_v} ≃ D_A` carries arithmetic Frobenius lifts to elements acting on the
residue field of `A` as `y ↦ y ^ q_v`, with `q_v` the order of the residue field of `K_v`, and the
inertia subgroup of `G_{K_v}` into the inertia group `I_A`. Both are read off on `ℚ_pᵃˡᵍ` from the
roots of unity of order `q_v ^ m - 1`, which a Frobenius lift raises to the `q_v`-th power and an
inertia element fixes (`TauCeti.isArithFrobeniusLift_iff`,
`TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self`,
`TauCeti.PadicAlgCl.isFrob_of_smul_rootOfUnity`). So for a uniformizer `π`, `Art_A(π)` is the
class of `s⁻¹` for such an `s`, and for a unit `u` of the valuation ring of `K_v` (that is,
`v(u) = 1`), `Art_A(u)` is the class of an element of `I_A`.

Conversely, a Frobenius element raises every root of unity of order prime to `p` to the
corresponding power (`ValuationSubring.IsFrob.smul_eq_pow_of_pow_eq_one`), so an element of
`G_{K_v}` whose image in `D_A` acts on the residue field of `A` as `y ↦ y ^ (q_v ^ n)` acts on the
maximal unramified extension of `K_v` as the `n`-th power of its Frobenius.
Since the Artin symbols are exactly the classes with integral unramified coordinate
(`TauCeti.ClassFieldTheory.range_artinMap`), such an element is, up to inverse, the geometric Artin
symbol of an element of normalized additive valuation `n`
(`TauCeti.ClassFieldTheory.exists_normalizedValuation_eq_and_geometricArtinMap_eq`, for any
nonarchimedean local field). Transported to `A`: every `g ∈ D_A` whose inverse acts
as `y ↦ y ^ (q_v ^ n)` has class `Art_A(x)` for some `x` of normalized additive valuation `n`. In
particular every element of `I_A` is the symbol of a unit, and every inverse of a Frobenius element
at `A` is the symbol of a uniformizer.

The statements use the `ℚ_p`-algebra structure on `K_v` given by
`IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver`, activated locally.

## Main definitions

* `TauCeti.PadicAlgCl.algebraicClosureEquiv K e`: a `ℚ_p`-isomorphism `K_vᵃˡᵍ ≃ ℚ_pᵃˡᵍ` extending
  the extension `RingHom.adicCompletionAlgHom` of `e` to `K_v`.
* `TauCeti.PadicAlgCl.toAlgebraicClosureAdicCompletion K e`: the `K`-embedding
  `ι⁻¹ ∘ e : Ω → K_vᵃˡᵍ`.
* `TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup K e`: the isomorphism of
  topological groups `G_{K_v} ≃ D_A`.
* `TauCeti.PadicAlgCl.geometricArtinMapAt K e`: the local Artin map `K_vˣ →* D_A^ab` at the place
  `A`, in the geometric normalization.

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
* `TauCeti.PadicAlgCl.geometricArtinMapAt_eq_mk`: `Art_A(x)` is the class of the image in `D_A` of
  any representative of the geometric local Artin symbol of `x`.
* `TauCeti.PadicAlgCl.residue_absoluteGaloisGroupEquivDecompositionSubgroup_smul_eq_pow`,
  `TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup`: Frobenius
  lifts and inertia in `G_{K_v}` go to Frobenius elements and inertia at `A`.
* `TauCeti.PadicAlgCl.exists_residue_smul_eq_pow_and_geometricArtinMapAt_eq_inv`,
  `TauCeti.PadicAlgCl.exists_mem_inertiaSubgroup_and_geometricArtinMapAt_eq`: `Art_A` sends a
  uniformizer to the class of an inverse Frobenius element at `A`, and a unit of the valuation
  ring of `K_v` (that is, `v(u) = 1`) to the class of an element of `I_A`.
* `TauCeti.PadicAlgCl.restrictMaximalUnramifiedHom_eq_frobenius_pow_of_residue_smul_eq_pow`: an
  element of `G_{K_v}` acting at `A` as `y ↦ y ^ (q_v ^ n)` is an `n`-th Frobenius power on the
  maximal unramified extension.
* `TauCeti.PadicAlgCl.exists_normalizedValuation_eq_and_geometricArtinMapAt_eq`,
  `TauCeti.PadicAlgCl.exists_valuation_eq_one_and_geometricArtinMapAt_eq`,
  `TauCeti.PadicAlgCl.exists_isUniformizer_and_geometricArtinMapAt_eq`: if `g⁻¹` acts at `A` as
  `y ↦ y ^ (q_v ^ n)`, the class of `g` is `Art_A(x)` with `x` of normalized
  additive valuation `n`; elements of `I_A` are
  symbols of units, inverse Frobenius elements symbols of uniformizers.
* `TauCeti.PadicAlgCl.continuous_geometricArtinMapAt`,
  `TauCeti.PadicAlgCl.denseRange_geometricArtinMapAt`: `Art_A` is continuous with dense image.
* `MonoidHom.continuous_topologicalAbelianization_decompositionSubgroup`: every group
  homomorphism `K_vˣ →* D_A^ab` is continuous
  (`MonoidHom.continuous_of_isNonarchimedeanLocalField`).

## Provenance

The construction is the counterpart, for the decomposition groups of `Mathlib`'s valuation subrings
and Tau Ceti's geometric local Artin map, of `New.artinAt` and
`New.IsPlaceOver.denseRange_localArtin`, and the Frobenius and inertia results are those of
`New.IsPlaceOver.exists_isFrob_localArtin_eq_inv` and
`New.IsPlaceOver.exists_mem_inertiaGroup_localArtin_eq`, with converses
`New.IsPlaceOver.exists_localArtin_eq_of_isFrob_pow`,
`New.IsPlaceOver.exists_localArtin_eq_of_mem_inertiaGroup` and
`New.IsPlaceOver.exists_localArtin_eq_of_isFrob`, and the automatic continuity is that of
`New.continuous_hom_locField_units`, in
`grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The map is transported here along
`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` and `AlgEquiv.restrictScalarsAutCongr`; the proofs
are new.
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField PadicAlgCl

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

section Galois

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

end Galois

section FrobeniusInertia

open _root_.ValuativeRel

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- If `τ ∈ G_{K_v}` sends every root of every `X ^ (q_v ^ f) - X`, `f ≠ 0`, to its `n`-th power,
then `ι ∘ τ ∘ ι⁻¹` is an `n`-Frobenius element for the integers of `ℚ_pᵃˡᵍ`. -/
private theorem isFrob_restrictScalarsAutCongr {τ : Field.absoluteGaloisGroup Kᵥ} {n : ℕ}
    (hn : n ≠ 0) (hτ : ∀ (x : AlgebraicClosure Kᵥ) (f : ℕ), f ≠ 0 → x ^ Nat.card 𝓀[Kᵥ] ^ f = x →
      DFunLike.coe (F := Gal(AlgebraicClosure Kᵥ/Kᵥ)) τ x = x ^ n) :
    (integerValuationSubring p).IsFrob (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) n
      ((algebraicClosureEquiv K e).restrictScalarsAutCongr Kᵥ τ :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  have hq := natCard_residueField_eq_pow_inertiaDegree p Kᵥ
  refine isFrob_of_smul_rootOfUnity (inertiaDegree_pos (K := ℚ_[p]) (L := Kᵥ)).ne' hn
    fun m ζ hm hζ ↦ ?_
  rw [← hq] at hζ
  have hx : (algebraicClosureEquiv K e).symm ζ ^ Nat.card 𝓀[Kᵥ] ^ m =
      (algebraicClosureEquiv K e).symm ζ := by
    rw [← map_pow, TauCeti.pow_eq_self_of_pow_sub_one_eq_one (pow_ne_zero m Nat.card_pos.ne') hζ]
  rw [AlgEquiv.smul_def]
  refine (AlgEquiv.restrictScalarsAutCongr_apply_apply _ _ τ ζ).trans ?_
  rw [hτ _ m hm hx, map_pow, AlgEquiv.apply_symm_apply]

/-- If `τ ∈ G_{K_v}` is conjugated by `ι` to an `n`-Frobenius element for the integers of
`ℚ_pᵃˡᵍ`, then `τ` sends every root of every `X ^ (q_v ^ f) - X`, `f ≠ 0`, to its `n`-th power. -/
private theorem apply_eq_pow_of_isFrob_restrictScalarsAutCongr {τ : Field.absoluteGaloisGroup Kᵥ}
    {n : ℕ} (hτ : (integerValuationSubring p).IsFrob (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) n
      ((algebraicClosureEquiv K e).restrictScalarsAutCongr Kᵥ τ :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (x : AlgebraicClosure Kᵥ) (f : ℕ) (hf : f ≠ 0) (hx : x ^ Nat.card 𝓀[Kᵥ] ^ f = x) :
    DFunLike.coe (F := Gal(AlgebraicClosure Kᵥ/Kᵥ)) τ x = x ^ n := by
  rcases eq_or_ne x 0 with rfl | hx0
  · -- a `0`-Frobenius element would send `0` to `1` modulo the maximal ideal
    have hn : n ≠ 0 := by
      rintro rfl
      simpa using TauCeti.PadicAlgCl.isFrob_iff.mp hτ 0 (by simp)
    rw [zero_pow hn]
    exact map_zero (F := Gal(AlgebraicClosure Kᵥ/Kᵥ)) τ
  set ι := algebraicClosureEquiv K e
  have := charP_residueField Kᵥ p
  have hN : (integerValuationSubring p).valuation (Nat.card 𝓀[Kᵥ] ^ f - 1 : ℕ) = 1 :=
    TauCeti.PadicAlgCl.valuation_natCast_eq_one_of_not_dvd (by
      simpa [ringChar.eq 𝓀[Kᵥ] p] using
        IsLocalRing.isUnit_natCast_iff_not_dvd.mp (isUnit_natCast_natCard_pow_sub_one Kᵥ hf))
  have hy : ι x ^ (Nat.card 𝓀[Kᵥ] ^ f - 1) = 1 := by
    rw [← map_pow, TauCeti.pow_sub_one_eq_one_of_pow_eq_self hx0 hx, map_one]
  refine ι.injective (((AlgEquiv.restrictScalarsAutCongr_apply_apply _ _ τ _).trans
    (by rw [ι.symm_apply_apply])).symm.trans ((hτ.smul_eq_pow_of_pow_eq_one _ _ hN hy).trans
      (map_pow ι x n).symm))

variable [Normal K Ω] [IsSolvablyClosed Ω]

/-- **Frobenius lifts go to Frobenius elements at `A`.** The image in `D_A` of an arithmetic
Frobenius lift `τ ∈ G_{K_v}` acts on the residue field of `A` as `y ↦ y ^ q_v`, where `q_v` is the
order of the residue field of `K_v`. -/
theorem residue_absoluteGaloisGroupEquivDecompositionSubgroup_smul_eq_pow
    {τ : Field.absoluteGaloisGroup Kᵥ} (hτ : IsArithFrobeniusLift Kᵥ τ)
    (y : (integerValuationSubring p).comap e) :
    IsLocalRing.residue _ (absoluteGaloisGroupEquivDecompositionSubgroup K e τ • y) =
      IsLocalRing.residue _ y ^ Nat.card 𝓀[Kᵥ] := by
  refine (isFrob_decompositionSubgroupEquiv_iff K e _ _).mp ?_ y
  rw [coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup]
  exact isFrob_restrictScalarsAutCongr K e Nat.card_pos.ne' (isArithFrobeniusLift_iff.mp hτ)

/-- **Inertia goes to inertia.** The image in `D_A` of an element of the inertia subgroup of
`G_{K_v}` lies in the inertia group `I_A`. -/
theorem absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup
    {τ : Field.absoluteGaloisGroup Kᵥ} (hτ : τ ∈ TauCeti.inertiaSubgroup Kᵥ) :
    absoluteGaloisGroupEquivDecompositionSubgroup K e τ ∈
      ((integerValuationSubring p).comap e).inertiaSubgroup K := by
  rw [← decompositionSubgroupEquiv_mem_inertiaGroup_iff,
    coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup,
    ValuationSubring.mem_inertiaGroup_iff]
  exact isFrob_restrictScalarsAutCongr K e one_ne_zero fun x f hf hx ↦ by
    rw [pow_one]
    exact mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hτ x f hf hx

/-- **Frobenius elements at `A` come from Frobenius powers.** If the image in `D_A` of
`τ ∈ G_{K_v}` acts on the residue field of `A` as `y ↦ y ^ (q_v ^ n)`, then `τ` acts on the maximal
unramified extension of `K_v` as the `n`-th power of its arithmetic Frobenius. -/
theorem restrictMaximalUnramifiedHom_eq_frobenius_pow_of_residue_smul_eq_pow
    {τ : Field.absoluteGaloisGroup Kᵥ} {n : ℕ}
    (hτ : ∀ y : (integerValuationSubring p).comap e,
      IsLocalRing.residue _ (absoluteGaloisGroupEquivDecompositionSubgroup K e τ • y) =
        IsLocalRing.residue _ y ^ Nat.card 𝓀[Kᵥ] ^ n) :
    restrictMaximalUnramifiedHom Kᵥ τ =
      maximalUnramifiedFrobenius Kᵥ (AlgebraicClosure Kᵥ) ^ n := by
  refine restrictMaximalUnramifiedHom_eq_frobenius_pow_iff.mpr
    (apply_eq_pow_of_isFrob_restrictScalarsAutCongr K e ?_)
  rw [← coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup]
  exact (isFrob_decompositionSubgroupEquiv_iff K e _ _).mpr hτ

end FrobeniusInertia

section ArtinMap

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsSolvablyClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- **The local Artin map at a place of `Ω`.** For the place `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` of `Ω` above
the place `v` of `K` induced by `e`, the homomorphism `Art_A : K_vˣ →* D_A^ab` into the topological
abelianization of the decomposition group: the geometric local Artin map of `K_v`
(`TauCeti.ClassFieldTheory.geometricArtinMap`) transported along
`TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup K e`. -/
def geometricArtinMapAt : (Kᵥ)ˣ →*
    TopologicalAbelianization (((integerValuationSubring p).comap e).decompositionSubgroup K) :=
  ((absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr :
    _ →* _).comp (ClassFieldTheory.geometricArtinMap Kᵥ)

/-- `Art_A(x)` is the image of the geometric local Artin symbol of `x` under the isomorphism
`G_{K_v}^ab ≃ D_A^ab` induced by `absoluteGaloisGroupEquivDecompositionSubgroup K e`. -/
@[simp]
theorem geometricArtinMapAt_apply (x : (Kᵥ)ˣ) :
    geometricArtinMapAt K e x = (absoluteGaloisGroupEquivDecompositionSubgroup K e
      ).topologicalAbelianizationCongr (ClassFieldTheory.geometricArtinMap Kᵥ x) := by
  rw [geometricArtinMapAt, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

/-- `Art_A(x)` is the class of the image in `D_A` of any representative `τ ∈ G_{K_v}` of the
geometric local Artin symbol of `x`. -/
theorem geometricArtinMapAt_eq_mk {x : (Kᵥ)ˣ} {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ x) :
    geometricArtinMapAt K e x =
      (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : TopologicalAbelianization _) := by
  rw [geometricArtinMapAt_apply, ← hτ]
  exact ContinuousMulEquiv.topologicalAbelianizationCongr_mk _ τ

/-- A representative of the transported local Artin symbol represents the original symbol
before transport. -/
theorem geometricArtinMapAt_eq_mk_iff {x : Kᵥˣ} {τ : Field.absoluteGaloisGroup Kᵥ} :
    geometricArtinMapAt K e x =
      (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : TopologicalAbelianization _) ↔
      (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
        ClassFieldTheory.geometricArtinMap Kᵥ x := by
  rw [geometricArtinMapAt_apply, ← ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
  exact (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr
    |>.injective.eq_iff.trans eq_comm

/-- The local Artin map at a place of `Ω` is continuous. -/
theorem continuous_geometricArtinMapAt : Continuous (geometricArtinMapAt K e) :=
  (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr.continuous.comp
    (ClassFieldTheory.continuous_geometricArtinMap Kᵥ)

/-- The local Artin map at a place of `Ω` has dense image. -/
theorem denseRange_geometricArtinMapAt : DenseRange (geometricArtinMapAt K e) :=
  let j := (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr
  j.surjective.denseRange.comp (ClassFieldTheory.denseRange_geometricArtinMap Kᵥ) j.continuous

omit [IsSolvablyClosed Ω] in
/-- **Automatic continuity at a place.** Every group homomorphism `K_vˣ →* D_A^ab` is continuous,
for any normal extension `Ω` of `K`, solvably closed or not. -/
theorem _root_.MonoidHom.continuous_topologicalAbelianization_decompositionSubgroup
    (f : (Kᵥ)ˣ →* TopologicalAbelianization
      (((integerValuationSubring p).comap e).decompositionSubgroup K)) :
    Continuous f :=
  f.continuous_of_isNonarchimedeanLocalField

open _root_.ValuativeRel in
/-- **Uniformizers go to inverse Frobenius elements.** For a uniformizer `π` of `K_v`, `Art_A(π)`
is the class of `s⁻¹` for some `s ∈ D_A` acting on the residue field of `A` as `y ↦ y ^ q_v`,
where `q_v` is the order of the residue field of `K_v`. -/
theorem exists_residue_smul_eq_pow_and_geometricArtinMapAt_eq_inv {π : (Kᵥ)ˣ}
    (hπ : IsUniformizer Kᵥ π) :
    ∃ s : ((integerValuationSubring p).comap e).decompositionSubgroup K,
      (∀ y : (integerValuationSubring p).comap e,
        IsLocalRing.residue _ (s • y) = IsLocalRing.residue _ y ^ Nat.card 𝓀[Kᵥ]) ∧
      geometricArtinMapAt K e π = (s⁻¹ : TopologicalAbelianization _) := by
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.geometricArtinMap Kᵥ π)
  refine ⟨absoluteGaloisGroupEquivDecompositionSubgroup K e τ⁻¹,
    residue_absoluteGaloisGroupEquivDecompositionSubgroup_smul_eq_pow K e
      (ClassFieldTheory.isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer Kᵥ hπ τ hτ),
    ?_⟩
  rw [map_inv, QuotientGroup.mk_inv, inv_inv]
  exact geometricArtinMapAt_eq_mk K e hτ

/-- **Units go into inertia.** For a unit `u` of the valuation ring of `K_v` (that is, `v(u) = 1`),
`Art_A(u)` is the class of an element of the inertia group `I_A`. -/
theorem exists_mem_inertiaSubgroup_and_geometricArtinMapAt_eq {u : (Kᵥ)ˣ}
    (hu : ValuativeRel.valuation Kᵥ (u : Kᵥ) = 1) :
    ∃ g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K,
      geometricArtinMapAt K e u = (g : TopologicalAbelianization _) := by
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.geometricArtinMap Kᵥ u)
  exact ⟨_, absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup K e
    (ClassFieldTheory.mem_inertiaSubgroup_of_mk_eq_geometricArtinMap Kᵥ u hu τ hτ),
    geometricArtinMapAt_eq_mk K e hτ⟩

open _root_.ValuativeRel in
/-- **Inverse Frobenius elements are Artin symbols.** If `g ∈ D_A` is such that `g⁻¹` acts on the
residue field of `A` as `y ↦ y ^ (q_v ^ n)`, then the class of `g` is `Art_A(x)` for some `x ∈ K_vˣ`
of normalized additive valuation `n`. -/
theorem exists_normalizedValuation_eq_and_geometricArtinMapAt_eq
    {g : ((integerValuationSubring p).comap e).decompositionSubgroup K} {n : ℕ}
    (hg : ∀ y : (integerValuationSubring p).comap e,
      IsLocalRing.residue _ (g⁻¹ • y) = IsLocalRing.residue _ y ^ Nat.card 𝓀[Kᵥ] ^ n) :
    ∃ x : (Kᵥ)ˣ, normalizedValuation Kᵥ x = Multiplicative.ofAdd (n : ℤ) ∧
      geometricArtinMapAt K e x = (g : TopologicalAbelianization _) := by
  set τ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).symm g
  have hτ := restrictMaximalUnramifiedHom_eq_frobenius_pow_of_residue_smul_eq_pow K e (τ := τ⁻¹)
    (by simpa [τ] using hg)
  obtain ⟨x, hx, hx'⟩ := ClassFieldTheory.exists_normalizedValuation_eq_and_geometricArtinMap_eq
    Kᵥ (σ := τ) (n := n) (by rwa [zpow_natCast])
  exact ⟨x, hx, (geometricArtinMapAt_eq_mk K e hx'.symm).trans (by simp [τ])⟩

/-- **Inertia is the image of the units.** Every element of the inertia group `I_A` has class
`Art_A(u)` for some unit `u` of the valuation ring of `K_v` (that is, `v(u) = 1`). -/
theorem exists_valuation_eq_one_and_geometricArtinMapAt_eq
    {g : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hg : g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K) :
    ∃ u : (Kᵥ)ˣ, ValuativeRel.valuation Kᵥ (u : Kᵥ) = 1 ∧
      geometricArtinMapAt K e u = (g : TopologicalAbelianization _) := by
  obtain ⟨u, hu, hu'⟩ := exists_normalizedValuation_eq_and_geometricArtinMapAt_eq K e (n := 0)
    (g := g) fun y ↦ by
      rw [pow_zero, pow_one]
      exact (ValuationSubring.mem_inertiaSubgroup_iff _ _).mp (inv_mem hg) y
  exact ⟨u, (normalizedValuation_eq_one_iff u).mp (by simpa using hu), hu'⟩

open _root_.ValuativeRel in
/-- **Inverse Frobenius elements are symbols of uniformizers.** If `g ∈ D_A` is such that `g⁻¹`
acts on the residue field of `A` as `y ↦ y ^ q_v`, then the class of `g` is `Art_A(π)` for some
uniformizer `π` of `K_v`. -/
theorem exists_isUniformizer_and_geometricArtinMapAt_eq
    {g : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hg : ∀ y : (integerValuationSubring p).comap e,
      IsLocalRing.residue _ (g⁻¹ • y) = IsLocalRing.residue _ y ^ Nat.card 𝓀[Kᵥ]) :
    ∃ π : (Kᵥ)ˣ, IsUniformizer Kᵥ π ∧
      geometricArtinMapAt K e π = (g : TopologicalAbelianization _) := by
  obtain ⟨π, hπ, hπ'⟩ := exists_normalizedValuation_eq_and_geometricArtinMapAt_eq K e (n := 1)
    (g := g) (by simpa using hg)
  exact ⟨π, (isUniformizer_def π).mpr (by simpa using hπ), hπ'⟩

end ArtinMap

end TauCeti.PadicAlgCl
