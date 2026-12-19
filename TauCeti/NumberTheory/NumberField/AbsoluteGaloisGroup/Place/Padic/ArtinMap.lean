/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixingSubgroupModel
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Norm
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
import TauCeti.NumberTheory.Padics.Basic

/-!
# The local Artin map at a place of an algebraic closure

Let `K` be a number field, `Ω` an algebraically closed normal extension of `K`,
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
(`TauCeti.ClassFieldTheory.isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer`). The
comparison with Frobenius elements at `A` is not made here.

The statements use the `ℚ_p`-algebra structure on `K_v` given by
`IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver`, activated locally.

## Main definitions

* `TauCeti.PadicAlgCl.algebraicClosureEquiv K e`: a `ℚ_p`-isomorphism `K_vᵃˡᵍ ≃ ℚ_pᵃˡᵍ` extending
  the extension `RingHom.adicCompletionAlgHom` of `e` to `K_v`.
* `TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup K e`: the isomorphism of
  topological groups `G_{K_v} ≃ D_A`.
* `TauCeti.PadicAlgCl.geometricArtinMapAt K e`: the local Artin map `K_vˣ →* D_A^ab` at the place
  `A`, in the geometric normalization.

## Main results

* `TauCeti.PadicAlgCl.fixingSubgroup_fieldRange_algebraicClosureEquiv`: the subgroup of
  `Gal(ℚ_pᵃˡᵍ/ℚ_p)` fixing `ι(K_v)` is the subgroup fixing `e(K)`.
* `TauCeti.PadicAlgCl.apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply`: the image of
  `τ ∈ G_{K_v}` in `D_A` acts on `Ω` as `ι ∘ τ ∘ ι⁻¹` acts on `e(Ω)`.
* `TauCeti.PadicAlgCl.geometricArtinMapAt_eq_mk`: `Art_A(x)` is the class of the image in `D_A` of
  any representative of the geometric local Artin symbol of `x`.
* `TauCeti.PadicAlgCl.continuous_geometricArtinMapAt`,
  `TauCeti.PadicAlgCl.denseRange_geometricArtinMapAt`: `Art_A` is continuous with dense image.

## Provenance

The construction is the counterpart, for the decomposition groups of `Mathlib`'s valuation subrings
and Tau Ceti's geometric local Artin map, of `New.artinAt` and
`New.IsPlaceOver.denseRange_localArtin` in `grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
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

variable [Normal K Ω] [IsAlgClosed Ω]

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

end Galois

section ArtinMap

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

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
  rw [geometricArtinMapAt, MonoidHom.comp_apply]
  rfl

/-- `Art_A(x)` is the class of the image in `D_A` of any representative `τ ∈ G_{K_v}` of the
geometric local Artin symbol of `x`. -/
theorem geometricArtinMapAt_eq_mk {x : (Kᵥ)ˣ} {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ x) :
    geometricArtinMapAt K e x =
      (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : TopologicalAbelianization _) := by
  rw [geometricArtinMapAt_apply, ← hτ]
  exact ContinuousMulEquiv.topologicalAbelianizationCongr_mk _ τ

/-- The local Artin map at a place of `Ω` is continuous. -/
theorem continuous_geometricArtinMapAt : Continuous (geometricArtinMapAt K e) :=
  (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr.continuous.comp
    (ClassFieldTheory.continuous_geometricArtinMap Kᵥ)

/-- The local Artin map at a place of `Ω` has dense image. -/
theorem denseRange_geometricArtinMapAt : DenseRange (geometricArtinMapAt K e) :=
  let j := (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr
  j.surjective.denseRange.comp (ClassFieldTheory.denseRange_geometricArtinMap Kᵥ) j.continuous

end ArtinMap

end TauCeti.PadicAlgCl
