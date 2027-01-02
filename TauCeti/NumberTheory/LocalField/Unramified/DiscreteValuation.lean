/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
public import TauCeti.Topology.Algebra.ValuativeRel.Completion
import TauCeti.Algebra.Algebra.Hom
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Discreteness, uniformizers, and closed embedding of `Breve E`

The maximal unramified extension `E^{ur}` and its completion `Breve E` have the same value group
as the base local field `E`. Consequently their valuations are discrete of rank one, `𝒪[E^{ur}]`
and `𝒪[Breve E]` are Henselian discrete valuation rings, `𝒪[Breve E]` is `𝓂[Breve E]`-adically
complete, every uniformizer of `E` remains a uniformizer of `Breve E` (and in particular is not a
square in `Breve E`), and `E` embeds into `Breve E` as a closed subfield.

Every element of the maximal unramified extension lies in a finite unramified subextension, where
the normalized valuation has the same image as that of `E`. Completion adds no values, by
`UniformSpace.Completion.exists_coe_veq`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.mapValueGroupWithZero_unramified_surjective`,
  `TauCeti.MaxUnramifiedCompletion.mapValueGroupWithZero_breve_surjective`: `E^{ur}` and `Breve E`
  have the same value group as `E`.
* `TauCeti.MaxUnramifiedCompletion.unramifiedIsDiscreteValuationRing`,
  `TauCeti.MaxUnramifiedCompletion.breveIsDiscreteValuationRing`,
  `TauCeti.MaxUnramifiedCompletion.unramifiedHenselianLocalRing`,
  `TauCeti.MaxUnramifiedCompletion.breveIsAdicComplete`,
  `TauCeti.MaxUnramifiedCompletion.breveHenselianLocalRing`: `𝒪[E^{ur}]` and `𝒪[Breve E]` are
  Henselian discrete valuation rings, and `𝒪[Breve E]` is adically complete.
* `TauCeti.MaxUnramifiedCompletion.isUniformizer_algebraMap`,
  `Irreducible.isUniformizer_algebraMap_breve`, `Irreducible.algebraMap_breve_ne_zero`,
  `Irreducible.valuation_algebraMap_breve_lt_one`,
  `Irreducible.not_isSquare_algebraMap_breve`: uniformizers of `E` remain uniformizers of `Breve E`,
  so they are nonzero of valuation less than `1` there, and are not squares in `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.discreteNormalization_algebraMap_of_irreducible`: a uniformizer
  of `E` has normalized valuation `exp (-1)` in `Breve E`.
* `Irreducible.isLocalizationAway_breve`: inverting a uniformizer of `E` in `𝒪[Breve E]` gives
  `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.normalizedValuation_algebraMap_of_isUniformizer`: uniformizers
  of `E` have normalized valuation `1` in `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.isUniformizer_algHom`: an embedding of an extension `E'/E` of
  nonarchimedean local fields into `Breve E` sends uniformizers to uniformizers.
* `Units.normalizedValuation_algebraMap_breve`: the normalized valuation of `Breve E` extends that
  of `E`.
* `TauCeti.MaxUnramifiedCompletion.isClosedEmbedding_algebraMap`: `algebraMap E (Breve E)` is a
  closed embedding.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter III, §5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §1.1.
-/

public section

open ValuativeRel UniformSpace IntermediateField

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The maximal unramified extension has no values beyond those of the base field. -/
theorem exists_algebraMap_veq (x : Unramified E) :
    ∃ r : E, algebraMap E (Unramified E) r =ᵥ x := by
  obtain ⟨f, _, hxf⟩ := mem_maximalUnramifiedExtension_iff.mp x.property
  let L := unramifiedExtension E (AlgebraicClosure E) f
  let := finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) L
  let := finiteIntermediateFieldTopology E (AlgebraicClosure E) L
  have := finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) L
  have := finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) L
  have : IsUnramified E L := isUnramified_unramifiedExtension
  let y : L := ⟨x, hxf⟩
  obtain ⟨r, hv⟩ := exists_algebraMap_veq_of_isUnramified (K := E) y
  let j : L →ₐ[E] Unramified E :=
    inclusion (unramifiedExtension_le_maximalUnramifiedExtension E (AlgebraicClosure E) f)
  let := j.toAlgebra
  have := j.valuativeExtension
  -- The structure map for `j.toAlgebra` is `j` itself.
  have h : j (algebraMap E L r) =ᵥ j y :=
    (ValuativeExtension.veq_iff_veq (A := L) (B := Unramified E)).mpr hv
  have hjy : j y = x := Subtype.ext (IntermediateField.coe_inclusion _ _)
  rw [j.commutes, hjy] at h
  exact ⟨r, h⟩

/-- The map on value groups from the base field to its maximal unramified extension is onto. -/
theorem mapValueGroupWithZero_unramified_surjective :
    Function.Surjective (ValuativeExtension.mapValueGroupWithZero E (Unramified E)) :=
  ValuativeExtension.mapValueGroupWithZero_surjective_of_forall_exists_veq exists_algebraMap_veq

/-- The valuation of the maximal unramified extension is nontrivial. -/
instance unramifiedIsNontrivial : IsNontrivial (Unramified E) :=
  .of_valuativeExtension E

/-- The valuation of the maximal unramified extension is discrete. -/
instance unramifiedIsDiscrete : IsDiscrete (Unramified E) :=
  .of_surjective_mapValueGroupWithZero mapValueGroupWithZero_unramified_surjective

/-- The valuation of the maximal unramified extension has rank at most one. -/
instance unramifiedIsRankLeOne : IsRankLeOne (Unramified E) :=
  .of_surjective_mapValueGroupWithZero mapValueGroupWithZero_unramified_surjective

/-- The valuation ring `𝒪[E^{ur}]` is a discrete valuation ring. -/
instance unramifiedIsDiscreteValuationRing : IsDiscreteValuationRing 𝒪[Unramified E] :=
  ValuativeExtension.isDiscreteValuationRing_of_surjective_mapValueGroupWithZero
    mapValueGroupWithZero_unramified_surjective

/-- The valuation ring `𝒪[E^{ur}]` is a Henselian local ring, since it is integral over `𝒪[E]`. -/
instance unramifiedHenselianLocalRing : HenselianLocalRing 𝒪[Unramified E] :=
  henselianLocalRing_integer_of_isAlgebraic E (Unramified E)

/-- Completion of the maximal unramified extension still introduces no new values. -/
theorem mapValueGroupWithZero_breve_surjective :
    Function.Surjective (ValuativeExtension.mapValueGroupWithZero E (Breve E)) := by
  apply ValuativeExtension.mapValueGroupWithZero_surjective_of_forall_exists_veq
  intro x
  obtain ⟨y, hy⟩ := Completion.exists_coe_veq x
  obtain ⟨r, hr⟩ := exists_algebraMap_veq y
  refine ⟨r, ?_⟩
  rw [Completion.algebraMap_def]
  exact (Completion.coe_veq_coe_iff.mpr hr).trans hy

/-- The valuation ring `𝒪[Breve E]` is a discrete valuation ring. -/
instance breveIsDiscreteValuationRing : IsDiscreteValuationRing 𝒪[Breve E] :=
  Completion.isDiscreteValuationRing_integer (K := Unramified E)

/-- The valuation ring `𝒪[Breve E]` is `𝓂[Breve E]`-adically complete. -/
instance breveIsAdicComplete : IsAdicComplete 𝓂[Breve E] 𝒪[Breve E] :=
  Completion.isAdicComplete_maximalIdeal_integer (K := Unramified E)

variable (E) in
/-- The valuation ring `𝒪[Breve E]` is a Henselian local ring. -/
theorem breveHenselianLocalRing : HenselianLocalRing 𝒪[Breve E] :=
  inferInstance

/-- The two algebra structures of `Breve E` over `𝒪[E]` and `𝒪[Breve E]` are compatible. This is a
case of `Valuation.HasExtension.instIsScalarTowerInteger`, stated separately, since instance search
does not find it within its limits. -/
instance breve_isScalarTower_integer : IsScalarTower 𝒪[E] 𝒪[Breve E] (Breve E) :=
  Valuation.HasExtension.instIsScalarTowerInteger (vR := valuation E) (vA := valuation (Breve E))

variable (E) in
/-- The maximal ideal of `𝒪[E]` generates the maximal ideal of `𝒪[Breve E]`. -/
@[simp]
theorem map_maximalIdeal_breve :
    𝓂[E].map (algebraMap 𝒪[E] 𝒪[Breve E]) = 𝓂[Breve E] :=
  ValuativeExtension.map_maximalIdeal_eq_of_surjective_mapValueGroupWithZero
    mapValueGroupWithZero_breve_surjective

/-- The map `E → Breve E` on an element of `𝒪[E]` is the inclusion of its image in `𝒪[Breve E]`. -/
-- Not a `simp` lemma: with the whole library imported, simplifying its left-hand side times out in
-- the search for the semiring structure of `𝒪[Breve E]`.
theorem algebraMap_algebraMap_integer_breve (x : 𝒪[E]) :
    algebraMap 𝒪[Breve E] (Breve E) (algebraMap 𝒪[E] 𝒪[Breve E] x) = algebraMap E (Breve E) x :=
  (Algebra.algebraMap_ofSubsemiring_apply _ _).trans (Valuation.HasExtension.val_algebraMap _)

/-- An element of `E` is integral if and only if its image in `Breve E` is integral. -/
@[simp]
theorem algebraMap_mem_integer_breve_iff {x : E} :
    algebraMap E (Breve E) x ∈ 𝒪[Breve E] ↔ x ∈ 𝒪[E] := by
  simpa only [Valuation.mem_integer_iff] using
    Valuation.HasExtension.val_map_le_one_iff (valuation E) (valuation (Breve E)) x

/-- An element of `𝒪[E]` is irreducible if and only if its image in `𝒪[Breve E]` is irreducible. -/
@[simp]
theorem irreducible_algebraMap_integer_breve_iff {π : 𝒪[E]} :
    Irreducible (algebraMap 𝒪[E] 𝒪[Breve E] π) ↔ Irreducible π :=
  ValuativeExtension.irreducible_algebraMap_integer_iff_of_surjective_mapValueGroupWithZero
    mapValueGroupWithZero_breve_surjective

/-- The image in `Breve E` of an irreducible element of `𝒪[E]` is a uniformizer of `Breve E`. -/
theorem _root_.Irreducible.isUniformizer_algebraMap_breve {π : 𝒪[E]} (hπ : Irreducible π) :
    (valuation (Breve E)).IsUniformizer (algebraMap E (Breve E) (π : E)) :=
  hπ.isUniformizer_algebraMap_of_surjective_mapValueGroupWithZero
    mapValueGroupWithZero_breve_surjective

/-- A unit `π : Eˣ` is a uniformizer of `E` if and only if its image in `Breve E` is a uniformizer
for the canonical valuation of `Breve E`. -/
theorem isUniformizer_algebraMap_iff {π : Eˣ} :
    (valuation (Breve E)).IsUniformizer (algebraMap E (Breve E) (π : E)) ↔ IsUniformizer E π := by
  refine ⟨fun hπ ↦ ?_, fun hπ ↦ ?_⟩
  · have hπ1 : valuation E (π : E) ≤ 1 :=
      (ValuativeExtension.valuation_algebraMap_le_one_iff (π : E)).1 hπ.val_lt_one.le
    let ϖ : 𝒪[E] := ⟨(π : E), hπ1⟩
    have hϖB : (valuation (Breve E)).IsUniformizer (algebraMap 𝒪[E] 𝒪[Breve E] ϖ : Breve E) := by
      rwa [Valuation.HasExtension.val_algebraMap]
    exact (isUniformizer_iff_exists_irreducible E π).2
      ⟨ϖ, irreducible_algebraMap_integer_breve_iff.1
        ((isUniformizer_valuation_coe_iff (K := Breve E)).1 hϖB), rfl⟩
  · obtain ⟨ϖ, hϖ, hϖπ⟩ := (isUniformizer_iff_exists_irreducible E π).1 hπ
    exact hϖπ ▸ hϖ.isUniformizer_algebraMap_breve

/-- **Every uniformizer of `E` remains a uniformizer of `Breve E`.** -/
theorem isUniformizer_algebraMap {π : Eˣ} (hπ : IsUniformizer E π) :
    (valuation (Breve E)).IsUniformizer (algebraMap E (Breve E) (π : E)) :=
  isUniformizer_algebraMap_iff.2 hπ

/-- A uniformizer of `E` has normalized valuation `exp (-1)` in `Breve E`. -/
theorem discreteNormalization_algebraMap_of_irreducible {π : 𝒪[E]} (hπ : Irreducible π) :
    (valuation (Breve E)).discreteNormalization (algebraMap E (Breve E) π) = WithZero.exp (-1) :=
  hπ.isUniformizer_algebraMap_breve.discreteNormalization_eq_exp_neg_one

/-- A uniformizer of `E` does not have normalized valuation `1` in `Breve E`. -/
theorem discreteNormalization_algebraMap_ne_one_of_irreducible {π : 𝒪[E]} (hπ : Irreducible π) :
    (valuation (Breve E)).discreteNormalization (algebraMap E (Breve E) π) ≠ 1 := by
  simp [discreteNormalization_algebraMap_of_irreducible hπ, ← WithZero.exp_zero]

variable (E) in
/-- The canonical map `E → E^{ur}` is a topological embedding. -/
theorem isEmbedding_algebraMap_unramified :
    Topology.IsEmbedding (algebraMap E (Unramified E)) :=
  isEmbedding_algebraMap_of_coinitial E (Unramified E) fun _ hy ↦
    ValuativeExtension.exists_ne_zero_vle_of_surjective_mapValueGroupWithZero
      mapValueGroupWithZero_unramified_surjective hy

variable (E) in
/-- **The base local field `E` embeds into `Breve E` as a closed subfield.** -/
theorem isClosedEmbedding_algebraMap :
    Topology.IsClosedEmbedding (algebraMap E (Breve E)) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace E
  have := isUniformAddGroup_of_addCommGroup (G := E)
  exact isClosedEmbedding_algebraMap_of_coinitial E (Breve E) fun _ hy ↦
    ValuativeExtension.exists_ne_zero_vle_of_surjective_mapValueGroupWithZero
      mapValueGroupWithZero_breve_surjective hy

/-- The uniformizers of `E` have normalized valuation `1` in `Breve E`. -/
theorem normalizedValuation_algebraMap_of_isUniformizer {π : Eˣ} (hπ : IsUniformizer E π) :
    (valuation (Breve E)).normalizedValuation
      (Units.map (algebraMap E (Breve E) : E →* Breve E) π) = .ofAdd 1 := by
  rw [Valuation.normalizedValuation_eq_ofAdd_one_iff, Units.coe_map, MonoidHom.coe_ofClass]
  exact isUniformizer_algebraMap hπ

/-- An embedding over `E` of an extension `E'` of `E` into `Breve E` sends uniformizers to
uniformizers. Such an extension is unramified. -/
theorem isUniformizer_algHom {E' : Type*} [Field E'] [ValuativeRel E'] [TopologicalSpace E']
    [IsNonarchimedeanLocalField E'] [Algebra E E'] [ValuativeExtension E E']
    (ι : E' →ₐ[E] Breve E) {π : E'ˣ} (hπ : IsUniformizer E' π) :
    (valuation (Breve E)).IsUniformizer (ι π) := by
  have := finite_of_valuativeExtension E E'
  let _ := ι.toAlgebra
  have : ValuativeExtension E' (Breve E) := ι.valuativeExtension
  have : IsScalarTower E E' (Breve E) := .of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (isUniformizer_iff_exists_irreducible E' π).1 hπ
  rw [← ι.algebraMap_toAlgebra_apply, ← hϖπ]
  exact hϖ.isUniformizer_algebraMap_of_surjective_mapValueGroupWithZero
    (ValuativeExtension.mapValueGroupWithZero_surjective_of_isScalarTower E
      mapValueGroupWithZero_breve_surjective)

/-- The normalized valuation of `Breve E` extends the normalized valuation of `E`. -/
@[simp]
theorem _root_.Units.normalizedValuation_algebraMap_breve (x : Eˣ) :
    (valuation (Breve E)).normalizedValuation
      (Units.map (algebraMap E (Breve E) : E →* Breve E) x) = normalizedValuation E x := by
  -- The uniformizers of `E` generate `Eˣ`, and both sides send each of them to `1`.
  refine DFunLike.congr_fun (monoidHom_ext_of_isUniformizer
    (f := (valuation (Breve E)).normalizedValuation.comp
      (Units.map (algebraMap E (Breve E) : E →* Breve E))) fun π hπ ↦ ?_) x
  rw [MonoidHom.comp_apply, normalizedValuation_algebraMap_of_isUniformizer hπ,
    (isUniformizer_def π).mp hπ]

end TauCeti.MaxUnramifiedCompletion

open TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- A uniformizer of the base field remains a uniformizer in the completed maximal
unramified extension, expressed as irreducibility in its valuation ring. -/
theorem Irreducible.algebraMap_integer_breve {π : 𝒪[E]} (hπ : Irreducible π) :
    Irreducible (algebraMap 𝒪[E] 𝒪[Breve E] π) :=
  hπ.algebraMap_integer_of_surjective_mapValueGroupWithZero mapValueGroupWithZero_breve_surjective

/-- The image in `Breve E` of a uniformizer of `E` is nonzero. -/
theorem Irreducible.algebraMap_breve_ne_zero {π : 𝒪[E]} (hπ : Irreducible π) :
    algebraMap E (Breve E) (π : E) ≠ 0 := by
  simpa using hπ.ne_zero

/-- Inverting a uniformizer of `E` in the ring of integers of `Breve E` gives `Breve E`. -/
theorem Irreducible.isLocalizationAway_breve {π : 𝒪[E]} (hπ : Irreducible π) :
    IsLocalization.Away (algebraMap 𝒪[E] 𝒪[Breve E] π) (Breve E) :=
  hπ.algebraMap_integer_breve.isLocalizationAway_fractionRing

/-- The image in `Breve E` of a uniformizer of `E` has valuation less than `1`. -/
theorem Irreducible.valuation_algebraMap_breve_lt_one {π : 𝒪[E]} (hπ : Irreducible π) :
    valuation (Breve E) (algebraMap E (Breve E) (π : E)) < 1 :=
  (Valuation.HasExtension.val_map_lt_one_iff (valuation E) _ _).2
    (Valuation.integer.v_irreducible_lt_one hπ)

/-- No uniformizer `π` of `𝒪[E]` is a square in `Breve E`, since `Breve E` has ramification index
`1` over `E`. -/
theorem Irreducible.not_isSquare_algebraMap_breve {π : 𝒪[E]} (hπ : Irreducible π) :
    ¬ IsSquare (algebraMap E (Breve E) (π : E)) := by
  rintro ⟨z, hz⟩
  have hz1 : valuation (Breve E) z ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 ?_
    rw [← map_pow, sq, ← hz, ← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E))]
    exact (algebraMap 𝒪[E] 𝒪[Breve E] π).property
  let z₀ : 𝒪[Breve E] := ⟨z, hz1⟩
  have hsq : algebraMap 𝒪[E] 𝒪[Breve E] π = z₀ * z₀ :=
    Subtype.ext (by simpa [z₀, Valuation.HasExtension.val_algebraMap] using hz)
  exact hπ.algebraMap_integer_breve.not_isSquare ⟨z₀, hsq⟩
