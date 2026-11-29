/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Inverse
import TauCeti.NumberTheory.LFunctions.Grossencharacter.Compatibility
import TauCeti.NumberTheory.LFunctions.Grossencharacter.Conductor
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.RingTheory.RootsOfUnity.Complex
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Hecke's angular Größencharaktere of `ℚ(i)`

Let `F` be a fourth cyclotomic extension of `ℚ`, so that `F ≅ ℚ(i)` has ring of integers `ℤ[i]`,
class number `1`, unit group `{±1, ±i}` of order `4`, no real places, and a unique complex place
`w`. For each integer `k`, Hecke attached to `F` an unramified unitary Größencharakter sending a
nonzero principal ideal `(α)` to

`(τ α / conj (τ α)) ^ (2 * k) = (τ α / ‖τ α‖) ^ (4 * k)`,

where `τ = w.embedding : F →+* ℂ` is the chosen complex embedding of `w`. Modifying the generator
`α` by a unit `u ∈ (𝓞 F)ˣ` multiplies `τ α` by a fourth root of unity, on which
`z ↦ (z / conj z) ^ (2 * k) = z ^ (4 * k)` is trivial, so the ideal value depends only on `(α)`.

On the idele class group `C_F = 𝔸_F^× / F^×`, every class has a representative in the open
everywhere-unramified subgroup `U = ∏_v 𝒪_v^× × F_∞^×` because `𝓞 F` is a principal ideal domain,
and `U ∩ F^× = (𝓞 F)ˣ` consists of the fourth roots of unity. Sending `y ∈ U` to
`(z / ‖z‖) ^ (-4 * k)` at the complex coordinate `z` of `y` therefore descends to a continuous
unramified character of `C_F`, which `Grossencharacter.mkOfFiniteConductor` presents at
`Modulus.one F`.

Because the idelic archimedean component is the **inverse** of the ideal-side monomial,
`angularGrossencharacter F k` has algebraic exponent `-2 * k` at `w.embedding` and `2 * k` at
`conj w.embedding`. The two conjugate exponents sum to `0` (the character is unitary, with
`idealShift = 0`) and differ by `-4 * k` (the complex angular frequency); Hecke's unit relation
(`Grossencharacter.compatibility_inv`) reads off the principal-ideal value
`(τ α / conj (τ α)) ^ (2 * k)` from these exponents. For `k ≠ 0`, `angularGrossencharacter F k`
has infinite order and admits no ray-class presentation at any modulus. The explicit evaluation at
`(2 + i)` and absence of pure imaginary norm twists are developed in
`TauCeti.NumberTheory.LFunctions.Grossencharacter.Angular.NormTwist`.

## Main definitions

* `TauCeti.LFunctions.angularGrossencharacter`: Hecke's unramified angular Größencharakter of `F`
  of index `k : ℤ`, presented at `Modulus.one F`.

## Main results

* `TauCeti.LFunctions.exists_angularGrossencharacter`: existence of the presentation with exponent
  `-2 * k` at an embedding `τ` and principal-ideal values `(τ α / conj (τ α)) ^ (2 * k)`.
* `TauCeti.LFunctions.eq_angularGrossencharacter_iff`: uniqueness criterion identifying any
  unramified presentation with `angularGrossencharacter F k` by its exponents at `w.embedding` and
  `conj w.embedding`.
* `TauCeti.LFunctions.eq_angularGrossencharacter_of_infinityType_of_unitaryWeight`: identification
  of any unramified presentation satisfying `χ.infinityType τ = -(2 * k)` and the principal-ideal
  formula `(τ α / conj (τ α)) ^ (2 * k)` with `angularGrossencharacter F k` or
  `angularGrossencharacter F (-k)`.
* `TauCeti.LFunctions.toHeckeCharacter_angularGrossencharacter_ideleCongruenceToClassHom`: explicit
  evaluation of the presented Hecke character on everywhere-unramified congruence representatives.
* `TauCeti.LFunctions.unitaryWeight_angularGrossencharacter_span_singleton_eq_inv_prod`,
  `TauCeti.LFunctions.unitaryWeight_angularGrossencharacter_span_singleton`: explicit value on
  nonzero principal ideals `(α)`.
* `TauCeti.LFunctions.angularGrossencharacter_infinityType`: vanishing complex modulus exponent,
  complex angular frequency `± (4 * k)`, and vanishing ideal-side shift for any such presentation.
* `TauCeti.LFunctions.angularGrossencharacter_zero`,
  `TauCeti.LFunctions.angularGrossencharacter_neg`,
  `TauCeti.LFunctions.toHeckeCharacter_angularGrossencharacter_add`,
  `TauCeti.LFunctions.unitaryWeight_angularGrossencharacter_add`: group laws in `k : ℤ`.
* `TauCeti.LFunctions.angularGrossencharacter_injective`,
  `TauCeti.LFunctions.isFiniteOrder_toHeckeCharacter_angularGrossencharacter_iff`,
  `TauCeti.LFunctions.notMem_range_ofRayClassCharacter_toHeckeCharacter_angularGrossencharacter`:
  injectivity in `k`, infinite order for `k ≠ 0`, and absence of ray-class presentations.

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen*,
  Math. Z. **1** (1918), 357–376, and **6** (1920), 11–51.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6 and §8.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField

namespace TauCeti.LFunctions

open GlobalNumberFields TauCeti.NumberField

/-! ### The angular Hecke character and its archimedean and local components -/

section HeckeConstruction

-- Kept local so `Cyclotomic/Four/Basic.lean` stays free of idelic imports.
private theorem raySubgroup_one_eq_top (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] :
    raySubgroup (Modulus.one F) = ⊤ :=
  (raySubgroup_one_eq_top_iff F).mpr (TauCeti.classNumber_eq_one_four F)

private theorem ideleCongruenceToClassHom_surjective (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] :
    Function.Surjective (ideleCongruenceToClassHom (Modulus.one F)) :=
  (ideleCongruenceToClassHom_surjective_iff (Modulus.one F)).mpr (raySubgroup_one_eq_top F)

variable (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {4} ℚ F]

open Classical in
/-- The algebraic infinity type of Hecke's `k`-th angular character: `-2 * k` at the chosen
embedding of the unique complex place and `2 * k` at its complex conjugate. -/
private def angularAlgebraicInfinityType (k : ℤ) : AlgebraicInfinityType F :=
  fun σ ↦ if σ = (complexPlaceFour F).val.embedding then -(2 * k) else 2 * k

private theorem angularAlgebraicInfinityType_embedding (k : ℤ) :
    angularAlgebraicInfinityType F k (complexPlaceFour F).val.embedding = -(2 * k) := by
  simp [angularAlgebraicInfinityType]

private theorem angularAlgebraicInfinityType_conjugate (k : ℤ) :
    angularAlgebraicInfinityType F k
        (ComplexEmbedding.conjugate (complexPlaceFour F).val.embedding) = 2 * k := by
  simp [angularAlgebraicInfinityType, (complexPlaceFour F).property.embedding_ne_conjugate.symm]

private theorem complexExponent_angularAlgebraicInfinityType (k : ℤ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    (AlgebraicInfinityType.toContinuous (angularAlgebraicInfinityType F k)).complexExponent w =
      0 := by
  obtain rfl : w = complexPlaceFour F := Subsingleton.elim w _
  rw [AlgebraicInfinityType.toContinuous_complexExponent,
    angularAlgebraicInfinityType_embedding, angularAlgebraicInfinityType_conjugate]
  push_cast
  ring

private theorem complexAngularFrequency_angularAlgebraicInfinityType (k : ℤ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    (AlgebraicInfinityType.toContinuous
      (angularAlgebraicInfinityType F k)).complexAngularFrequency w = -(4 * k) := by
  obtain rfl : w = complexPlaceFour F := Subsingleton.elim w _
  rw [AlgebraicInfinityType.toContinuous_complexAngularFrequency,
    angularAlgebraicInfinityType_embedding, angularAlgebraicInfinityType_conjugate]
  ring

/-- The continuous character on `IdeleGroup (𝓞 F) F` reading the angular character of frequency
`-4 * k` at the unique complex place `complexPlaceFour F`. Its restriction to
`ideleCongruenceSubgroup (Modulus.one F)` kills `U ∩ F^× = (𝓞 F)ˣ`. -/
private def angularIdeleArchChar (k : ℤ) : IdeleGroup (𝓞 F) F →ₜ* ℂˣ :=
  (complexAngularCharacter ^ (-(4 * k))).comp
    ((complexPlaceFour F).val.ideleComplexCoord (complexPlaceFour F).property)

private theorem coe_angularIdeleArchChar_apply (k : ℤ) (y : IdeleGroup (𝓞 F) F) :
    (angularIdeleArchChar F k y : ℂ) =
      (((complexPlaceFour F).val.ideleComplexCoord (complexPlaceFour F).property y : ℂ) /
        (‖((complexPlaceFour F).val.ideleComplexCoord (complexPlaceFour F).property y : ℂ)‖ :
          ℂ)) ^ (-(4 * k)) := by
  simp [angularIdeleArchChar, ContinuousMonoidHom.zpow_apply, coe_complexAngularCharacter_apply]

/-- Principal ideles in `ideleCongruenceSubgroup (Modulus.one F)` come from `(𝓞 F)ˣ`, which are
fourth roots of unity and therefore lie in the kernel of `angularIdeleArchChar F k`. -/
private theorem ideleCongruenceToClassHom_ker_le (k : ℤ) :
    (ideleCongruenceToClassHom (Modulus.one F) :
        ideleCongruenceSubgroup (Modulus.one F) →* IdeleClassGroup (𝓞 F) F).ker ≤
      (((angularIdeleArchChar F k).comp
        (TauCeti.ContinuousMonoidHom.subgroupSubtype
          (ideleCongruenceSubgroup (Modulus.one F)))) :
          ideleCongruenceSubgroup (Modulus.one F) →* ℂˣ).ker := by
  intro y hy
  obtain ⟨u, -, hyu⟩ := mem_ker_ideleCongruenceToClassHom_iff.mp hy
  rw [MonoidHom.mem_ker, MonoidHom.coe_ofClass]
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
    TauCeti.ContinuousMonoidHom.subgroupSubtype_apply, hyu, Units.ext_iff,
    coe_angularIdeleArchChar_apply, InfinitePlace.ideleComplexCoord_unitEmbedding, Units.val_one]
  have hexp : -(4 * k) = ((4 : ℕ) : ℤ) * -k := by ring
  rw [hexp]
  simpa using Complex.div_norm_zpow_mul_eq_one_of_pow_eq_one
    (TauCeti.map_coe_unit_pow_four_eq_one_four (complexPlaceFour F).val.embedding u) (-k)

/-- Hecke's `k`-th angular idele class character on `F`. -/
private def angularHeckeCharacter (k : ℤ) : HeckeCharacter F :=
  ContinuousMonoidHom.liftOfIsQuotientMap (ideleCongruenceToClassHom (Modulus.one F))
    ((isQuotientMap_ideleCongruenceToClassHom_iff (Modulus.one F)).mpr (raySubgroup_one_eq_top F))
    ((angularIdeleArchChar F k).comp
      (TauCeti.ContinuousMonoidHom.subgroupSubtype (ideleCongruenceSubgroup (Modulus.one F))))
    (ideleCongruenceToClassHom_ker_le F k)

private theorem angularHeckeCharacter_ideleCongruenceToClassHom (k : ℤ)
    (y : ideleCongruenceSubgroup (Modulus.one F)) :
    angularHeckeCharacter F k (ideleCongruenceToClassHom (Modulus.one F) y) =
      angularIdeleArchChar F k y := by
  rw [angularHeckeCharacter, ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply]
  simp

private theorem coe_angularHeckeCharacter_ideleCongruenceToClassHom (k : ℤ)
    (y : ideleCongruenceSubgroup (Modulus.one F)) :
    ((angularHeckeCharacter F k (ideleCongruenceToClassHom (Modulus.one F) y) : ℂˣ) : ℂ) =
      (((complexPlaceFour F).val.ideleComplexCoord (complexPlaceFour F).property
          (y : IdeleGroup (𝓞 F) F) : ℂ) /
        (‖((complexPlaceFour F).val.ideleComplexCoord (complexPlaceFour F).property
          (y : IdeleGroup (𝓞 F) F) : ℂ)‖ : ℂ)) ^ (-(4 * k)) := by
  rw [angularHeckeCharacter_ideleCongruenceToClassHom, coe_angularIdeleArchChar_apply]

/-- Every value of `angularHeckeCharacter F k` has norm `1`, so its idelic shift vanishes. -/
private theorem shift_angularHeckeCharacter (k : ℤ) :
    (angularHeckeCharacter F k).shift = 0 := by
  refine (HeckeCharacter.shift_eq_zero_iff _).mpr fun c ↦ ?_
  obtain ⟨y, rfl⟩ := ideleCongruenceToClassHom_surjective F c
  rw [angularHeckeCharacter_ideleCongruenceToClassHom]
  dsimp [angularIdeleArchChar]
  rw [← complexUnitsCharacter_zero_left, norm_coe_complexUnitsCharacter_apply]
  simp

private theorem unitaryPart_angularHeckeCharacter (k : ℤ) :
    (angularHeckeCharacter F k).unitaryPart = angularHeckeCharacter F k :=
  (HeckeCharacter.unitaryPart_eq_self_iff _).mpr (shift_angularHeckeCharacter F k)

/-- At the complex place `w`, the archimedean component of `angularHeckeCharacter F k` is
`complexUnitsCharacter 0 (-(4 * k))`. -/
private theorem complexComponent_angularHeckeCharacter (k : ℤ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    (angularHeckeCharacter F k).complexComponent w = complexUnitsCharacter 0 (-(4 * k)) := by
  obtain rfl : w = complexPlaceFour F := Subsingleton.elim w _
  refine ContinuousMonoidHom.ext fun z ↦ ?_
  let e := Units.mapContinuousMulEquiv
    (continuousMulEquivComplexOfIsComplex (complexPlaceFour F).property)
  have hmem : IdeleGroup.ofCompletion (𝓞 F) F (complexPlaceFour F).val (e.symm z) ∈
      ideleCongruenceSubgroup (Modulus.one F) :=
    mem_ideleCongruenceSubgroup_one_iff.mpr fun v ↦ by simp
  rw [HeckeCharacter.complexComponent_apply, HeckeCharacter.infiniteComponent_apply,
    IdeleClassGroup.ofCompletion_apply, ← ideleCongruenceToClassHom_apply (Modulus.one F) ⟨_, hmem⟩,
    angularHeckeCharacter_ideleCongruenceToClassHom]
  dsimp [angularIdeleArchChar]
  rw [InfinitePlace.ideleComplexCoord_ofCompletion_self, e.apply_symm_apply,
    complexUnitsCharacter_zero_left]

/-- The continuous infinity type of `angularHeckeCharacter F k` equals the continuous image of
`angularAlgebraicInfinityType F k`. -/
private theorem infinityType_angularHeckeCharacter (k : ℤ) :
    (angularHeckeCharacter F k).infinityType =
      AlgebraicInfinityType.toContinuous (angularAlgebraicInfinityType F k) := by
  refine HeckeCharacter.infinityType_eq_iff.mpr ⟨fun w ↦ IsEmpty.elim inferInstance w, fun w ↦ ?_⟩
  rw [complexComponent_angularHeckeCharacter,
    complexExponent_angularAlgebraicInfinityType F k w,
    complexAngularFrequency_angularAlgebraicInfinityType F k w]

/-- `angularHeckeCharacter F k` is unramified at every finite place, so its finite conductor is
`⊤`. -/
private theorem finiteConductor_angularHeckeCharacter (k : ℤ) :
    (angularHeckeCharacter F k).finiteConductor = ⊤ := by
  refine (HeckeCharacter.finiteConductor_eq_top_iff _).mpr fun v ↦
    (HeckeCharacter.conductorExponent_eq_zero_iff _ v).mpr fun u hu ↦ ?_
  have hmem : IdeleGroup.ofAdicCompletion (𝓞 F) F v u ∈
      ideleCongruenceSubgroup (Modulus.one F) :=
    mem_ideleCongruenceSubgroup_one_iff.mpr fun v' ↦ by
      rcases eq_or_ne v' v with rfl | hne
      · simpa using (HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff v').mp hu
      · simp [hne]
  rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
    ← ideleCongruenceToClassHom_apply (Modulus.one F) ⟨_, hmem⟩,
    angularHeckeCharacter_ideleCongruenceToClassHom]
  simp [angularIdeleArchChar]

end HeckeConstruction

/-! ### Construction of `angularGrossencharacter` -/

section AngularGrossencharacter

/-- **Hecke's angular Größencharaktere of `ℚ(i)`**: for `[IsCyclotomicExtension {4} ℚ F]` and
`k : ℤ`, the unramified unitary presentation at `Modulus.one F` sending `(α)` to
`(τ α / conj (τ α)) ^ (2 * k)` for `τ = w.embedding` at the unique complex place `w` of `F`, with
algebraic infinity type `-2 * k` at `τ` and `2 * k` at `conj τ`. -/
def angularGrossencharacter (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    Grossencharacter F (Modulus.one F) :=
  Grossencharacter.mkOfFiniteConductor (angularHeckeCharacter F k)
    (angularAlgebraicInfinityType F k)
    (by
      rw [infinityType_angularHeckeCharacter]
      exact (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mpr ⟨rfl, rfl, rfl⟩)
    (Modulus.one_finitePart.trans (finiteConductor_angularHeckeCharacter F k).symm)
    (fun w _ ↦ IsEmpty.elim inferInstance w)

private theorem toHeckeCharacter_angularGrossencharacter_def (F : Type*) [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    (angularGrossencharacter F k).toHeckeCharacter = angularHeckeCharacter F k :=
  Grossencharacter.toHeckeCharacter_mkOfFiniteConductor _ _ _ _ _

end AngularGrossencharacter

/-! ### Specification, projections, and group laws in `k` -/

section SpecificationAndGroupLaws

/-- **Evaluation of `angularGrossencharacter F k` on congruence representatives**: on the class of
an everywhere-unramified idele `y ∈ ideleCongruenceSubgroup (Modulus.one F)`, the presented Hecke
character evaluates at the complex place `w` to `(z / ‖z‖) ^ (-(4 * k))`, where `z` is the
complex coordinate of `y` at `w` under `continuousMulEquivComplexOfIsComplex w.property`. -/
theorem toHeckeCharacter_angularGrossencharacter_ideleCongruenceToClassHom {F : Type*} [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] (k : ℤ)
    (w : {w : InfinitePlace F // w.IsComplex})
    (y : ideleCongruenceSubgroup (Modulus.one F)) :
    (((angularGrossencharacter F k).toHeckeCharacter
      (ideleCongruenceToClassHom (Modulus.one F) y) : ℂˣ) : ℂ) =
      (continuousMulEquivComplexOfIsComplex w.property
          (w.val.ideleInfiniteCoord (y : IdeleGroup (𝓞 F) F) : w.val.Completion) /
        (‖continuousMulEquivComplexOfIsComplex w.property
          (w.val.ideleInfiniteCoord (y : IdeleGroup (𝓞 F) F) : w.val.Completion)‖ : ℂ)) ^
        (-(4 * k)) := by
  obtain rfl : w = complexPlaceFour F := Subsingleton.elim w _
  rw [toHeckeCharacter_angularGrossencharacter_def,
    coe_angularHeckeCharacter_ideleCongruenceToClassHom, InfinitePlace.coe_ideleComplexCoord]

/-- At the chosen embedding `w.val.embedding` of the complex place `w` of `F`, the algebraic
infinity type of `angularGrossencharacter F k` has exponent `-(2 * k)`. -/
@[simp]
theorem infinityType_angularGrossencharacter_embedding {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) (w : {w : InfinitePlace F // w.IsComplex}) :
    (angularGrossencharacter F k).infinityType w.val.embedding = -(2 * k) := by
  obtain rfl : w = complexPlaceFour F := Subsingleton.elim w _
  rw [angularGrossencharacter, Grossencharacter.infinityType_mkOfFiniteConductor,
    angularAlgebraicInfinityType_embedding]

/-- At the conjugate embedding `conj w.val.embedding` of the complex place `w` of `F`, the algebraic
infinity type of `angularGrossencharacter F k` has exponent `2 * k`. -/
@[simp]
theorem infinityType_angularGrossencharacter_conjugate {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) (w : {w : InfinitePlace F // w.IsComplex}) :
    (angularGrossencharacter F k).infinityType (ComplexEmbedding.conjugate w.val.embedding) =
      2 * k := by
  obtain rfl : w = complexPlaceFour F := Subsingleton.elim w _
  rw [angularGrossencharacter, Grossencharacter.infinityType_mkOfFiniteConductor,
    angularAlgebraicInfinityType_conjugate]

/-- `angularGrossencharacter F k` has idelic shift `0` (it is unitary). -/
@[simp]
theorem shift_toHeckeCharacter_angularGrossencharacter (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    (angularGrossencharacter F k).toHeckeCharacter.shift = 0 := by
  rw [toHeckeCharacter_angularGrossencharacter_def]
  exact shift_angularHeckeCharacter F k

/-- `angularGrossencharacter F k` is its own unitary part. -/
@[simp]
theorem unitaryPart_toHeckeCharacter_angularGrossencharacter (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    (angularGrossencharacter F k).toHeckeCharacter.unitaryPart =
      (angularGrossencharacter F k).toHeckeCharacter := by
  rw [toHeckeCharacter_angularGrossencharacter_def]
  exact unitaryPart_angularHeckeCharacter F k

/-- `angularGrossencharacter F k` has ideal-side shift `0`. -/
@[simp]
theorem idealShift_angularGrossencharacter (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    (angularGrossencharacter F k).idealShift = 0 := by
  rw [Grossencharacter.idealShift_def, shift_toHeckeCharacter_angularGrossencharacter, neg_zero]

/-- For any nonzero `α ∈ 𝓞 F`, the unitary weight of `angularGrossencharacter F k` at `(α)`
equals the inverse of the archimedean monomial `∏ τ, τ (α : F) ^ n_τ`. -/
theorem unitaryWeight_angularGrossencharacter_span_singleton_eq_inv_prod {F : Type*} [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] (k : ℤ) {α : 𝓞 F} (hα : α ≠ 0) :
    (angularGrossencharacter F k).unitaryWeight.val (Ideal.span {α}) =
      (∏ τ : F →+* ℂ, τ (α : F) ^ (angularGrossencharacter F k).infinityType τ)⁻¹ := by
  let x : Fˣ := Units.mk0 (algebraMap (𝓞 F) F α) (RingOfIntegers.coe_ne_zero_iff.mpr hα)
  exact (angularGrossencharacter F k).compatibility_inv_of_idealShift_eq_zero
    (idealShift_angularGrossencharacter F k) x (isCongrOne_one x) α rfl

open Classical in
/-- **Ideal-side value on principal ideals**: for any nonzero `α ∈ 𝓞 F` and the complex place `w`
of `F` with chosen embedding `τ = w.val.embedding`, `angularGrossencharacter F k` sends `(α)` to
`(τ α / conj (τ α)) ^ (2 * k)`. -/
theorem unitaryWeight_angularGrossencharacter_span_singleton {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) (w : {w : InfinitePlace F // w.IsComplex})
    {α : 𝓞 F} (hα : α ≠ 0) :
    (angularGrossencharacter F k).unitaryWeight.val (Ideal.span {α}) =
      (w.val.embedding (α : F) / starRingEnd ℂ (w.val.embedding (α : F))) ^ (2 * k) := by
  obtain rfl : w = complexPlaceFour F := Subsingleton.elim w _
  rw [unitaryWeight_angularGrossencharacter_span_singleton_eq_inv_prod k hα,
    InfinitePlace.univ_embedding_eq_pair (complexPlaceFour F).val,
    Finset.prod_pair (complexPlaceFour F).property.embedding_ne_conjugate,
    div_zpow, div_eq_inv_mul]
  simp [zpow_neg]

/-- **Hecke's angular characters of `ℚ(i)` exist**: for each `k : ℤ` there is an unramified
presentation whose algebraic infinity type has exponent `-(2 * k)` at an embedding `τ : F →+* ℂ`
and whose unitary ideal weight sends every nonzero principal ideal `(α)` to
`(τ α / conj (τ α)) ^ (2 * k)`. -/
theorem exists_angularGrossencharacter (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    ∃ χ : Grossencharacter F (Modulus.one F), ∃ τ : F →+* ℂ, χ.infinityType τ = -(2 * k) ∧
      ∀ α : 𝓞 F, α ≠ 0 →
        χ.unitaryWeight.val (Ideal.span {α}) = (τ (α : F) / starRingEnd ℂ (τ (α : F))) ^ (2 * k) :=
  ⟨angularGrossencharacter F k, (complexPlaceFour F).val.embedding,
    infinityType_angularGrossencharacter_embedding k (complexPlaceFour F),
    fun _ hα ↦ unitaryWeight_angularGrossencharacter_span_singleton k (complexPlaceFour F) hα⟩

/-- **Uniqueness criterion for `angularGrossencharacter`**: an unramified presentation at
`Modulus.one F` equals `angularGrossencharacter F k` if and only if its algebraic infinity type
takes the values `-(2 * k)` at `w.val.embedding` and `2 * k` at `conj w.val.embedding`. -/
theorem eq_angularGrossencharacter_iff {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] {χ : Grossencharacter F (Modulus.one F)}
    (w : {w : InfinitePlace F // w.IsComplex}) (k : ℤ) :
    χ = angularGrossencharacter F k ↔
      χ.infinityType w.val.embedding = -(2 * k) ∧
        χ.infinityType (ComplexEmbedding.conjugate w.val.embedding) = 2 * k := by
  constructor
  · rintro rfl
    exact ⟨infinityType_angularGrossencharacter_embedding k w,
      infinityType_angularGrossencharacter_conjugate k w⟩
  · rintro ⟨h1, h2⟩
    exact Grossencharacter.ext_of_infinityType_eq (raySubgroup_one_eq_top F)
      (w.val.embedding_fun_ext
        (h1.trans (infinityType_angularGrossencharacter_embedding k w).symm)
        (h2.trans (infinityType_angularGrossencharacter_conjugate k w).symm))

open Classical in
private theorem idealShift_eq_neg_half_add_infinityType {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (χ : Grossencharacter F (Modulus.one F)) (τ : F →+* ℂ) :
    χ.idealShift =
      -(((χ.infinityType τ + χ.infinityType (ComplexEmbedding.conjugate τ) : ℤ) : ℝ) / 2) := by
  let w := complexPlaceFour F
  have hsum : χ.infinityType w.val.embedding +
      χ.infinityType (ComplexEmbedding.conjugate w.val.embedding) =
      χ.infinityType τ + χ.infinityType (ComplexEmbedding.conjugate τ) := by
    rcases w.val.embedding_eq_or_eq_conjugate (Subsingleton.elim (InfinitePlace.mk τ) w.val) with
      rfl | rfl
    · rfl
    · simp [add_comm]
  have hce := ((ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
    χ.agreesOnIdentityComponent).2.1
  have hre := congrArg Complex.re (congrFun hce w)
  rw [HeckeCharacter.re_complexExponent_infinityType,
    AlgebraicInfinityType.toContinuous_complexExponent, ← Int.cast_add, hsum,
    Complex.intCast_re] at hre
  rw [Grossencharacter.idealShift_def]
  linarith

private theorem eq_zero_of_five_cpow_eq_conj_zpow {z : ℂ}
    (hz : z = 2 + Complex.I ∨ z = 2 - Complex.I) {m : ℤ}
    (heq : (5 : ℂ) ^ ((-((m : ℝ) / 2) : ℝ) : ℂ) = (starRingEnd ℂ z) ^ (-m)) : m = 0 := by
  have h5sq : ((5 : ℂ) ^ ((-((m : ℝ) / 2) : ℝ) : ℂ)) ^ 2 = (5 : ℂ) ^ (-m) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_cpow (by norm_num), sq, ← Complex.ofReal_mul,
      ← Real.rpow_add (by norm_num)]
    have hexp : -((m : ℝ) / 2) + -((m : ℝ) / 2) = ((-m : ℤ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_intCast]
    push_cast
    rfl
  have hcsq : ((starRingEnd ℂ z) ^ (-m)) ^ 2 = (starRingEnd ℂ z) ^ (-(2 * m)) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  have hsq : (5 : ℂ) ^ (-m) = (starRingEnd ℂ z) ^ (-(2 * m)) := by rw [← h5sq, ← hcsq, heq]
  by_contra hm
  have hpow : (starRingEnd ℂ z) ^ (2 * m) = (5 : ℂ) ^ m := by
    have := congrArg Inv.inv hsq
    simpa only [← zpow_neg, neg_neg] using this.symm
  have hratio : ((starRingEnd ℂ z) ^ 2 / 5) ^ m = 1 := by
    rw [div_zpow, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, hpow,
      div_self (zpow_ne_zero _ (by norm_num))]
  have h34_inv : (((3 : ℂ) - 4 * Complex.I) / 5) = (((3 : ℂ) + 4 * Complex.I) / 5)⁻¹ := by
    rw [inv_div, div_eq_div_iff (by norm_num) (fun h0 ↦ by simpa using congrArg Complex.re h0)]
    linear_combination -16 * Complex.I_sq
  rcases hz with rfl | rfl
  · have hbase : (starRingEnd ℂ (2 + Complex.I)) ^ 2 / 5 = (((3 : ℂ) + 4 * Complex.I) / 5)⁻¹ := by
      rw [map_add, map_ofNat, Complex.conj_I, ← h34_inv]
      have : ((2 : ℂ) + -Complex.I) ^ 2 = 3 - 4 * Complex.I := by linear_combination Complex.I_sq
      rw [this]
    rw [hbase, inv_zpow, ← zpow_neg] at hratio
    exact Complex.im_three_add_four_I_div_five_zpow_ne_zero (neg_ne_zero.mpr hm)
      (by rw [hratio, Complex.one_im])
  · have hbase : (starRingEnd ℂ (2 - Complex.I)) ^ 2 / 5 = ((3 : ℂ) + 4 * Complex.I) / 5 := by
      rw [map_sub, map_ofNat, Complex.conj_I, sub_neg_eq_add]
      have : ((2 : ℂ) + Complex.I) ^ 2 = 3 + 4 * Complex.I := by linear_combination Complex.I_sq
      rw [this]
    rw [hbase] at hratio
    exact Complex.im_three_add_four_I_div_five_zpow_ne_zero hm (by rw [hratio, Complex.one_im])

open Classical in
private theorem infinityType_conjugate_eq_of_infinityType_of_unitaryWeight {F : Type*} [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] {χ : Grossencharacter F (Modulus.one F)}
    {τ : F →+* ℂ} {k : ℤ} (hτ : χ.infinityType τ = -(2 * k))
    (hχ : ∀ α : 𝓞 F, α ≠ 0 →
      χ.unitaryWeight.val (Ideal.span {α}) = (τ (α : F) / starRingEnd ℂ (τ (α : F))) ^ (2 * k)) :
    χ.infinityType (ComplexEmbedding.conjugate τ) = 2 * k := by
  let w := complexPlaceFour F
  let τ' := ComplexEmbedding.conjugate τ
  have hτ_cases : τ = w.val.embedding ∨ τ = ComplexEmbedding.conjugate w.val.embedding :=
    w.val.embedding_eq_or_eq_conjugate (Subsingleton.elim (InfinitePlace.mk τ) w.val)
  have hne : τ ≠ τ' := by
    rcases hτ_cases with rfl | rfl
    · exact w.property.embedding_ne_conjugate
    · simpa [τ', ComplexEmbedding.involutive_conjugate F] using
        w.property.embedding_ne_conjugate.symm
  let m : ℤ := χ.infinityType τ + χ.infinityType τ'
  have hshift : χ.idealShift = -((m : ℝ) / 2) := idealShift_eq_neg_half_add_infinityType χ τ
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ F
  let α : 𝓞 F := (2 : 𝓞 F) + hζ.toInteger
  have hnormZ : Algebra.norm ℤ α = 5 := by
    simpa [α] using hζ.norm_intCast_add_intCast_mul_toInteger_of_four 2 1
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hnormZ
  have hNα : Ideal.absNorm (Ideal.span {α}) = 5 := by
    rw [Ideal.absNorm_span_singleton, hnormZ]
    decide
  let x : Fˣ := Units.mk0 (algebraMap (𝓞 F) F α) (RingOfIntegers.coe_ne_zero_iff.mpr hα0)
  have hcomp := χ.compatibility_inv x (isCongrOne_one x) α rfl
  rw [hχ α hα0, hNα, Nat.cast_ofNat] at hcomp
  have huniv : (Finset.univ : Finset (F →+* ℂ)) = {τ, τ'} := by
    rcases hτ_cases with rfl | rfl
    · exact w.val.univ_embedding_eq_pair
    · rw [w.val.univ_embedding_eq_pair]
      ext σ
      simp [τ', or_comm]
  have hprod : (∏ σ : F →+* ℂ, σ (x : F) ^ χ.infinityType σ) =
      τ (α : F) ^ (-(2 * k)) * (starRingEnd ℂ (τ (α : F))) ^ (2 * k + m) := by
    rw [huniv, Finset.prod_pair hne, ComplexEmbedding.conjugate_coe_eq]
    have hτ' : χ.infinityType τ' = 2 * k + m := by omega
    rw [hτ, hτ']
    rfl
  rw [hprod] at hcomp
  have hτα_cases : τ (α : F) = 2 + Complex.I ∨ τ (α : F) = 2 - Complex.I := by
    rcases Complex.isPrimitiveRoot_four_iff.mp (hζ.map_of_injective τ.injective) with hI | hnegI
    · exact Or.inl (by simp [α, RingOfIntegers.coe_eq_algebraMap, map_ofNat, hζ.coe_toInteger, hI])
    · exact Or.inr (by simp [α, RingOfIntegers.coe_eq_algebraMap, map_ofNat, hζ.coe_toInteger,
        hnegI, sub_eq_add_neg])
  have hτα_ne : τ (α : F) ≠ 0 := fun h ↦ by
    rcases hτα_cases with h' | h' <;> rw [h'] at h <;> simpa using congrArg Complex.re h
  have hconj_ne : starRingEnd ℂ (τ (α : F)) ≠ 0 := star_ne_zero.mpr hτα_ne
  have hcancel : (5 : ℂ) ^ (χ.idealShift : ℂ) = (starRingEnd ℂ (τ (α : F))) ^ (-m) := by
    have hrhs : (τ (α : F) ^ (-(2 * k)) * (starRingEnd ℂ (τ (α : F))) ^ (2 * k + m))⁻¹ =
        (τ (α : F) / starRingEnd ℂ (τ (α : F))) ^ (2 * k) *
          (starRingEnd ℂ (τ (α : F))) ^ (-m) := by
      rw [mul_inv, ← zpow_neg, neg_neg, ← zpow_neg, neg_add, zpow_add₀ hconj_ne, div_zpow,
        div_eq_mul_inv, ← zpow_neg]
      ring
    rw [hrhs] at hcomp
    exact mul_left_cancel₀ (zpow_ne_zero _ (div_ne_zero hτα_ne hconj_ne)) hcomp
  rw [hshift] at hcancel
  have hm0 : m = 0 := eq_zero_of_five_cpow_eq_conj_zpow hτα_cases (by simpa using hcancel)
  dsimp [m, τ'] at hm0
  omega

/-- **Uniqueness from one embedding and principal-ideal values**: any unramified presentation `χ`
at `Modulus.one F` whose algebraic infinity type has exponent `-(2 * k)` at a complex embedding
`τ : F →+* ℂ` and whose unitary ideal weight sends every nonzero principal ideal `(α)` to
`(τ α / conj (τ α)) ^ (2 * k)` equals `angularGrossencharacter F k` or
`angularGrossencharacter F (-k)`, according as `τ` is `w.val.embedding` or its complex conjugate. -/
theorem eq_angularGrossencharacter_of_infinityType_of_unitaryWeight {F : Type*} [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] {χ : Grossencharacter F (Modulus.one F)}
    {τ : F →+* ℂ} {k : ℤ} (hτ : χ.infinityType τ = -(2 * k))
    (hχ : ∀ α : 𝓞 F, α ≠ 0 →
      χ.unitaryWeight.val (Ideal.span {α}) = (τ (α : F) / starRingEnd ℂ (τ (α : F))) ^ (2 * k)) :
    χ = angularGrossencharacter F k ∨ χ = angularGrossencharacter F (-k) := by
  let w := complexPlaceFour F
  have hconj := infinityType_conjugate_eq_of_infinityType_of_unitaryWeight hτ hχ
  rcases w.val.embedding_eq_or_eq_conjugate (Subsingleton.elim (InfinitePlace.mk τ) w.val) with
    rfl | rfl
  · exact Or.inl ((eq_angularGrossencharacter_iff w k).mpr ⟨hτ, hconj⟩)
  · refine Or.inr ((eq_angularGrossencharacter_iff w (-k)).mpr ⟨?_, ?_⟩)
    · rw [ComplexEmbedding.involutive_conjugate F] at hconj
      simpa [neg_mul] using hconj
    · simpa [neg_mul] using hτ

/-- Because `angularGrossencharacter F k` is unramified everywhere, its unitary ideal weight has no
bad primes. -/
@[simp]
theorem badPrimes_unitaryWeight_angularGrossencharacter (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    (angularGrossencharacter F k).unitaryWeight.val.badPrimes = ∅ := by
  rw [(angularGrossencharacter F k).badPrimes_unitaryWeight]
  simp

/-- `angularGrossencharacter F k` is everywhere unramified at finite places: its finite conductor is
the unit ideal `⊤`. -/
@[simp]
theorem finiteConductor_toHeckeCharacter_angularGrossencharacter (F : Type*) [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    (angularGrossencharacter F k).toHeckeCharacter.finiteConductor = ⊤ :=
  (angularGrossencharacter F k).finiteConductor_eq_top_of_finitePart_eq_top
    Modulus.one_finitePart

/-- At the complex place `w` of `F`, the archimedean component of `angularGrossencharacter F k` is
`complexUnitsCharacter 0 (-(4 * k))`. -/
@[simp]
theorem complexComponent_toHeckeCharacter_angularGrossencharacter {F : Type*} [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] (k : ℤ)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    (angularGrossencharacter F k).toHeckeCharacter.complexComponent w =
      complexUnitsCharacter 0 (-(4 * k)) := by
  rw [toHeckeCharacter_angularGrossencharacter_def]
  exact complexComponent_angularHeckeCharacter F k w

/-- At the complex place `w` of `F`, the continuous infinity type of `angularGrossencharacter F k`
has complex modulus exponent `0`. -/
@[simp high]
theorem complexExponent_angularGrossencharacter {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) (w : {w : InfinitePlace F // w.IsComplex}) :
    (AlgebraicInfinityType.toContinuous
      (angularGrossencharacter F k).infinityType).complexExponent w = 0 := by
  rw [angularGrossencharacter, Grossencharacter.infinityType_mkOfFiniteConductor,
    complexExponent_angularAlgebraicInfinityType]

/-- At the complex place `w` of `F`, the continuous infinity type of `angularGrossencharacter F k`
has angular frequency `-(4 * k)` (with respect to `w.val.embedding`). -/
@[simp high]
theorem complexAngularFrequency_angularGrossencharacter {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) (w : {w : InfinitePlace F // w.IsComplex}) :
    (AlgebraicInfinityType.toContinuous
      (angularGrossencharacter F k).infinityType).complexAngularFrequency w = -(4 * k) := by
  rw [angularGrossencharacter, Grossencharacter.infinityType_mkOfFiniteConductor,
    complexAngularFrequency_angularAlgebraicInfinityType]

/-- **Infinity-type summary for angular presentations**: for any unramified presentation `χ` at
`Modulus.one F` satisfying `χ.infinityType τ = -(2 * k)` and the principal-ideal angular formula
`χ.unitaryWeight.val (Ideal.span {α}) = (τ α / conj (τ α)) ^ (2 * k)`, the two conjugate
algebraic exponents sum to `0` (`complexExponent = 0` and `idealShift = 0`) and differ by
`± (4 * k)`. -/
theorem angularGrossencharacter_infinityType {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] {χ : Grossencharacter F (Modulus.one F)} {τ : F →+* ℂ}
    {k : ℤ} (hτ : χ.infinityType τ = -(2 * k))
    (hχ : ∀ α : 𝓞 F, α ≠ 0 →
      χ.unitaryWeight.val (Ideal.span {α}) = (τ (α : F) / starRingEnd ℂ (τ (α : F))) ^ (2 * k))
    (w : {w : InfinitePlace F // w.IsComplex}) :
    (AlgebraicInfinityType.toContinuous χ.infinityType).complexExponent w = 0 ∧
      ((AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency w = 4 * k ∨
        (AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency w = -(4 * k)) ∧
      χ.idealShift = 0 := by
  rcases eq_angularGrossencharacter_of_infinityType_of_unitaryWeight hτ hχ with rfl | rfl
  · exact ⟨complexExponent_angularGrossencharacter k w,
      Or.inr (complexAngularFrequency_angularGrossencharacter k w),
      idealShift_angularGrossencharacter F k⟩
  · refine ⟨complexExponent_angularGrossencharacter (-k) w, Or.inl ?_,
      idealShift_angularGrossencharacter F (-k)⟩
    rw [complexAngularFrequency_angularGrossencharacter]
    ring

/-- At `k = 0`, `angularGrossencharacter F 0` is the presentation of the trivial ray-class
character at `Modulus.one F`. -/
@[simp]
theorem angularGrossencharacter_zero (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] :
    angularGrossencharacter F 0 = Grossencharacter.ofRayClassCharacter 1 := by
  refine Grossencharacter.ext_of_infinityType_eq (raySubgroup_one_eq_top F)
    ((complexPlaceFour F).val.embedding_fun_ext ?_ ?_)
  · simp [infinityType_angularGrossencharacter_embedding 0 (complexPlaceFour F)]
  · simp [infinityType_angularGrossencharacter_conjugate 0 (complexPlaceFour F)]

/-- At `k = 0`, the Hecke character of `angularGrossencharacter F 0` is trivial. -/
theorem toHeckeCharacter_angularGrossencharacter_zero (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] :
    (angularGrossencharacter F 0).toHeckeCharacter = 1 := by
  rw [angularGrossencharacter_zero, Grossencharacter.toHeckeCharacter_ofRayClassCharacter, map_one]

/-- At `k = 0`, the unitary ideal weight of `angularGrossencharacter F 0` is `1`. -/
theorem unitaryWeight_angularGrossencharacter_zero (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] :
    (angularGrossencharacter F 0).unitaryWeight = 1 := by
  simp

/-- Negating the angular index `k` inverts the presentation (`Grossencharacter.inverse`). -/
@[simp]
theorem angularGrossencharacter_neg (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) :
    angularGrossencharacter F (-k) = (angularGrossencharacter F k).inverse := by
  refine Grossencharacter.ext_of_infinityType_eq (raySubgroup_one_eq_top F)
    ((complexPlaceFour F).val.embedding_fun_ext ?_ ?_)
  · simp [infinityType_angularGrossencharacter_embedding _ (complexPlaceFour F)]
  · simp [infinityType_angularGrossencharacter_conjugate _ (complexPlaceFour F)]

/-- Adding angular indices adds the algebraic infinity types. -/
theorem infinityType_angularGrossencharacter_add (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (j k : ℤ) :
    (angularGrossencharacter F (j + k)).infinityType =
      (angularGrossencharacter F j).infinityType +
        (angularGrossencharacter F k).infinityType := by
  refine (complexPlaceFour F).val.embedding_fun_ext ?_ ?_
  · simp only [Pi.add_apply, infinityType_angularGrossencharacter_embedding _ (complexPlaceFour F)]
    ring
  · simp only [Pi.add_apply, infinityType_angularGrossencharacter_conjugate _ (complexPlaceFour F)]
    ring

/-- Adding angular indices multiplies the underlying Hecke characters. -/
theorem toHeckeCharacter_angularGrossencharacter_add (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (j k : ℤ) :
    (angularGrossencharacter F (j + k)).toHeckeCharacter =
      (angularGrossencharacter F j).toHeckeCharacter *
        (angularGrossencharacter F k).toHeckeCharacter := by
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := ideleCongruenceToClassHom_surjective F c
  simp only [ContinuousMonoidHom.mul_apply, toHeckeCharacter_angularGrossencharacter_def,
    angularHeckeCharacter_ideleCongruenceToClassHom, angularIdeleArchChar,
    ContinuousMonoidHom.coe_comp, Function.comp_apply, ContinuousMonoidHom.zpow_apply]
  have hexp : -(4 * (j + k)) = -(4 * j) + -(4 * k) := by ring
  rw [hexp, zpow_add]

/-- Adding angular indices multiplies the unitary ideal weights. -/
theorem unitaryWeight_angularGrossencharacter_add (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (j k : ℤ) :
    (angularGrossencharacter F (j + k)).unitaryWeight =
      (angularGrossencharacter F j).unitaryWeight *
        (angularGrossencharacter F k).unitaryWeight :=
  Grossencharacter.unitaryWeight_eq_mul (toHeckeCharacter_angularGrossencharacter_add F j k)

/-- Taking the `n`-th power of the unitary ideal weight of `angularGrossencharacter F k` multiplies
the angular index by `n`. In particular, for `n = 2`, the companion weight `χ_u ^ 2` of the
`3-4-1` nonvanishing argument is the weight of `angularGrossencharacter F (2 * k)`. -/
@[simp]
theorem unitaryWeight_angularGrossencharacter_pow (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] (k : ℤ) (n : ℕ) :
    (angularGrossencharacter F k).unitaryWeight ^ n =
      (angularGrossencharacter F (n * k)).unitaryWeight := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, (unitaryWeight_angularGrossencharacter_zero F).symm]
  | succ n ih =>
    rw [pow_succ, ih, ← unitaryWeight_angularGrossencharacter_add]
    exact congrArg (fun m ↦ (angularGrossencharacter F m).unitaryWeight) (by push_cast; ring)

end SpecificationAndGroupLaws

/-! ### Injectivity, infinite order, and absence of ray-class presentations -/

section InfiniteOrder

/-- Distinct integers `k` give distinct angular Größencharaktere. -/
theorem angularGrossencharacter_injective (F : Type*) [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] :
    Function.Injective (angularGrossencharacter F) := by
  intro j k h
  have hinj :=
    congrFun (congrArg Grossencharacter.infinityType h) (complexPlaceFour F).val.embedding
  rw [infinityType_angularGrossencharacter_embedding j (complexPlaceFour F),
    infinityType_angularGrossencharacter_embedding k (complexPlaceFour F)] at hinj
  omega

/-- Two angular Größencharaktere of `F` are equal if and only if their indices are equal. -/
@[simp]
theorem angularGrossencharacter_eq_iff {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {4} ℚ F] {j k : ℤ} :
    angularGrossencharacter F j = angularGrossencharacter F k ↔ j = k :=
  (angularGrossencharacter_injective F).eq_iff

/-- **An angular Größencharakter has finite order if and only if `k = 0`.** For `k ≠ 0`, its
nonzero algebraic infinity type prevents it from agreeing on the identity component with the zero
algebraic infinity type of any finite-order character. -/
@[simp]
theorem isFiniteOrder_toHeckeCharacter_angularGrossencharacter_iff {F : Type*} [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] {k : ℤ} :
    (angularGrossencharacter F k).toHeckeCharacter.IsFiniteOrder ↔ k = 0 := by
  refine ⟨fun hfin ↦ ?_, ?_⟩
  · have hn := (angularGrossencharacter F k).infinityType_eq_zero_of_isFiniteOrder hfin
    have hk0 := congrFun hn (complexPlaceFour F).val.embedding
    rw [infinityType_angularGrossencharacter_embedding k (complexPlaceFour F), Pi.zero_apply]
      at hk0
    omega
  · rintro rfl
    rw [angularGrossencharacter_zero, Grossencharacter.toHeckeCharacter_ofRayClassCharacter]
    exact HeckeCharacter.isFiniteOrder_ofRayClassCharacter 1

/-- For `k ≠ 0`, `angularGrossencharacter F k` does not arise from a ray class character at **any**
modulus `𝔪 : Modulus F`. -/
theorem notMem_range_ofRayClassCharacter_toHeckeCharacter_angularGrossencharacter {F : Type*}
    [Field F] [NumberField F] [IsCyclotomicExtension {4} ℚ F] {k : ℤ} (hk : k ≠ 0)
    (𝔪 : Modulus F) :
    (angularGrossencharacter F k).toHeckeCharacter ∉
      (HeckeCharacter.ofRayClassCharacter 𝔪).range := by
  rintro ⟨η, hη⟩
  apply hk
  rw [← isFiniteOrder_toHeckeCharacter_angularGrossencharacter_iff (F := F), ← hη]
  exact HeckeCharacter.isFiniteOrder_ofRayClassCharacter η

/-- For `k ≠ 0`, `angularGrossencharacter F k` is not in the range of
`Grossencharacter.ofRayClassCharacter` at `Modulus.one F`. -/
theorem notMem_range_ofRayClassCharacter_angularGrossencharacter (F : Type*) [Field F]
    [NumberField F] [IsCyclotomicExtension {4} ℚ F] {k : ℤ} (hk : k ≠ 0) :
    angularGrossencharacter F k ∉
      Set.range (Grossencharacter.ofRayClassCharacter (K := F) (𝔪 := Modulus.one F)) := by
  rintro ⟨η, hη⟩
  exact notMem_range_ofRayClassCharacter_toHeckeCharacter_angularGrossencharacter hk
    (Modulus.one F)
    ⟨η, (Grossencharacter.toHeckeCharacter_ofRayClassCharacter η).symm.trans
      (congrArg Grossencharacter.toHeckeCharacter hη)⟩

end InfiniteOrder

end TauCeti.LFunctions
