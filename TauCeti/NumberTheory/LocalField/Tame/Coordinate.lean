/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags

/-!
# The tame coordinate of inertia

Let `K` be a nonarchimedean local field and `ℓ` a prime different from its residue characteristic.
The `ℓ`-adic tame character is a homomorphism `t_ℓ : I_K → ℤ_ℓ(1)`. After the choice of an
isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ` it becomes the **tame coordinate** `T ∘ t_ℓ : I_K → ℤ_ℓ`. The group
`G_K` acts on `ℤ_ℓ` through the cyclotomic character `χ`: the coordinate of `w σ w⁻¹` is `χ(w)`
times the coordinate of `σ`.

## Main definitions

* `TauCeti.inertiaTameCoordinate K hℓ T`: the tame coordinate `I_K →ₜ* ℤ_ℓ`, written
  multiplicatively.

## Main results

* `TauCeti.inertiaTameCoordinate_surjective`: the tame coordinate is surjective.
* `TauCeti.inertiaPadicTameCharacter_conjNormal`, `TauCeti.toAdd_inertiaTameCoordinate_conjNormal`:
  conjugation multiplies the `ℓ`-adic tame character and the tame coordinate by the cyclotomic
  character.
* `TauCeti.exists_toAdd_inertiaTameCoordinate_ne_zero`: each open subgroup of inertia contains an
  element at which it is not zero.
* `TauCeti.exists_isUnit_algebraMap_inertiaTameCoordinate`: in a commutative `ℚ_ℓ`-algebra, its
  image takes a unit value on each open subgroup.
* `TauCeti.toAdd_inertiaTameCoordinate_eq_mul`: the dependence on the choice of `T`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
-/

public section

namespace TauCeti

open PadicTateTwist _root_.ValuativeRel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[K]))
  (T : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])

/-- **The tame coordinate** of inertia: the `ℓ`-adic tame character `I_K → ℤ_ℓ(1)` followed by an
isomorphism `T : ℤ_ℓ(1) ≃ ℤ_ℓ`. -/
noncomputable def inertiaTameCoordinate : inertiaSubgroup K →ₜ* Multiplicative ℤ_[ℓ] :=
  have : Module.Finite ℤ_[ℓ] (PadicTateTwist ℓ (AlgebraicClosure K)) := .equiv T.symm
  let f := T.toLinearMap.toContinuousLinearMapOfFiniteOfCompactSpace
  f.toContinuousAddMonoidHom.toMultiplicative.comp (inertiaPadicTameCharacter K hℓ)

variable {K}

/-- The tame coordinate is the image under `T` of the `ℓ`-adic tame character. This is not a `simp`
lemma, as the statements about inertia and the Weil group use the tame coordinate itself. -/
theorem toAdd_inertiaTameCoordinate (σ : inertiaSubgroup K) :
    (inertiaTameCoordinate K hℓ T σ).toAdd = T (inertiaPadicTameCharacter K hℓ σ).toAdd := by
  simp [inertiaTameCoordinate]

/-- The tame coordinate and the `ℓ`-adic tame character have the same kernel. -/
@[simp]
theorem inertiaTameCoordinate_eq_one_iff {σ : inertiaSubgroup K} :
    inertiaTameCoordinate K hℓ T σ = 1 ↔ inertiaPadicTameCharacter K hℓ σ = 1 := by
  rw [← toAdd_eq_zero, toAdd_inertiaTameCoordinate, T.map_eq_zero_iff, toAdd_eq_zero]

/-- **The tame coordinate is surjective**: each `ℓ`-adic integer is the tame coordinate of an
element of inertia. -/
theorem inertiaTameCoordinate_surjective : Function.Surjective (inertiaTameCoordinate K hℓ T) := by
  have : Module.Finite ℤ_[ℓ] (PadicTateTwist ℓ (AlgebraicClosure K)) := .equiv T.symm
  rw [inertiaTameCoordinate, ContinuousMonoidHom.coe_comp]
  exact ((ContinuousAddMonoidHom.surjective_toMultiplicative_iff _).2 <| by
    simpa using T.surjective).comp (inertiaPadicTameCharacter_surjective K hℓ)

variable {hℓ} in
/-- Conjugation by `w ∈ G_K` multiplies the `ℓ`-adic tame character, with values in the
`ℤ_ℓ`-module `ℤ_ℓ(1)`, by the cyclotomic character of `w`. -/
theorem inertiaPadicTameCharacter_conjNormal (w : Field.absoluteGaloisGroup K)
    (σ : inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ (MulAut.conjNormal w σ) =
      .ofAdd ((localCyclotomicCharacter ℓ K w : ℤ_[ℓ]) •
        (inertiaPadicTameCharacter K hℓ σ).toAdd) := by
  rw [localCyclotomicCharacter_apply]
  -- `Field.absoluteGaloisGroup K` is `Gal(AlgebraicClosure K/K)` by definition.
  exact (congrArg _ (Subtype.ext (MulAut.conjNormal_apply w σ))).trans <|
    (inertiaPadicTameCharacter_conj w σ.property).trans <|
      congrArg Multiplicative.ofAdd (galoisRepresentation_apply_eq_smul (F := K) _ _)

/-- **Conjugation by `w ∈ G_K` multiplies the tame coordinate by the cyclotomic character** of
`w`. -/
theorem toAdd_inertiaTameCoordinate_conjNormal (w : Field.absoluteGaloisGroup K)
    (σ : inertiaSubgroup K) :
    (inertiaTameCoordinate K hℓ T (MulAut.conjNormal w σ)).toAdd =
      (localCyclotomicCharacter ℓ K w : ℤ_[ℓ]) * (inertiaTameCoordinate K hℓ T σ).toAdd := by
  rw [toAdd_inertiaTameCoordinate, inertiaPadicTameCharacter_conjNormal, toAdd_ofAdd, map_smul,
    smul_eq_mul, toAdd_inertiaTameCoordinate]

/-- Each open subgroup of inertia contains an element at which the tame coordinate is not zero. -/
theorem exists_toAdd_inertiaTameCoordinate_ne_zero {J : Subgroup (inertiaSubgroup K)}
    (hJ : IsOpen (J : Set (inertiaSubgroup K))) :
    ∃ σ ∈ J, (inertiaTameCoordinate K hℓ T σ).toAdd ≠ 0 := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have : Finite (inertiaSubgroup K ⧸ J) := J.quotient_finite_of_isOpen hJ
  obtain ⟨σ, hσ⟩ := inertiaTameCoordinate_surjective hℓ T (.ofAdd 1)
  obtain ⟨n, hn, -, hσn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero J.index_ne_zero_of_finite σ
  refine ⟨σ ^ n, hσn, ?_⟩
  rw [map_pow, hσ, toAdd_pow, toAdd_ofAdd, nsmul_one]
  exact Nat.cast_ne_zero.2 hn.ne'

/-- Each open subgroup of inertia contains an element at which the tame coordinate with values in a
commutative `ℚ_ℓ`-algebra `E` is a unit. -/
theorem exists_isUnit_algebraMap_inertiaTameCoordinate {E : Type*} [CommRing E]
    [Algebra ℚ_[ℓ] E] (J : Subgroup (inertiaSubgroup K))
    (hJ : IsOpen (J : Set (inertiaSubgroup K))) :
    ∃ σ ∈ J, IsUnit (algebraMap ℚ_[ℓ] E (inertiaTameCoordinate K hℓ T σ).toAdd) := by
  obtain ⟨σ, hσ, h⟩ := exists_toAdd_inertiaTameCoordinate_ne_zero hℓ T hJ
  exact ⟨σ, hσ, (IsUnit.mk0 _ (PadicInt.coe_ne_zero.2 h)).map (algebraMap ℚ_[ℓ] E)⟩

/-- Two isomorphisms `T, T' : ℤ_ℓ(1) ≃ ℤ_ℓ` give tame coordinates that differ by the factor
`T' (T⁻¹ 1)`. -/
theorem toAdd_inertiaTameCoordinate_eq_mul
    (T' : PadicTateTwist ℓ (AlgebraicClosure K) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (σ : inertiaSubgroup K) :
    (inertiaTameCoordinate K hℓ T' σ).toAdd =
      T' (T.symm 1) * (inertiaTameCoordinate K hℓ T σ).toAdd := by
  rw [toAdd_inertiaTameCoordinate, toAdd_inertiaTameCoordinate, mul_comm, ← smul_eq_mul,
    ← map_smul, ← map_smul, smul_eq_mul, mul_one, T.symm_apply_apply]

end TauCeti
