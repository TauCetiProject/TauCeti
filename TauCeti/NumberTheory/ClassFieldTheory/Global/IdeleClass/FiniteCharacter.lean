/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Character
public import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.LocalField.Unramified.Character
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal

/-!
# Arithmetic finite idele characters

A continuous Galois character of a number field defines a character on finite ideles through
the arithmetic Artin map. Totally positive principal elements lie in its kernel. At a finite
place where the character is unramified, its value on an idele concentrated at that place is
the value on an arithmetic Frobenius lift raised to the normalized valuation. For an element
of the number field the exponent is its multiplicity in the principal fractional ideal.

This packages the reciprocity identities used in the global purity argument in
Lawrence–Venkatesh, §2.4.
-/

public noncomputable section

open scoped NumberField nonZeroDivisors
open TauCeti TauCeti.ClassFieldTheory NumberField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing ValuativeRel

namespace ContinuousMonoidHom

variable {K : Type} [Field K] [NumberField K]
  {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]
  (χ : Field.absoluteGaloisGroup K →ₜ* A)

/-- The character on finite ideles induced by a Galois character via arithmetic reciprocity. -/
def finiteIdeleCharacter : (FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* A :=
  χ.ideleClassCharacter.comp (IdeleClassGroup.ofFiniteIdele (𝓞 K) K)

/-- The finite idele character evaluates at the inverse of the geometric global Artin symbol. -/
theorem finiteIdeleCharacter_apply (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    χ.finiteIdeleCharacter a = TopologicalAbelianization.lift χ ((finiteIdeleArtinMap K a)⁻¹) := by
  simp only [finiteIdeleCharacter, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ideleClassCharacter_apply,
    IdeleClassGroup.ofFiniteIdele_apply, finiteIdeleArtinMap_apply, inv_inv]

/-- The arithmetic finite idele character kills totally positive principal elements. -/
theorem finiteIdeleCharacter_unitEmbedding_of_isTotallyPositive {x : Kˣ}
    (hx : IsTotallyPositive (x : K)) :
    χ.finiteIdeleCharacter (unitEmbedding (𝓞 K) K x) = 1 := by
  rw [finiteIdeleCharacter_apply, finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive hx,
    inv_one, map_one]

section Finite

variable (v : HeightOneSpectrum (𝓞 K))
  [Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]

local notation "F" => HeightOneSpectrum.adicCompletion K v
local notation "ρ" => ContinuousMonoidHom.comp χ (Field.absoluteGaloisGroup.mapOfAlgebra K F)

/-- A finite idele concentrated at one place evaluates by arithmetic local reciprocity. -/
theorem finiteIdeleCharacter_unitsOfAdicCompletion (x : Fˣ) :
    χ.finiteIdeleCharacter (unitsOfAdicCompletion K v x) =
      TopologicalAbelianization.lift ρ (artinMap F x) := by
  rw [finiteIdeleCharacter, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    IdeleClassGroup.ofFiniteIdele_apply,
    ← v.ofAdicCompletion_eq_ofFiniteIdele]
  exact χ.ideleClassCharacter_ofAdicCompletion v x

/-- At an unramified place the local component takes the value on any arithmetic Frobenius
lift to the power given by the normalized valuation. -/
theorem finiteIdeleCharacter_unitsOfAdicCompletion_of_unramified
    (hχ : inertiaSubgroup F ≤ (ρ).toMonoidHom.ker)
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ) (x : Fˣ) :
    χ.finiteIdeleCharacter (unitsOfAdicCompletion K v x) =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) ^ (normalizedValuation F x).toAdd := by
  let δ := χ.ideleClassCharacter.toMonoidHom.comp (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v)
  have hδ (u : Fˣ) (hu : valuation F (u : F) = 1) : δ u = 1 :=
    MonoidHom.mem_ker.mp ((χ.unitFiltration_zero_le_ker_ideleClassCharacter_iff v).mpr hχ
      ((mem_unitFiltration_zero u).mpr hu))
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  have he := apply_eq_unramifiedCharacter_of_isUniformizer (δ := δ) hδ hπ x
  have hπ' : δ π = χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) :=
    χ.ideleClassCharacter_ofAdicCompletion_of_isUniformizer v hχ hπ hσ
  rw [unramifiedCharacter_apply, hπ'] at he
  rw [finiteIdeleCharacter_unitsOfAdicCompletion, ← χ.ideleClassCharacter_ofAdicCompletion]
  exact he

/-- On a number-field element the local exponent is the multiplicity of the prime in the
principal fractional ideal. Negative multiplicities are permitted. -/
theorem finiteIdeleCharacter_unitsOfAdicCompletion_algebraMap_of_unramified
    (hχ : inertiaSubgroup F ≤ (ρ).toMonoidHom.ker)
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ) (x : Kˣ) :
    χ.finiteIdeleCharacter (unitsOfAdicCompletion K v
      (Units.map (algebraMap K F).toMonoidHom x)) =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) ^
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) := by
  rw [finiteIdeleCharacter_unitsOfAdicCompletion_of_unramified χ v hχ hσ,
    FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
  congr 1
  have h := v.coe_normalizedValuation_unitsMap_algebraMap (K := K) x
  have h' := congrArg WithZero.log h
  exact h'.trans (WithZero.log_inv _)

end Finite

end ContinuousMonoidHom
