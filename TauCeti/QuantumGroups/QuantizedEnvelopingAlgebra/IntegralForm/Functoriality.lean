/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# Lusztig's integral form is functorial in the Cartan datum

A morphism of Cartan data `φ : D → D'` is a map of coweight lattices `Y → Y'` with `φ hᵢ = h'ᵢ` and
`⟨α'ᵢ, φ y⟩ = ⟨αᵢ, y⟩`, where the two data have the same symmetrizer. An example is the map of
cocharacter lattices of the central isogeny `SL₂ → PGL₂`. The induced map `U_v(D) → U_v(D')` sends
`Eᵢ` to `Eᵢ`, `Fᵢ` to `Fᵢ` and `K_y` to `K_(φ y)`. This file shows that it maps `U_A(D)` into
`U_A(D')`, and gives its base change `U_R(D) → U_R(D')`.

## Main definitions

* `QuantizedEnvelopingAlgebra.integralFormMap K φ`: the map `U_A(D) → U_A(D')`.
* `QuantizedEnvelopingAlgebra.specializedFormMap R φ`: the map `U_R(D) → U_R(D')`.

## Main results

* `map_toralBinomial`: `[K_y; c choose m]` goes to `[K_(φ y); c choose m]`.
* `integralFormMap_id`, `integralFormMap_comp`, `specializedFormMap_id`, `specializedFormMap_comp`:
  functoriality.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y X' Y' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y''] [DecidableEq ι]
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} {D'' : CartanDatum ι X'' Y''}

section Generic

variable {K : Type*} [Field K]

@[simp] theorem map_toralBinomial (φ : CartanDatum.Hom D D') (q u : K) (y : Y) (c : ℤ) (m : ℕ) :
    map φ q (toralBinomial D q u y c m) = toralBinomial D' q u (φ.toLinearMap y) c m := by
  rw [toralBinomial_def, toralBinomial_def]
  refine (DFunLike.congr_fun (comp_laurentEval (map φ q) (kUnitsHom D q (.ofAdd y))) _).trans
    (congrArg (laurentEval · _) (Units.ext ?_))
  simp

@[simp] theorem map_simpleToralBinomial (φ : CartanDatum.Hom D D') (q : K) (i : ι) (m : ℕ) :
    map φ q (simpleToralBinomial D q i m) = simpleToralBinomial D' q i m := by
  rw [simpleToralBinomial_def, simpleToralBinomial_def, map_toralBinomial, φ.map_simpleTorus,
    φ.symmetrizer_eq]

variable [Algebra ℤ[T;T⁻¹] K] (φ : CartanDatum.Hom D D')

/-- The map `U_v(D) → U_v(D')` of a morphism of Cartan data sends `U_A(D)` into `U_A(D')`. -/
theorem map_mem_integralForm {x : QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hx : x ∈ integralForm D K) : map φ (laurentParameter K) x ∈ integralForm D' K := by
  let S := (integralForm D' K).comap ((map φ (laurentParameter K)).restrictScalars ℤ[T;T⁻¹])
  have mem {z} (hz : map φ (laurentParameter K) z ∈ integralForm D' K) : z ∈ S := hz
  have hle : integralForm D K ≤ S := by
    refine integralForm_le D K ((integralFormGenerators_subset_iff D K).mpr
      ⟨fun i m => mem ?_, fun i m => mem ?_, fun y => mem ?_, fun i m => mem ?_,
        fun y c m => mem ?_⟩)
    · rw [map_quantumDividedPower, map_e, ← φ.symmetrizer_eq]
      exact quantumDividedPower_e_mem_integralForm i m
    · rw [map_quantumDividedPower, map_f, ← φ.symmetrizer_eq]
      exact quantumDividedPower_f_mem_integralForm i m
    · rw [map_k]
      exact k_mem_integralForm _
    · rw [map_simpleToralBinomial]
      exact simpleToralBinomial_mem_integralForm i m
    · rw [map_toralBinomial]
      exact toralBinomial_mem_integralForm _ c m
  exact hle hx

variable (K) in
/-- **The map `U_A(D) → U_A(D')` of a morphism of Cartan data**, the restriction of `map φ`. -/
noncomputable def integralFormMap : integralForm D K →ₐ[ℤ[T;T⁻¹]] integralForm D' K :=
  (((map φ (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]).comp
    (integralForm D K).val).codRestrict _ fun x => map_mem_integralForm φ x.property

@[simp] theorem coe_integralFormMap (x : integralForm D K) :
    (integralFormMap K φ x : QuantizedEnvelopingAlgebra D' (laurentParameter K)) =
      map φ (laurentParameter K) x := (rfl)

@[simp] theorem integralFormMap_id : integralFormMap K (.id D) = AlgHom.id _ _ := by
  ext x
  simp

theorem integralFormMap_comp (ψ : CartanDatum.Hom D' D'') :
    integralFormMap K (ψ.comp φ) = (integralFormMap K ψ).comp (integralFormMap K φ) := by
  ext x
  simp [map_comp]

end Generic

section Specialized

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R] (φ : CartanDatum.Hom D D')

/-- **The map `U_R(D) → U_R(D')` of a morphism of Cartan data**, the base change of
`integralFormMap`. -/
noncomputable def specializedFormMap :
    IntegralFormBaseChange D R →ₐ[R] IntegralFormBaseChange D' R :=
  Algebra.TensorProduct.map (AlgHom.id R R) (integralFormMap 𝕂 φ)

variable {R}

@[simp] theorem specializedFormMap_tmul (r : R) (x : integralForm D 𝕂) :
    specializedFormMap R φ (r ⊗ₜ x) = r ⊗ₜ integralFormMap 𝕂 φ x :=
  Algebra.TensorProduct.map_tmul ..

@[simp] theorem specializedFormMap_specializedK (y : Y) :
    specializedFormMap R φ (specializedK D R y) = specializedK D' R (φ.toLinearMap y) := by
  rw [specializedK_def, specializedFormMap_tmul, specializedK_def]
  exact congrArg _ (Subtype.ext (by simp))

@[simp] theorem specializedFormMap_specializedToralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    specializedFormMap R φ (specializedToralBinomial D R y c m) =
      specializedToralBinomial D' R (φ.toLinearMap y) c m := by
  rw [specializedToralBinomial_def, specializedFormMap_tmul, specializedToralBinomial_def]
  exact congrArg _ (Subtype.ext (by simp))

@[simp] theorem specializedFormMap_specializedSimpleToralBinomial (i : ι) (m : ℕ) :
    specializedFormMap R φ (specializedSimpleToralBinomial D R i m) =
      specializedSimpleToralBinomial D' R i m := by
  rw [specializedSimpleToralBinomial_def, specializedFormMap_tmul,
    specializedSimpleToralBinomial_def]
  exact congrArg _ (Subtype.ext (by simp))

@[simp] theorem specializedFormMap_specializedDividedE (i : ι) (n : ℕ) :
    specializedFormMap R φ (specializedDividedE D R i n) = specializedDividedE D' R i n := by
  rw [specializedDividedE_def, specializedFormMap_tmul, specializedDividedE_def]
  exact congrArg _ (Subtype.ext (by simp [map_quantumDividedPower, φ.symmetrizer_eq]))

@[simp] theorem specializedFormMap_specializedDividedF (i : ι) (n : ℕ) :
    specializedFormMap R φ (specializedDividedF D R i n) = specializedDividedF D' R i n := by
  rw [specializedDividedF_def, specializedFormMap_tmul, specializedDividedF_def]
  exact congrArg _ (Subtype.ext (by simp [map_quantumDividedPower, φ.symmetrizer_eq]))

@[simp] theorem specializedFormMap_id : specializedFormMap R (.id D) = AlgHom.id R _ := by
  rw [specializedFormMap, integralFormMap_id, Algebra.TensorProduct.map_id]

theorem specializedFormMap_comp (ψ : CartanDatum.Hom D' D'') :
    specializedFormMap R (ψ.comp φ) = (specializedFormMap R ψ).comp (specializedFormMap R φ) := by
  rw [specializedFormMap, integralFormMap_comp]
  exact (Algebra.TensorProduct.map_comp (AlgHom.id R R) (AlgHom.id R R) _ _)

end Specialized

end TauCeti.QuantizedEnvelopingAlgebra
