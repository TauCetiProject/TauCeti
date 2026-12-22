/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SpecializedGrading
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.TorusCharacter
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Parameter

/-!
# Vectors of weight `μ` in modules over the specialized integral form

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra and `U_R` the specialization of Lusztig's integral
form. A vector of a `U_R`-module has weight `μ ∈ X` if every `K_y` acts on it by `v^⟨μ, y⟩` and
every `[K_y; c choose n]` by `[⟨μ, y⟩ + c choose n]`. Over a general `R`, different weights need
not have independent weight spaces.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.toralWeightSpace D R M μ`: the vectors of weight `μ` in `M`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.smul_mem_toralWeightSpace`: an element of `U_R` of degree `ν`
  maps weight `μ` to weight `μ + ν`.
* `specializedSimpleToralBinomial_smul_of_mem_toralWeightSpace` (same namespace): the value of
  `[Kᵢ; 0 choose n]` on a vector of weight `μ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapter 23.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter (FractionRing ℤ[T;T⁻¹])
local notation "U" =>
  QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))

variable (D R M) in
/-- The vectors of weight `μ` of a `U_R`-module: every `K_y` acts by `v^⟨μ, y⟩` and every
`[K_y; c choose n]` by `[⟨μ, y⟩ + c choose n]`. -/
def toralWeightSpace (μ : X) : Submodule R M where
  carrier := {m | (∀ y, specializedK D R y • m =
      algebraMap ℤ[T;T⁻¹] R (T (D.pairing μ y)) • m) ∧
    ∀ (y : Y) (c : ℤ) (n : ℕ), specializedToralBinomial D R y c n • m =
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing μ y + c) n) • m}
  zero_mem' := ⟨fun _ => by rw [smul_zero, smul_zero], fun _ _ _ => by rw [smul_zero, smul_zero]⟩
  add_mem' hm hm' := ⟨fun y => by rw [smul_add, hm.1, hm'.1, smul_add],
    fun y c n => by rw [smul_add, hm.2, hm'.2, smul_add]⟩
  smul_mem' a m hm := ⟨fun y => by rw [smul_algebra_smul_comm, hm.1, smul_comm],
    fun y c n => by rw [smul_algebra_smul_comm, hm.2, smul_comm]⟩

theorem mem_toralWeightSpace {μ : X} {m : M} : m ∈ toralWeightSpace D R M μ ↔
    (∀ y, specializedK D R y • m = algebraMap ℤ[T;T⁻¹] R (T (D.pairing μ y)) • m) ∧
      ∀ (y : Y) (c : ℤ) (n : ℕ), specializedToralBinomial D R y c n • m =
        algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing μ y + c) n) • m :=
  Iff.rfl

/-- A `U_R`-linear map preserves weights. -/
theorem map_mem_toralWeightSpace {M' : Type*} [AddCommGroup M'] [Module R M']
    [Module (IntegralFormBaseChange D R) M'] [IsScalarTower R (IntegralFormBaseChange D R) M']
    (g : M →ₗ[IntegralFormBaseChange D R] M') {μ : X} {m : M} (hm : m ∈ toralWeightSpace D R M μ) :
    g m ∈ toralWeightSpace D R M' μ :=
  ⟨fun y => by rw [← map_smul, hm.1, LinearMap.map_smul_of_tower],
    fun y c n => by rw [← map_smul, hm.2, LinearMap.map_smul_of_tower]⟩

private theorem one_tmul_smul_smul (a : ℤ[T;T⁻¹]) (x : integralForm D K₀) (m : M) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (a • x) : IntegralFormBaseChange D R) • m =
      algebraMap ℤ[T;T⁻¹] R a • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x : IntegralFormBaseChange D R) • m := by
  rw [tmul_smul, ← algebraMap_smul R a, smul_assoc]

omit [Module R M] [IsScalarTower R (IntegralFormBaseChange D R) M] in
private theorem one_tmul_mul_smul (x y : integralForm D K₀) (m : M) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (x * y) : IntegralFormBaseChange D R) • m =
      ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x : IntegralFormBaseChange D R) •
        ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] y : IntegralFormBaseChange D R) • m := by
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- An element `1 ⊗ x` with `x` of degree `c` maps vectors of weight `μ` to vectors of weight
`μ + ∑ cᵢαᵢ`. -/
theorem one_tmul_smul_mem_toralWeightSpace {x : integralForm D K₀} {c : ι →₀ ℤ}
    (hx : (x : U) ∈ gradedPiece D v c) {μ : X} {m : M} (hm : m ∈ toralWeightSpace D R M μ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x : IntegralFormBaseChange D R) • m ∈
      toralWeightSpace D R M (μ + Finsupp.linearCombination ℤ D.root c) := by
  refine ⟨fun y => ?_, fun y b n => ?_⟩
  · have h : (⟨_, k_mem_integralForm y⟩ : integralForm D K₀) * x =
        (T (D.pairing (Finsupp.linearCombination ℤ D.root c) y) : ℤ[T;T⁻¹]) •
          (x * ⟨_, k_mem_integralForm y⟩) := Subtype.ext <| by
      rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← algebraMap_smul K₀,
        algebraMap_T_eq_laurentParameter_zpow]
      exact k_mul_of_mem_gradedPiece y hx
    rw [specializedK_def, ← one_tmul_mul_smul, h, one_tmul_smul_smul, one_tmul_mul_smul,
      ← specializedK_def, hm.1, smul_algebra_smul_comm]
    simp only [smul_smul, ← map_mul, ← T_add, map_add, LinearMap.add_apply, add_comm]
  · have h : (⟨_, toralBinomial_mem_integralForm y b n⟩ : integralForm D K₀) * x =
        x * ⟨_, toralBinomial_mem_integralForm y
          (b + D.pairing (Finsupp.linearCombination ℤ D.root c) y) n⟩ :=
      Subtype.ext (toralBinomial_mul_of_k_mul (k_mul_of_mem_gradedPiece y hx) b n)
    rw [specializedToralBinomial_def, ← one_tmul_mul_smul, h, one_tmul_mul_smul,
      ← specializedToralBinomial_def, hm.2, smul_algebra_smul_comm, map_add,
      LinearMap.add_apply, add_assoc, add_comm b]

variable [DecidableEq X] in
/-- An element of `U_R` of degree `ν` maps vectors of weight `μ` to vectors of weight `μ + ν`. -/
theorem smul_mem_toralWeightSpace {u : IntegralFormBaseChange D R} {ν : X}
    (hu : u ∈ (specializedGrading D R).piece ν) {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) : u • m ∈ toralWeightSpace D R M (μ + ν) :=
  (specializedGrading_piece_le_iff (N := (toralWeightSpace D R M (μ + ν)).comap
    ((LinearMap.toSpanSingleton (IntegralFormBaseChange D R) M m).restrictScalars R))).2
      (fun _ _ hc hx => by subst hc; exact one_tmul_smul_mem_toralWeightSpace hx hm) hu

/-- A toral element of `U_A` acts on vectors of weight `μ` by its value at the character `μ`. -/
private theorem exists_smul_eq_of_mem_integralToralSubalgebra (μ : X) {f : AddMonoidAlgebra K₀ Y}
    (hf : f ∈ integralToralSubalgebra K₀ Y) :
    ∃ (t : integralForm D K₀) (a : ℤ[T;T⁻¹]), (t : U) = torusAlgHom D v f ∧
      torusCharacter D (laurentParameterUnit K₀) μ f = algebraMap ℤ[T;T⁻¹] K₀ a ∧
      ∀ m ∈ toralWeightSpace D R M μ,
        ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] t : IntegralFormBaseChange D R) • m =
          algebraMap ℤ[T;T⁻¹] R a • m := by
  rw [integralToralSubalgebra_def] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩
    · refine ⟨⟨_, k_mem_integralForm y⟩, T (D.pairing μ y), by simp, by simp,
        fun m hm => ?_⟩
      rw [← specializedK_def, hm.1]
    · refine ⟨⟨_, toralBinomial_mem_integralForm y c n⟩,
        signedLaurentQuantumBinomial (D.pairing μ y + c) n, ?_, ?_, fun m hm => ?_⟩
      · exact (toralBinomial_def ..).trans (torusAlgHom_groupAlgebraEval ..).symm
      · rw [torusCharacter_groupAlgebraEval,
          laurentEval_zpow_toralBinomialPolynomial_laurentParameter _ _
            (quantumFactorial_ne_zero (isGenericQuantumParameter_laurentParameter K₀) n)]
      · rw [← specializedToralBinomial_def, hm.2]
  | algebraMap a =>
    refine ⟨a • 1, a, ?_, ?_, fun m _ => ?_⟩
    · rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K₀, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply]
      exact (Algebra.algebraMap_eq_smul_one a).symm
    · rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K₀, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · rw [one_tmul_smul_smul, ← Algebra.TensorProduct.one_def, one_smul]
  | add f f' _ _ hf hf' =>
    obtain ⟨t, a, ht, h, hm⟩ := hf
    obtain ⟨t', a', ht', h', hm'⟩ := hf'
    refine ⟨t + t', a + a', by simp [ht, ht'], by simp [h, h'], fun m h0 => ?_⟩
    rw [map_add, add_smul, ← hm m h0, ← hm' m h0, ← add_smul, ← tmul_add]
  | mul f f' _ _ hf hf' =>
    obtain ⟨t, a, ht, h, hm⟩ := hf
    obtain ⟨t', a', ht', h', hm'⟩ := hf'
    refine ⟨t * t', a * a', by simp [ht, ht'], by simp [h, h'], fun m h0 => ?_⟩
    rw [one_tmul_mul_smul, hm' m h0, smul_algebra_smul_comm, hm m h0, smul_smul, map_mul, mul_comm]

/-- Every element of the toral part of `U_A` is the image of an element of
`integralToralSubalgebra`. -/
private theorem exists_torusAlgHom_eq {t : U} (ht : t ∈ integralFormTorus D K₀) :
    ∃ f ∈ integralToralSubalgebra K₀ Y, torusAlgHom D v f = t := by
  rw [integralFormTorus_def] at ht
  refine Algebra.adjoin_le (S := (integralToralSubalgebra K₀ Y).map
    ((torusAlgHom D v).restrictScalars ℤ[T;T⁻¹])) ?_ ht
  rintro _ (⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩)
  · exact ⟨_, single_mem_integralToralSubalgebra y, by simp⟩
  · exact ⟨_, groupAlgebraEval_toralBinomialPolynomial_mem_integralToralSubalgebra y c n, by
      simp [toralBinomial_def]⟩

/-- `[Kᵢ; 0 choose n]` acts on vectors of weight `μ` by `[⟨μ, hᵢ⟩ choose n]` in `vᵢ`. -/
theorem specializedSimpleToralBinomial_smul_of_mem_toralWeightSpace {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) (i : ι) (n : ℕ) :
    specializedSimpleToralBinomial D R i n • m =
      algebraMap ℤ[T;T⁻¹] R (laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer i)).unit)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i)) n)) • m := by
  have hv := isGenericQuantumParameter_laurentParameter K₀
  obtain ⟨f, hf, hft⟩ :=
    exists_torusAlgHom_eq (simpleToralBinomial_mem_integralFormTorus D (i := i) (Or.inl hv) n)
  have hf' : f = groupAlgebraEval K₀ (D.simpleTorus i)
      (toralBinomialPolynomial (v ^ D.symmetrizer i) 0 n) := torusAlgHom_injective D v (by
    rw [hft, torusAlgHom_groupAlgebraEval, simpleToralBinomial_def, toralBinomial_def])
  obtain ⟨t, a, ht, ha, ham⟩ := exists_smul_eq_of_mem_integralToralSubalgebra (D := D) (R := R)
    (M := M) μ hf
  -- The value of `[Kᵢ; 0 choose n]` at the character `μ`.
  have hval : torusCharacter D (laurentParameterUnit K₀) μ f = algebraMap ℤ[T;T⁻¹] K₀
      (laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer i)).unit)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i)) n)) := by
    have hu : laurentParameterUnit K₀ ^ D.pairing μ (D.simpleTorus i) =
        (laurentParameterUnit K₀ ^ D.symmetrizer i) ^ D.pairing μ (D.coroot i) := by
      rw [D.simpleTorus_def, map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast]
    have h := laurentEval_zpow_toralBinomialPolynomial
      (laurentParameterUnit K₀ ^ D.symmetrizer i) (D.pairing μ (D.coroot i)) 0 (m := n) (by
        rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit]
        exact quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) n)
    rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit, add_zero] at h
    rw [hf', torusCharacter_groupAlgebraEval, hu, h, algebraMap_laurentEval_T]
  rw [← FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] K₀ (ha.symm.trans hval), ← ham m hm,
    specializedSimpleToralBinomial_def]
  congr 2
  exact Subtype.ext (hft.symm.trans ht.symm)

end TauCeti.QuantizedEnvelopingAlgebra
