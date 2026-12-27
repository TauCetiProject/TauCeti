/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Localized.DividedPower
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Localized.Specialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# The specialized integral form at a generic parameter

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure, and let `q ∈ K` be the image
of `v`. The specialized algebra `U_K = K ⊗_A U_A` (`IntegralFormBaseChange D K`) is defined for
every `q`. When `q` is not a root of unity, this file identifies it with the quantized enveloping
algebra `U_q` over `K` given by generators and relations: there is an isomorphism of `K`-algebras
`U_q ≃ U_K` sending `Eᵢ`, `Fᵢ`, `K_y` to `1 ⊗ Eᵢ`, `1 ⊗ Fᵢ`, `1 ⊗ K_y`. The field `K` may have any
characteristic, and `q` may be algebraic, for instance `q = 2`: no map of fields `ℚ(v) → K` is
used. Restriction along the isomorphism identifies `U_K`-modules with `U_q`-modules.

The relations of `U_q` hold in `U_K` because they hold in `U_A` once the denominators
`vᵢ - vᵢ⁻¹` are cleared, and these have nonzero image in `K`; the quantum Serre relations are
already relations between divided powers in `U_A`. The quantum factorials and the denominators of
the toral binomials also have nonzero image in `K`, so the divided powers and toral binomials can be
formed in `U_q`, and they map to the specialized ones in `U_K`. The map is surjective because the
specialized divided powers and toral binomials, together with the `1 ⊗ K_y`, generate `U_K`.

The inverse goes through the localized integral form `U_R`, over
`R = ℤ[v, v⁻¹, (vⁿ − 1)⁻¹ : n > 0]`. Inside `U_v`, Lusztig's form `U_A` lies in `U_R`, because
the quantum factorials and the denominators of the toral binomials are units of `R`. The
specialization `U_R → U_q`, given by `K ⊗_R U_R ≃ U_q`, restricts to `U_A`, and its scalar extension
`U_K → U_q` is a left inverse of `U_q → U_K`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.genericSpecialization`: the homomorphism `U_q → U_K`.
* `TauCeti.QuantizedEnvelopingAlgebra.genericSpecializationEquiv`: the isomorphism `U_q ≃ U_K`.

## Main results

* `genericSpecialization_quantumDividedPower_e`, `genericSpecialization_quantumDividedPower_f`,
  `genericSpecialization_toralBinomial`, `genericSpecialization_simpleToralBinomial`: it sends the
  divided powers and toral binomials of `U_q` to the specialized ones.
* `genericSpecialization_surjective`, `genericSpecialization_injective`,
  `genericSpecialization_bijective`: it is surjective, injective and bijective.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*,
  arXiv:1506.00826, §3, for the specialization of the localized integral form at a parameter that
  is not a root of unity.
-/

public section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- The field of fractions `ℚ(v)` of `ℤ[v, v⁻¹]`. -/
local notation "Qv" => FractionRing ℤ[T;T⁻¹]

/-! ### The quantum Serre relations -/

section Serre

variable {D K}

variable (hq : IsGenericQuantumParameter (laurentParameter K))
include hq

/-- The quantum Serre relations in `U_v` for a family whose divided powers lie in `U_A` give the
quantum Serre relations in `U_K` for the images. -/
private theorem serreSum_toSpecialized_eq_zero
    {x : ι → QuantizedEnvelopingAlgebra D (laurentParameter Qv)}
    (hx : ∀ i n, quantumDividedPower (laurentParameter Qv ^ D.symmetrizer i) (x i) n ∈
      integralForm D Qv) {i j : ι} (h : serreSum D (laurentParameter Qv) x i j = 0) :
    serreSum D (laurentParameter K) (fun l => toSpecialized D K ⟨_, hx l 1⟩) i j = 0 := by
  have hj :=
    (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv j).sub_inv_ne_zero
  have key : ∑ r ∈ range (D.serreLength i j + 1), (-1 : integralForm D Qv) ^ r *
      (⟨_, hx i r⟩ * ⟨_, hx j 1⟩ * ⟨_, hx i (D.serreLength i j - r)⟩) = 0 := by
    refine Subtype.ext ?_
    rw [serreSum_def] at h
    simpa [quantumDividedPower_one hj, Algebra.smul_def] using h
  have := congrArg (toSpecialized D K) key
  rw [serreSum_def]
  simp only [← toSpecialized_quantumDividedPower (D.symmetrizer_pos i) (hx i)
    (quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i)) _)]
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero, Algebra.smul_def] using this

private theorem serreSum_specializedDividedE_eq_zero {i j : ι} (hij : i ≠ j) :
    serreSum D (laurentParameter K) (fun l => specializedDividedE D K l 1) i j = 0 := by
  simp only [specializedDividedE_def, ← toSpecialized_apply]
  exact serreSum_toSpecialized_eq_zero hq quantumDividedPower_e_mem_integralForm
    (serreE_eq_zero D _ hij (quantumFactorial_ne_zero
      (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv _) _))

private theorem serreSum_specializedDividedF_eq_zero {i j : ι} (hij : i ≠ j) :
    serreSum D (laurentParameter K) (fun l => specializedDividedF D K l 1) i j = 0 := by
  simp only [specializedDividedF_def, ← toSpecialized_apply]
  exact serreSum_toSpecialized_eq_zero hq quantumDividedPower_f_mem_integralForm
    (serreF_eq_zero D _ hij (quantumFactorial_ne_zero
      (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv _) _))

end Serre

/-! ### The homomorphism -/

section Hom

variable (hq : IsGenericQuantumParameter (laurentParameter K))

/-- The elements `1 ⊗ Eᵢ`, `1 ⊗ Fᵢ`, `1 ⊗ K_y` of `U_K` satisfy the torus and mixed relations of
`U_q`. -/
private noncomputable def specializedTuple :
    WithoutSerre.GeneratorTuple D (laurentParameter K) (IntegralFormBaseChange D K) where
  e i := specializedDividedE D K i 1
  f i := specializedDividedF D K i 1
  k := specializedK D K
  k_zero := specializedK_zero D K
  k_mul_k := specializedK_mul_specializedK D K
  conjugate_e y i := by
    simpa only [algebraMap_T_eq_laurentParameter_zpow, Nat.cast_one, one_mul] using
      specializedK_mul_specializedDividedE_mul_specializedK_neg D K y i 1
  conjugate_f y i := by
    simpa only [algebraMap_T_eq_laurentParameter_zpow, Nat.cast_one, one_mul] using
      specializedK_mul_specializedDividedF_mul_specializedK_neg D K y i 1
  commutator_self i := by
    have hv :=
      (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv i).sub_inv_ne_zero
    have hT : algebraMap ℤ[T;T⁻¹] K (T (D.symmetrizer i) - T (-(D.symmetrizer i))) =
        laurentParameter K ^ D.symmetrizer i - (laurentParameter K ^ D.symmetrizer i)⁻¹ := by simp
    have hTv : algebraMap ℤ[T;T⁻¹] Qv (T (D.symmetrizer i) - T (-(D.symmetrizer i))) =
        laurentParameter Qv ^ D.symmetrizer i - (laurentParameter Qv ^ D.symmetrizer i)⁻¹ := by simp
    rw [eq_inv_smul_iff₀ (hq.pow (D.symmetrizer_pos i)).sub_inv_ne_zero, ← hT,
      specializedDividedE_def, specializedDividedF_def, specializedK_def, specializedK_def]
    simp only [← toSpecialized_apply D K, ← map_mul, ← map_sub]
    refine algebraMap_smul_toSpecialized D K ?_
    rw [hTv]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, quantumDividedPower_one hv]
    rw [e_mul_f_sub_f_mul_e_self, smul_inv_smul₀ hv, simpleK_def, simpleKInv_def]
  commutator_ne {i j} hij := by
    have hi :=
      (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv i).sub_inv_ne_zero
    have hj :=
      (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv j).sub_inv_ne_zero
    rw [specializedDividedE_def, specializedDividedF_def]
    simp only [← toSpecialized_apply D K, ← map_mul, ← map_sub]
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) (map_zero _)
    simpa [quantumDividedPower_one hi, quantumDividedPower_one hj] using
      e_mul_f_sub_f_mul_e_of_ne D (laurentParameter Qv) hij

private noncomputable def specializedGeneratorTuple :
    GeneratorTuple D (laurentParameter K) (IntegralFormBaseChange D K) :=
  .ofSerre (fun i => hq.pow (D.symmetrizer_pos i)) (specializedTuple D K hq)
    (fun _ _ hij => by
      simpa only [specializedTuple] using serreSum_specializedDividedE_eq_zero hq hij)
    (fun _ _ hij => by
      simpa only [specializedTuple] using serreSum_specializedDividedF_eq_zero hq hij)

private theorem specializedGeneratorTuple_toGeneratorTuple :
    (specializedGeneratorTuple D K hq).toGeneratorTuple = specializedTuple D K hq :=
  GeneratorTuple.ofSerre_toGeneratorTuple _ _ _ _

/-- When the image `q ∈ K` of `v` is not a root of unity, the homomorphism of `K`-algebras
`U_q → U_K` from the quantized enveloping algebra to the specialized integral form, sending
`Eᵢ`, `Fᵢ`, `K_y` to `1 ⊗ Eᵢ`, `1 ⊗ Fᵢ`, `1 ⊗ K_y`. -/
noncomputable def genericSpecialization :
    QuantizedEnvelopingAlgebra D (laurentParameter K) →ₐ[K] IntegralFormBaseChange D K :=
  lift (specializedGeneratorTuple D K hq)

@[simp] theorem genericSpecialization_e (i : ι) :
    genericSpecialization D K hq (e D _ i) = specializedDividedE D K i 1 := by
  rw [genericSpecialization, lift_e, specializedGeneratorTuple_toGeneratorTuple,
    specializedTuple]

@[simp] theorem genericSpecialization_f (i : ι) :
    genericSpecialization D K hq (f D _ i) = specializedDividedF D K i 1 := by
  rw [genericSpecialization, lift_f, specializedGeneratorTuple_toGeneratorTuple,
    specializedTuple]

@[simp] theorem genericSpecialization_k (y : Y) :
    genericSpecialization D K hq (k D _ y) = specializedK D K y := by
  rw [genericSpecialization, lift_k, specializedGeneratorTuple_toGeneratorTuple,
    specializedTuple]

@[simp] theorem genericSpecialization_simpleK (i : ι) :
    genericSpecialization D K hq (simpleK D _ i) = specializedK D K (D.simpleTorus i) := by
  rw [simpleK_def, genericSpecialization_k]

@[simp] theorem genericSpecialization_simpleKInv (i : ι) :
    genericSpecialization D K hq (simpleKInv D _ i) = specializedK D K (-D.simpleTorus i) := by
  rw [simpleKInv_def, genericSpecialization_k]

/- The next two rules have high priority: `map_quantumDividedPower` applies to the same terms, and
its result can only be simplified further with a proof that `[n]ᵢ! ≠ 0`. -/
/-- The divided power `Eᵢ^(n)` formed in `U_q` maps to the specialized divided power. -/
@[simp high] theorem genericSpecialization_quantumDividedPower_e (i : ι) (n : ℕ) :
    genericSpecialization D K hq
      (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D _ i) n) =
        specializedDividedE D K i n := by
  simp [quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i))]

/-- The divided power `Fᵢ^(n)` formed in `U_q` maps to the specialized divided power. -/
@[simp high] theorem genericSpecialization_quantumDividedPower_f (i : ι) (n : ℕ) :
    genericSpecialization D K hq
      (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D _ i) n) =
        specializedDividedF D K i n := by
  simp [quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i))]

include hq in
/-- The recursion of the toral binomials in `q^d`, with the denominator cleared and all scalars in
`A`. It is used in `U_q` and in `U_v`. -/
private theorem algebraMap_smul_toralBinomial_succ {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ) (m : ℕ) :
    algebraMap ℤ[T;T⁻¹] K (T (d * ((m : ℤ) + 1)) - T (d * (-((m : ℤ) + 1)))) •
        toralBinomial D (laurentParameter K) (laurentParameter K ^ d) y c (m + 1) =
      toralBinomial D (laurentParameter K) (laurentParameter K ^ d) y c m *
        (algebraMap ℤ[T;T⁻¹] K (T (d * (c - m))) • k D _ y -
          algebraMap ℤ[T;T⁻¹] K (T (d * ((m : ℤ) - c))) • k D _ (-y)) := by
  simpa only [← toralBinomial_def, val_kUnitsHom, val_inv_kUnitsHom, map_sub,
    algebraMap_T_eq_laurentParameter_zpow, zpow_mul, zpow_natCast] using
    smul_laurentEval_toralBinomialPolynomial_succ (zpow_sub_zpow_neg_ne_zero (hq.pow hd) m) c
      (kUnitsHom D (laurentParameter K) (.ofAdd y))

/-- The toral binomials in `q^d` formed in `U_q` map to the images of the toral binomials in `v^d`,
as soon as the latter lie in `U_A`. -/
private theorem genericSpecialization_toralBinomial_pow {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ)
    (h : ∀ n, toralBinomial D (laurentParameter Qv) (laurentParameter Qv ^ d) y c n ∈
      integralForm D Qv) (n : ℕ) :
    genericSpecialization D K hq
      (toralBinomial D (laurentParameter K) (laurentParameter K ^ d) y c n) =
        toSpecialized D K ⟨_, h n⟩ := by
  induction n with
  | zero =>
    rw [toralBinomial_zero, map_one, ← map_one (toSpecialized D K)]
    exact congrArg _ (Subtype.ext (toralBinomial_zero D _ _ y c).symm)
  | succ m ih =>
    let a : ℤ[T;T⁻¹] := T (d * ((m : ℤ) + 1)) - T (d * (-((m : ℤ) + 1)))
    let b : ℤ[T;T⁻¹] := T (d * (c - m))
    let b' : ℤ[T;T⁻¹] := T (d * ((m : ℤ) - c))
    have ha : algebraMap ℤ[T;T⁻¹] K a ≠ 0 := by
      simpa only [a, map_sub, algebraMap_T_eq_laurentParameter_zpow, zpow_mul, zpow_natCast]
        using zpow_sub_zpow_neg_ne_zero (hq.pow hd) m
    -- The recursion in `U_q`, mapped to `U_K`.
    have hU : algebraMap ℤ[T;T⁻¹] K a • genericSpecialization D K hq
          (toralBinomial D (laurentParameter K) (laurentParameter K ^ d) y c (m + 1)) =
        toSpecialized D K ⟨_, h m⟩ * (algebraMap ℤ[T;T⁻¹] K b • specializedK D K y -
          algebraMap ℤ[T;T⁻¹] K b' • specializedK D K (-y)) := by
      rw [← map_smul, algebraMap_smul_toralBinomial_succ D K hq hd, map_mul, ih]
      simp only [map_sub, map_smul, genericSpecialization_k, b, b']
    -- The recursion in `U_v`, which is a relation in `U_A`, carried to `U_K`.
    have hA : algebraMap ℤ[T;T⁻¹] K a • toSpecialized D K ⟨_, h (m + 1)⟩ =
        toSpecialized D K ⟨_, h m⟩ * (algebraMap ℤ[T;T⁻¹] K b • specializedK D K y -
          algebraMap ℤ[T;T⁻¹] K b' • specializedK D K (-y)) := by
      rw [algebraMap_smul_toSpecialized D K (y := ⟨_, h m⟩ *
        (b • ⟨_, k_mem_integralForm y⟩ - b' • ⟨_, k_mem_integralForm (-y)⟩))]
      · simp only [map_mul, map_sub, map_smul, algebraMap_smul, specializedK_def,
          toSpecialized_apply]
      · simpa only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_smul, algebraMap_smul]
          using algebraMap_smul_toralBinomial_succ D Qv
            (isGenericQuantumParameter_laurentParameter Qv) hd y c m
    exact smul_right_injective _ ha (hU.trans hA.symm)

/-- The toral binomial `[K_y; c choose n]` formed in `U_q` maps to the specialized one. -/
@[simp] theorem genericSpecialization_toralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    genericSpecialization D K hq
      (toralBinomial D (laurentParameter K) (laurentParameter K) y c n) =
        specializedToralBinomial D K y c n := by
  have h := genericSpecialization_toralBinomial_pow D K hq one_pos y c
    (by simpa only [pow_one] using toralBinomial_mem_integralForm y c) n
  simpa only [pow_one, specializedToralBinomial_def,
    toSpecialized_apply] using h

/-- The simple-coroot binomial `[Kᵢ; 0 choose n]` formed in `U_q` maps to the specialized one. -/
@[simp] theorem genericSpecialization_simpleToralBinomial (i : ι) (n : ℕ) :
    genericSpecialization D K hq (simpleToralBinomial D (laurentParameter K) i n) =
      specializedSimpleToralBinomial D K i n := by
  have h := genericSpecialization_toralBinomial_pow D K hq (D.symmetrizer_pos i) (D.simpleTorus i) 0
    (by simpa only [simpleToralBinomial_def] using simpleToralBinomial_mem_integralForm i) n
  simpa only [simpleToralBinomial_def, specializedSimpleToralBinomial_def,
    toSpecialized_apply] using h

/-- When `q` is not a root of unity, `U_q → U_K` is surjective: the specialized algebra `U_K` is
generated by the `1 ⊗ Eᵢ`, `1 ⊗ Fᵢ` and `1 ⊗ K_y`. -/
theorem genericSpecialization_surjective :
    Function.Surjective (genericSpecialization D K hq) := by
  -- The image contains `1 ⊗ x` for every generator `x` of `U_A`.
  have key : integralFormGenerators D Qv ⊆ {x | ∀ hx : x ∈ integralForm D Qv,
      (1 : K) ⊗ₜ[ℤ[T;T⁻¹]] (⟨x, hx⟩ : integralForm D Qv) ∈
        (genericSpecialization D K hq).range} := by
    simp only [integralFormGenerators_subset_iff, Set.mem_ofPred_eq]
    exact ⟨fun i m _ => ⟨_, (genericSpecialization_quantumDividedPower_e D K hq i m).trans
        (specializedDividedE_def D K i m)⟩,
      fun i m _ => ⟨_, (genericSpecialization_quantumDividedPower_f D K hq i m).trans
        (specializedDividedF_def D K i m)⟩,
      fun y _ => ⟨_, (genericSpecialization_k D K hq y).trans (specializedK_def D K y)⟩,
      fun i m _ => ⟨_, (genericSpecialization_simpleToralBinomial D K hq i m).trans
        (specializedSimpleToralBinomial_def D K i m)⟩,
      fun y c m _ => ⟨_, (genericSpecialization_toralBinomial D K hq y c m).trans
        (specializedToralBinomial_def D K y c m)⟩⟩
  rw [← AlgHom.range_eq_top, eq_top_iff]
  refine (adjoin_one_tmul_image_integralFormGenerators D K).ge.trans (Algebra.adjoin_le ?_)
  rintro _ ⟨⟨x, hx⟩, hxs, rfl⟩
  exact key hxs hx

/-! ### Injectivity

The left inverse `U_K → U_q` is the scalar extension of `U_A → U_R → U_q`. Here `R` acts on `ℚ(v)`
and on `K` by sending its parameter to `v`, respectively `q`. The images of the parameter are then
only propositionally equal to `v` and `q`, and `parameterCast` identifies the corresponding
quantized enveloping algebras. -/

section Injective

local notation "𝓡" => SerreCoefficientRing

/-- The quantized enveloping algebras at two equal parameters are isomorphic, generator for
generator. -/
private noncomputable def parameterCast {L : Type*} [Field L] {q₁ q₂ : L} (h : q₁ = q₂) :
    QuantizedEnvelopingAlgebra D q₁ ≃ₐ[L] QuantizedEnvelopingAlgebra D q₂ :=
  h ▸ AlgEquiv.refl

section ParameterCast

variable {L : Type*} [Field L] {q₁ q₂ : L} (h : q₁ = q₂)

private theorem parameterCast_e (i : ι) : parameterCast D h (e D q₁ i) = e D q₂ i := by
  subst h
  rfl

private theorem parameterCast_f (i : ι) : parameterCast D h (f D q₁ i) = f D q₂ i := by
  subst h
  rfl

private theorem parameterCast_k (y : Y) : parameterCast D h (k D q₁ y) = k D q₂ y := by
  subst h
  rfl

private theorem parameterCast_toralBinomial (u : L) (y : Y) (c : ℤ) (m : ℕ) :
    parameterCast D h (toralBinomial D q₁ u y c m) = toralBinomial D q₂ u y c m := by
  subst h
  rfl

end ParameterCast

/-- `R` acts on `ℚ(v)` by sending its parameter to `v`. -/
private noncomputable abbrev fractionRingSerreAlgebra : Algebra 𝓡 Qv :=
  (SerreCoefficientRing.specialize (isGenericQuantumParameter_laurentParameter Qv)).toAlgebra

attribute [local instance] fractionRingSerreAlgebra

private theorem algebraMap_parameter_fractionRing :
    algebraMap 𝓡 Qv (SerreCoefficientRing.parameter : 𝓡) = laurentParameter Qv :=
  SerreCoefficientRing.specialize_parameter _

/-- `R` embeds in `ℚ(v)`, because `v` is transcendental over `ℤ`. -/
private instance : FaithfulSMul 𝓡 Qv :=
  (faithfulSMul_iff_algebraMap_injective 𝓡 Qv).2
    ((SerreCoefficientRing.specialize_injective_iff _).2 (transcendental_laurentParameter Qv))

/-- Lusztig's integral form `U_A` lies in the localized integral form `U_R`. -/
private theorem parameterCast_mem_localizedForm
    {x : QuantizedEnvelopingAlgebra D (laurentParameter Qv)} (hx : x ∈ integralForm D Qv) :
    parameterCast D algebraMap_parameter_fractionRing.symm x ∈ localizedForm D Qv := by
  have hgen : integralFormGenerators D Qv ⊆
      {x | parameterCast D algebraMap_parameter_fractionRing.symm x ∈ localizedForm D Qv} := by
    refine (integralFormGenerators_subset_iff D Qv).2
      ⟨fun i m => ?_, fun i m => ?_, fun y => ?_, fun i m => ?_, fun y c m => ?_⟩ <;>
      simp only [Set.mem_ofPred_eq]
    · rw [map_quantumDividedPower, parameterCast_e, ← algebraMap_parameter_fractionRing]
      exact quantumDividedPower_e_mem_localizedForm D i m
    · rw [map_quantumDividedPower, parameterCast_f, ← algebraMap_parameter_fractionRing]
      exact quantumDividedPower_f_mem_localizedForm D i m
    · rw [parameterCast_k]
      exact k_mem_localizedForm D Qv y
    · rw [simpleToralBinomial_def, parameterCast_toralBinomial,
        ← algebraMap_parameter_fractionRing]
      exact toralBinomial_pow_mem_localizedForm D _ _ 0 m
    · rw [parameterCast_toralBinomial, ← algebraMap_parameter_fractionRing]
      exact toralBinomial_mem_localizedForm D y c m
  rw [integralForm_def] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hgen hx
  | algebraMap a =>
    rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] Qv, AlgEquiv.commutes,
      ← SerreCoefficientRing.algebraMap_ofLaurentPolynomial
        (algebraMap_parameter_fractionRing.trans (laurentParameter_def Qv)),
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mul x y _ _ hx hy => simpa only [map_mul] using mul_mem hx hy

/-- The inclusion `U_A → U_R`. -/
private noncomputable def integralFormToLocalized : integralForm D Qv →+* localizedForm D Qv :=
  RingHom.codRestrict
    ((parameterCast D algebraMap_parameter_fractionRing.symm).toAlgHom.toRingHom.comp
      (integralForm D Qv).val.toRingHom)
    (localizedForm D Qv) fun x => parameterCast_mem_localizedForm D x.property

private theorem coe_integralFormToLocalized (x : integralForm D Qv) :
    (integralFormToLocalized D x : QuantizedEnvelopingAlgebra D _) =
      parameterCast D algebraMap_parameter_fractionRing.symm (x : QuantizedEnvelopingAlgebra D _) :=
  (rfl)

private theorem integralFormToLocalized_algebraMap (a : ℤ[T;T⁻¹]) :
    integralFormToLocalized D (algebraMap ℤ[T;T⁻¹] _ a) =
      algebraMap 𝓡 _ (SerreCoefficientRing.ofLaurentPolynomial a) := by
  refine Subtype.ext ?_
  rw [coe_integralFormToLocalized, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] Qv, AlgEquiv.commutes,
    ← SerreCoefficientRing.algebraMap_ofLaurentPolynomial
        (algebraMap_parameter_fractionRing.trans (laurentParameter_def Qv)),
    ← IsScalarTower.algebraMap_apply, Subalgebra.coe_algebraMap]

variable [Algebra 𝓡 K] (hK : algebraMap 𝓡 K (SerreCoefficientRing.parameter : 𝓡) =
  laurentParameter K)

/-- The specialization `U_A → U_q`, through `U_R`. -/
private noncomputable def integralFormToGeneric :
    integralForm D Qv →ₐ[ℤ[T;T⁻¹]] QuantizedEnvelopingAlgebra D (laurentParameter K) where
  __ := (parameterCast D hK).toAlgHom.toRingHom.comp
    ((localizedFormSpecialize D Qv K).toRingHom.comp (integralFormToLocalized D))
  commutes' a := by
    simp only [AlgHom.toRingHom_eq_coe, AlgEquiv.toAlgHom_toRingHom, RingHom.toMonoidHom_eq_coe,
      OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_ofClass, RingHom.coe_comp,
      RingHom.coe_coe, Function.comp_apply, integralFormToLocalized_algebraMap, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply 𝓡 K (QuantizedEnvelopingAlgebra D _), AlgEquiv.commutes,
      SerreCoefficientRing.algebraMap_ofLaurentPolynomial
        (hK.trans (laurentParameter_def K)), ← IsScalarTower.algebraMap_apply]

private theorem integralFormToGeneric_apply (x : integralForm D Qv)
    {y : QuantizedEnvelopingAlgebra D _} (hy : y ∈ localizedForm D Qv)
    (hxy : parameterCast D algebraMap_parameter_fractionRing.symm
      (x : QuantizedEnvelopingAlgebra D _) = y) :
    integralFormToGeneric D K hK x =
      parameterCast D hK (localizedFormSpecialize D Qv K ⟨y, hy⟩) := by
  have : integralFormToLocalized D x = ⟨y, hy⟩ := Subtype.ext hxy
  simp [integralFormToGeneric, this]

/-- The scalar extension `U_K → U_q` of the specialization `U_A → U_q` is a left inverse of
`U_q → U_K`. -/
private theorem liftEquiv_integralFormToGeneric_comp_genericSpecialization
    (hq : IsGenericQuantumParameter (laurentParameter K)) :
    (AlgHom.liftEquiv ℤ[T;T⁻¹] K _ _ (integralFormToGeneric D K hK)).comp
      (genericSpecialization D K hq) = AlgHom.id K _ := by
  have hd (i : ι) :=
    (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv i).sub_inv_ne_zero
  apply hom_ext <;> intro
  · simp only [AlgHom.comp_apply, genericSpecialization_e, specializedDividedE_def,
      AlgHom.liftEquiv_tmul, one_smul, AlgHom.id_apply]
    rw [integralFormToGeneric_apply D K hK _ (e_mem_localizedForm D Qv _)
      (by simp only [quantumDividedPower_one (hd _)]; exact parameterCast_e D _ _),
      localizedFormSpecialize_e, parameterCast_e]
  · simp only [AlgHom.comp_apply, genericSpecialization_f, specializedDividedF_def,
      AlgHom.liftEquiv_tmul, one_smul, AlgHom.id_apply]
    rw [integralFormToGeneric_apply D K hK _ (f_mem_localizedForm D Qv _)
      (by simp only [quantumDividedPower_one (hd _)]; exact parameterCast_f D _ _),
      localizedFormSpecialize_f, parameterCast_f]
  · simp only [AlgHom.comp_apply, genericSpecialization_k, specializedK_def,
      AlgHom.liftEquiv_tmul, one_smul, AlgHom.id_apply]
    rw [integralFormToGeneric_apply D K hK _ (k_mem_localizedForm D Qv _)
      (parameterCast_k D _ _), localizedFormSpecialize_k, parameterCast_k]

end Injective

variable (hq : IsGenericQuantumParameter (laurentParameter K))

/-- When `q` is not a root of unity, `U_q → U_K` is injective. -/
theorem genericSpecialization_injective :
    Function.Injective (genericSpecialization D K hq) := by
  let : Algebra SerreCoefficientRing K := (SerreCoefficientRing.specialize hq).toAlgebra
  have h := liftEquiv_integralFormToGeneric_comp_genericSpecialization D K
    (SerreCoefficientRing.specialize_parameter hq) hq
  exact Function.LeftInverse.injective (g := AlgHom.liftEquiv ℤ[T;T⁻¹] K _ _ _)
    fun x => by simpa using DFunLike.congr_fun h x

/-- When `q` is not a root of unity, `U_q → U_K` is bijective. -/
theorem genericSpecialization_bijective :
    Function.Bijective (genericSpecialization D K hq) :=
  ⟨genericSpecialization_injective D K hq, genericSpecialization_surjective D K hq⟩

/-- **The generic specialization.** When `q ∈ K` is not a root of unity, the quantized enveloping
algebra `U_q` over `K` is isomorphic to the specialization `U_K = K ⊗_A U_A` of Lusztig's integral
form, by `Eᵢ ↦ 1 ⊗ Eᵢ`, `Fᵢ ↦ 1 ⊗ Fᵢ`, `K_y ↦ 1 ⊗ K_y`. -/
noncomputable def genericSpecializationEquiv :
    QuantizedEnvelopingAlgebra D (laurentParameter K) ≃ₐ[K] IntegralFormBaseChange D K :=
  .ofBijective (genericSpecialization D K hq) (genericSpecialization_bijective D K hq)

@[simp] theorem coe_genericSpecializationEquiv :
    ⇑(genericSpecializationEquiv D K hq) = genericSpecialization D K hq :=
  (rfl)

@[simp] theorem genericSpecializationEquiv_symm_specializedDividedE (i : ι) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedDividedE D K i n) =
      quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D _ i) n :=
  (AlgEquiv.symm_apply_eq _).2 (genericSpecialization_quantumDividedPower_e D K hq i n).symm

@[simp] theorem genericSpecializationEquiv_symm_specializedDividedF (i : ι) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedDividedF D K i n) =
      quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D _ i) n :=
  (AlgEquiv.symm_apply_eq _).2 (genericSpecialization_quantumDividedPower_f D K hq i n).symm

@[simp] theorem genericSpecializationEquiv_symm_specializedK (y : Y) :
    (genericSpecializationEquiv D K hq).symm (specializedK D K y) = k D _ y :=
  (AlgEquiv.symm_apply_eq _).2 (genericSpecialization_k D K hq y).symm

@[simp] theorem genericSpecializationEquiv_symm_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedToralBinomial D K y c n) =
      toralBinomial D (laurentParameter K) (laurentParameter K) y c n :=
  (AlgEquiv.symm_apply_eq _).2 (genericSpecialization_toralBinomial D K hq y c n).symm

@[simp] theorem genericSpecializationEquiv_symm_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedSimpleToralBinomial D K i n) =
      simpleToralBinomial D (laurentParameter K) i n :=
  (AlgEquiv.symm_apply_eq _).2 (genericSpecialization_simpleToralBinomial D K hq i n).symm

end Hom

end QuantizedEnvelopingAlgebra

end TauCeti
