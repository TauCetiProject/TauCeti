/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# The specialized integral form at a generic parameter

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure, and let `q ∈ K` be the image
of `v`. The specialized algebra `U_K = K ⊗_A U_A` (`IntegralFormBaseChange D K`) is defined for
every `q`. When `q` is not a root of unity, this file compares it with the quantized enveloping
algebra `U_q` over `K` given by generators and relations: there is a surjective homomorphism of
`K`-algebras `U_q → U_K` sending `Eᵢ`, `Fᵢ`, `K_y` to `1 ⊗ Eᵢ`, `1 ⊗ Fᵢ`, `1 ⊗ K_y`. The field `K`
may have any characteristic. So every `U_K`-module is a `U_q`-module with the same submodules.

The relations of `U_q` hold in `U_K` because they hold in `U_A` once the denominators
`vᵢ - vᵢ⁻¹` are cleared, and these have nonzero image in `K`; the quantum Serre relations are
already relations between divided powers in `U_A`. The quantum factorials and the denominators of
the toral binomials also have nonzero image in `K`, so the divided powers and toral binomials can be
formed in `U_q`, and they map to the specialized ones in `U_K`. The map is surjective because the
specialized divided powers and toral binomials, together with the `1 ⊗ K_y`, generate `U_K`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.genericSpecialization`: the homomorphism `U_q → U_K`.

## Main results

* `genericSpecialization_quantumDividedPower_e`, `genericSpecialization_quantumDividedPower_f`,
  `genericSpecialization_toralBinomial`, `genericSpecialization_simpleToralBinomial`: it sends the
  divided powers and toral binomials of `U_q` to the specialized ones.
* `genericSpecialization_surjective`: it is surjective.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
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
    ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos j)).sub_inv_ne_zero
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
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos _)) _))

private theorem serreSum_specializedDividedF_eq_zero {i j : ι} (hij : i ≠ j) :
    serreSum D (laurentParameter K) (fun l => specializedDividedF D K l 1) i j = 0 := by
  simp only [specializedDividedF_def, ← toSpecialized_apply]
  exact serreSum_toSpecialized_eq_zero hq quantumDividedPower_f_mem_integralForm
    (serreF_eq_zero D _ hij (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos _)) _))

end Serre

/-! ### The homomorphism -/

section Hom

variable (hq : IsGenericQuantumParameter (laurentParameter K))

omit hq in
/-- If `K_y x K_(-y) = v^n x` in `U_v` for an element `x = x^(1)` of `U_A`, then the same relation
holds in `U_K`, with `q` in place of `v`. -/
private theorem specializedK_mul_toSpecialized_mul_specializedK {d : ℕ} (hd : 0 < d)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter Qv)}
    (hx : quantumDividedPower (laurentParameter Qv ^ d) x 1 ∈ integralForm D Qv) {y : Y} {n : ℤ}
    (h : k D _ y * x * k D _ (-y) = laurentParameter Qv ^ n • x) :
    specializedK D K y * toSpecialized D K ⟨_, hx⟩ * specializedK D K (-y) =
      laurentParameter K ^ n • toSpecialized D K ⟨_, hx⟩ := by
  have hv := ((isGenericQuantumParameter_laurentParameter Qv).pow hd).sub_inv_ne_zero
  rw [← algebraMap_T_eq_laurentParameter_zpow, specializedK_def, specializedK_def]
  simp only [← toSpecialized_apply D K, ← map_mul]
  refine (algebraMap_smul_toSpecialized D K ?_).symm
  rw [algebraMap_T_eq_laurentParameter_zpow]
  simpa [quantumDividedPower_one hv] using h.symm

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
    rw [specializedDividedE_def, ← toSpecialized_apply]
    exact specializedK_mul_toSpecialized_mul_specializedK D K (D.symmetrizer_pos i) _
      (k_mul_e_mul_k_neg D _ y i)
  conjugate_f y i := by
    rw [specializedDividedF_def, ← toSpecialized_apply]
    exact specializedK_mul_toSpecialized_mul_specializedK D K (D.symmetrizer_pos i) _
      (k_mul_f_mul_k_neg D _ y i)
  commutator_self i := by
    have hv :=
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos i)).sub_inv_ne_zero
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
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos i)).sub_inv_ne_zero
    have hj :=
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos j)).sub_inv_ne_zero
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

omit hq [Algebra ℤ[T;T⁻¹] K] in
/-- The generators of `U_A`, as elements of `U_A`, generate it. -/
private theorem adjoin_preimage_integralFormGenerators :
    Algebra.adjoin ℤ[T;T⁻¹]
      ((↑) ⁻¹' integralFormGenerators D Qv : Set (integralForm D Qv)) = ⊤ := by
  have h (S : Subalgebra ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D (laurentParameter Qv)))
      (hS : S = Algebra.adjoin ℤ[T;T⁻¹] (integralFormGenerators D Qv)) :
      Algebra.adjoin ℤ[T;T⁻¹] ((↑) ⁻¹' integralFormGenerators D Qv : Set S) = ⊤ := by
    subst hS
    exact Algebra.adjoin_adjoin_coe_preimage
  exact h _ (integralForm_def D Qv)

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
  refine (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) _
    (adjoin_preimage_integralFormGenerators D)).ge.trans (Algebra.adjoin_le ?_)
  rintro _ ⟨⟨x, hx⟩, hxs, rfl⟩
  exact key hxs hx

end Hom

end QuantizedEnvelopingAlgebra

end TauCeti
