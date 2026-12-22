/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic
import TauCeti.QuantumGroups.QuantumInteger.Laurent.FactorialEval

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
already relations between divided powers in `U_A`. The map is surjective because the quantum
factorials and the denominators of the toral binomials also have nonzero image in `K`, so the
divided powers and binomials that generate `U_A` map to the divided powers and binomials formed
in `U_q`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.genericSpecialization`: the homomorphism `U_q → U_K`.

## Main results

* `quantumDividedPower_specializedDividedE`, `quantumDividedPower_specializedDividedF`: in `U_K`
  the specialized divided powers are `Eᵢⁿ / [n]ᵢ!` and `Fᵢⁿ / [n]ᵢ!`, when `[n]ᵢ! ≠ 0`.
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

/-! ### Clearing denominators -/

/-- The field of fractions `ℚ(v)` of `ℤ[v, v⁻¹]`. -/
local notation "Qv" => FractionRing ℤ[T;T⁻¹]

/-- The homomorphism `U_A → U_K`, `x ↦ 1 ⊗ x`. -/
private noncomputable abbrev toSpecialized :
    integralForm D Qv →ₐ[ℤ[T;T⁻¹]] IntegralFormBaseChange D K :=
  Algebra.TensorProduct.includeRight

/-- An identity `a x = y` in `U_v`, with `a ∈ A` and `x, y ∈ U_A`, holds in `U_K`. This is how the
relations of `U_v`, whose denominators are cleared by `a`, are carried to `U_K`. -/
private theorem algebraMap_smul_toSpecialized {a : ℤ[T;T⁻¹]} {x y : integralForm D Qv}
    (h : algebraMap ℤ[T;T⁻¹] Qv a • (x : QuantizedEnvelopingAlgebra D (laurentParameter Qv)) = y) :
    algebraMap ℤ[T;T⁻¹] K a • toSpecialized D K x = toSpecialized D K y := by
  rw [algebraMap_smul, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subalgebra.coe_smul, ← h, algebraMap_smul]

/-- `v^(dn) ∈ A` maps to `(q^d)^n`. -/
private theorem algebraMap_T_mul (d : ℕ) (n : ℤ) :
    algebraMap ℤ[T;T⁻¹] K (T (d * n)) = (laurentParameter K ^ d) ^ n := by
  rw [algebraMap_T_eq_laurentParameter_zpow, zpow_mul, zpow_natCast]

/-- `v^d - v^(-d) ∈ A` maps to `q^d - q^(-d)`. -/
private theorem algebraMap_T_sub_T_neg (d : ℕ) :
    algebraMap ℤ[T;T⁻¹] K (T d - T (-d)) =
      laurentParameter K ^ d - (laurentParameter K ^ d)⁻¹ := by
  simp

/-- The quantum factorial `[n]!` in `v^d`, as an element of `A`. -/
private noncomputable def factorialPow (d n : ℕ) : ℤ[T;T⁻¹] :=
  laurentEval ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d) (laurentQuantumFactorial n)

private theorem algebraMap_factorialPow {d n : ℕ}
    (hn : quantumFactorial (laurentParameter K ^ d) n ≠ 0) :
    algebraMap ℤ[T;T⁻¹] K (factorialPow d n) = quantumFactorial (laurentParameter K ^ d) n := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp [factorialPow]
  have hu : algebraMap ℤ[T;T⁻¹] K ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ d : ℤ[T;T⁻¹]ˣ) =
      laurentParameter K ^ d := by simp
  rw [factorialPow, map_laurentEval_laurentQuantumFactorial _
    (by rw [hu]; exact sub_inv_ne_zero_of_quantumFactorial_ne_zero hn₀ hn), hu]

/-! ### Divided powers and the quantum Serre relations -/

section DividedPower

variable {D K}

/-- If all divided powers `x^(n)` in `v^d` lie in `U_A`, then the image of `x^(n)` in `U_K` is the
divided power in `q^d` of the image of `x^(1) = x`, for every `n` with `[n]! ≠ 0` in `q^d`. -/
private theorem toSpecialized_quantumDividedPower {d : ℕ} (hd : 0 < d)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter Qv)}
    (hx : ∀ n, quantumDividedPower (laurentParameter Qv ^ d) x n ∈ integralForm D Qv) {n : ℕ}
    (hn : quantumFactorial (laurentParameter K ^ d) n ≠ 0) :
    toSpecialized D K ⟨_, hx n⟩ =
      quantumDividedPower (laurentParameter K ^ d) (toSpecialized D K ⟨_, hx 1⟩) n := by
  have hv := (isGenericQuantumParameter_laurentParameter Qv).pow hd
  have hvn := quantumFactorial_ne_zero hv n
  rw [quantumDividedPower_def (laurentParameter K ^ d), eq_inv_smul_iff₀ hn,
    ← algebraMap_factorialPow K hn, ← map_pow]
  refine algebraMap_smul_toSpecialized D K ?_
  rw [algebraMap_factorialPow Qv hvn, Subalgebra.coe_pow]
  dsimp only
  rw [quantumDividedPower_one hv.sub_inv_ne_zero, quantumDividedPower_def, smul_inv_smul₀ hvn]

variable (D K) in
/-- **Divided powers in `U_K`**: `1 ⊗ Eᵢ^(n)` is `(1 ⊗ Eᵢ)ⁿ / [n]ᵢ!` if `[n]ᵢ! ≠ 0`. This holds for
every `n` when `q` is not a root of unity. -/
@[simp] theorem quantumDividedPower_specializedDividedE {i : ι} {n : ℕ}
    (hn : quantumFactorial (laurentParameter K ^ D.symmetrizer i) n ≠ 0) :
    quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (specializedDividedE D K i 1) n =
      specializedDividedE D K i n := by
  rw [specializedDividedE_def, specializedDividedE_def]
  exact (toSpecialized_quantumDividedPower (D.symmetrizer_pos i)
    (quantumDividedPower_e_mem_integralForm i) hn).symm

variable (D K) in
/-- **Divided powers in `U_K`**: `1 ⊗ Fᵢ^(n)` is `(1 ⊗ Fᵢ)ⁿ / [n]ᵢ!` if `[n]ᵢ! ≠ 0`. This holds for
every `n` when `q` is not a root of unity. -/
@[simp] theorem quantumDividedPower_specializedDividedF {i : ι} {n : ℕ}
    (hn : quantumFactorial (laurentParameter K ^ D.symmetrizer i) n ≠ 0) :
    quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (specializedDividedF D K i 1) n =
      specializedDividedF D K i n := by
  rw [specializedDividedF_def, specializedDividedF_def]
  exact (toSpecialized_quantumDividedPower (D.symmetrizer_pos i)
    (quantumDividedPower_f_mem_integralForm i) hn).symm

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
  simp only [specializedDividedE_def]
  exact serreSum_toSpecialized_eq_zero hq quantumDividedPower_e_mem_integralForm
    (serreE_eq_zero D _ hij (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos _)) _))

private theorem serreSum_specializedDividedF_eq_zero {i j : ι} (hij : i ≠ j) :
    serreSum D (laurentParameter K) (fun l => specializedDividedF D K l 1) i j = 0 := by
  simp only [specializedDividedF_def]
  exact serreSum_toSpecialized_eq_zero hq quantumDividedPower_f_mem_integralForm
    (serreF_eq_zero D _ hij (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos _)) _))

end DividedPower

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
  simp only [← Algebra.TensorProduct.includeRight_apply, ← map_mul]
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
    rw [specializedDividedE_def]
    exact specializedK_mul_toSpecialized_mul_specializedK D K (D.symmetrizer_pos i) _
      (k_mul_e_mul_k_neg D _ y i)
  conjugate_f y i := by
    rw [specializedDividedF_def]
    exact specializedK_mul_toSpecialized_mul_specializedK D K (D.symmetrizer_pos i) _
      (k_mul_f_mul_k_neg D _ y i)
  commutator_self i := by
    have hv :=
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos i)).sub_inv_ne_zero
    rw [eq_inv_smul_iff₀ (hq.pow (D.symmetrizer_pos i)).sub_inv_ne_zero, ← algebraMap_T_sub_T_neg,
      specializedDividedE_def, specializedDividedF_def, specializedK_def, specializedK_def]
    simp only [← Algebra.TensorProduct.includeRight_apply, ← map_mul, ← map_sub]
    refine algebraMap_smul_toSpecialized D K ?_
    rw [algebraMap_T_sub_T_neg]
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, quantumDividedPower_one hv]
    rw [e_mul_f_sub_f_mul_e_self, smul_inv_smul₀ hv, simpleK_def, simpleKInv_def]
  commutator_ne {i j} hij := by
    have hi :=
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos i)).sub_inv_ne_zero
    have hj :=
      ((isGenericQuantumParameter_laurentParameter Qv).pow (D.symmetrizer_pos j)).sub_inv_ne_zero
    rw [specializedDividedE_def, specializedDividedF_def]
    simp only [← Algebra.TensorProduct.includeRight_apply, ← map_mul, ← map_sub]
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

/-- The divided power `Eᵢ^(n)` formed in `U_q` maps to the specialized divided power. -/
theorem genericSpecialization_quantumDividedPower_e (i : ι) (n : ℕ) :
    genericSpecialization D K hq
      (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D _ i) n) =
        specializedDividedE D K i n := by
  simp [quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i))]

/-- The divided power `Fᵢ^(n)` formed in `U_q` maps to the specialized divided power. -/
theorem genericSpecialization_quantumDividedPower_f (i : ι) (n : ℕ) :
    genericSpecialization D K hq
      (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D _ i) n) =
        specializedDividedF D K i n := by
  simp [quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i))]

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
    rw [toralBinomial_succ, map_mul, ih, map_smul, map_sub, map_smul, map_smul,
      genericSpecialization_k, genericSpecialization_k, mul_smul_comm,
      inv_smul_eq_iff₀ (zpow_sub_zpow_neg_ne_zero (hq.pow hd) m),
      specializedK_def, specializedK_def]
    simp only [← algebraMap_T_mul, ← map_sub, ← Algebra.TensorProduct.includeRight_apply]
    rw [algebraMap_smul, algebraMap_smul]
    simp only [← map_smul, ← map_sub, ← map_mul]
    refine (algebraMap_smul_toSpecialized D K ?_).symm
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_smul]
    simp only [← algebraMap_smul Qv (_ : ℤ[T;T⁻¹]) (_ : QuantizedEnvelopingAlgebra D _), map_sub,
      algebraMap_T_mul]
    rw [toralBinomial_succ, mul_smul_comm,
      smul_inv_smul₀
        (zpow_sub_zpow_neg_ne_zero ((isGenericQuantumParameter_laurentParameter Qv).pow hd) m)]

/-- The toral binomial `[K_y; c choose n]` formed in `U_q` maps to the specialized one. -/
@[simp] theorem genericSpecialization_toralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    genericSpecialization D K hq
      (toralBinomial D (laurentParameter K) (laurentParameter K) y c n) =
        specializedToralBinomial D K y c n := by
  have h := genericSpecialization_toralBinomial_pow D K hq one_pos y c
    (by simpa only [pow_one] using toralBinomial_mem_integralForm y c) n
  simpa only [pow_one, specializedToralBinomial_def,
    Algebra.TensorProduct.includeRight_apply] using h

/-- The simple-coroot binomial `[Kᵢ; 0 choose n]` formed in `U_q` maps to the specialized one. -/
@[simp] theorem genericSpecialization_simpleToralBinomial (i : ι) (n : ℕ) :
    genericSpecialization D K hq (simpleToralBinomial D (laurentParameter K) i n) =
      specializedSimpleToralBinomial D K i n := by
  have h := genericSpecialization_toralBinomial_pow D K hq (D.symmetrizer_pos i) (D.simpleTorus i) 0
    (by simpa only [simpleToralBinomial_def] using simpleToralBinomial_mem_integralForm i) n
  simpa only [simpleToralBinomial_def, specializedSimpleToralBinomial_def,
    Algebra.TensorProduct.includeRight_apply] using h

/-- When `q` is not a root of unity, `U_q → U_K` is surjective: the specialized algebra `U_K` is
generated by the `1 ⊗ Eᵢ`, `1 ⊗ Fᵢ` and `1 ⊗ K_y`. -/
theorem genericSpecialization_surjective :
    Function.Surjective (genericSpecialization D K hq) := by
  have key (x : integralForm D Qv) :
      toSpecialized D K x ∈ (genericSpecialization D K hq).range := by
    refine (integralForm_induction (P := fun x => ∃ hx : x ∈ integralForm D Qv,
      toSpecialized D K ⟨x, hx⟩ ∈ (genericSpecialization D K hq).range)
      (fun i m => ⟨_, _, (genericSpecialization_quantumDividedPower_e D K hq i m).trans
        (specializedDividedE_def D K i m)⟩)
      (fun i m => ⟨_, _, (genericSpecialization_quantumDividedPower_f D K hq i m).trans
        (specializedDividedF_def D K i m)⟩)
      (fun y => ⟨_, _, (genericSpecialization_k D K hq y).trans (specializedK_def D K y)⟩)
      (fun i m => ⟨_, _, (genericSpecialization_simpleToralBinomial D K hq i m).trans
        (specializedSimpleToralBinomial_def D K i m)⟩)
      (fun y c m => ⟨_, _, (genericSpecialization_toralBinomial D K hq y c m).trans
        (specializedToralBinomial_def D K y c m)⟩)
      (fun a => ⟨Subalgebra.algebraMap_mem _ a, ?_⟩)
      (fun x y ⟨hx, hx'⟩ ⟨hy, hy'⟩ =>
        ⟨add_mem hx hy, by
          have h : toSpecialized D K ⟨x + y, add_mem hx hy⟩ =
              toSpecialized D K ⟨x, hx⟩ + toSpecialized D K ⟨y, hy⟩ :=
            map_add (toSpecialized D K) ⟨x, hx⟩ ⟨y, hy⟩
          rw [h]
          exact add_mem hx' hy'⟩)
      (fun x y ⟨hx, hx'⟩ ⟨hy, hy'⟩ =>
        ⟨mul_mem hx hy, by
          have h : toSpecialized D K ⟨x * y, mul_mem hx hy⟩ =
              toSpecialized D K ⟨x, hx⟩ * toSpecialized D K ⟨y, hy⟩ :=
            map_mul (toSpecialized D K) ⟨x, hx⟩ ⟨y, hy⟩
          rw [h]
          exact mul_mem hx' hy'⟩)
      x.property).choose_spec
    have h : toSpecialized D K (algebraMap ℤ[T;T⁻¹] (integralForm D Qv) a) =
        algebraMap K (IntegralFormBaseChange D K) (algebraMap ℤ[T;T⁻¹] K a) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K (IntegralFormBaseChange D K)]
    have hmem : toSpecialized D K (algebraMap ℤ[T;T⁻¹] (integralForm D Qv) a) ∈
        (genericSpecialization D K hq).range := by
      rw [h]
      exact Subalgebra.algebraMap_mem _ _
    exact hmem
  rw [← AlgHom.range_eq_top, eq_top_iff]
  rintro z -
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul c x =>
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact Subalgebra.smul_mem _ (key x) c

end Hom

end QuantizedEnvelopingAlgebra

end TauCeti
