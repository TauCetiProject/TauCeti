/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

/-!
# The specialized integral form

Let `A = ℤ[v, v⁻¹]` and let `U_A = integralForm D ℚ(v)` be Lusztig's integral form inside
`U_v = QuantizedEnvelopingAlgebra D v` over the field of fractions `ℚ(v) = FractionRing A`. For a
commutative `A`-algebra `R`, the specialized algebra is `U_R = R ⊗_A U_A`
(`IntegralFormBaseChange D R`). For a field `k` with `A → k`, `v ↦ q`, this is `U_k`; the
parameter `q` may then be a root of unity of any order, and `k` may have any characteristic.
Taking `U_A` inside `U_v` over `ℚ(v)`, where `v` is not a root of unity, rather than over an
arbitrary `A`-algebra field, keeps the divided powers and binomials of `U_A` from degenerating
before they are specialized.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IntegralFormBaseChange D R`: `U_R = R ⊗_A U_A`.
* `specializedK`, `specializedToralBinomial`, `specializedSimpleToralBinomial`,
  `specializedDividedE`, `specializedDividedF`: the images `1 ⊗ x` in `U_R` of the generators `x`
  of `U_A`, characterized by the `_def` lemmas, with `specializedK_zero`,
  `specializedK_mul_specializedK` and the `_zero` lemmas for the binomials and divided powers.

## Main results

* `isGenericQuantumParameter_laurentParameter_pow_symmetrizer`: `vᵢ` is generic in every field into
  which `A` embeds.
* `one_tmul_eq_sum_smul`: a linear relation over `A` between elements of `U_A`, checked in `U_v`,
  holds in `U_R`.
* `specializedToralBinomial_add_one`: the Pascal recurrence for the toral binomials in `U_R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_pow`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_pow`: `(Eᵢ^(1))ⁿ = [n]! Eᵢ^(n)` and
  `(Fᵢ^(1))ⁿ = [n]! Fᵢ^(n)` in `U_R`, with `[n]!` in the parameter `v^dᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_pow_of_algebraMap_T_eq_one`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_pow_of_algebraMap_T_eq_one`:
  `(Eᵢ^(1))ⁿ = n! Eᵢ^(n)` and `(Fᵢ^(1))ⁿ = n! Fᵢ^(n)` if `v^dᵢ = 1`, in particular at `v = 1`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

omit [DecidableEq ι] in
/-- The parameter `vᵢ = v^(dᵢ)` is generic in a field into which `ℤ[v, v⁻¹]` embeds. -/
theorem isGenericQuantumParameter_laurentParameter_pow_symmetrizer (K : Type*) [Field K]
    [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K] (i : ι) :
    IsGenericQuantumParameter (laurentParameter K ^ D.symmetrizer i) :=
  (isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)

/-- The specialized integral form `U_R = R ⊗_A U_A`, for a commutative `A = ℤ[v, v⁻¹]`-algebra
`R`. -/
abbrev IntegralFormBaseChange : Type _ := R ⊗[ℤ[T;T⁻¹]] integralForm D (FractionRing ℤ[T;T⁻¹])

/-- If an element `y` of `U_A` is, in `U_v` over the fraction field `ℚ(v)`, the finite sum of the
`c s • x s` with `c s ∈ ℤ[v, v⁻¹]` and `x s ∈ U_A`, then `1 ⊗ y` is the sum of the
`c s • (1 ⊗ x s)` in `U_R`. -/
theorem one_tmul_eq_sum_smul {σ : Type*} {t : Finset σ} {c : σ → ℤ[T;T⁻¹]}
    {y : integralForm D (FractionRing ℤ[T;T⁻¹])}
    {x : σ → integralForm D (FractionRing ℤ[T;T⁻¹])}
    (h : (y : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))) =
      ∑ s ∈ t, algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (c s) •
        (x s : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹])))) :
    (1 ⊗ₜ y : IntegralFormBaseChange D R) = ∑ s ∈ t, c s • (1 ⊗ₜ x s) := by
  simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
  exact congrArg _ (Subtype.ext (by simpa [algebraMap_smul] using h))

/-- The image `K_y = 1 ⊗ K_y ∈ U_R` of the toral generator `K_y`. -/
noncomputable def specializedK (y : Y) : IntegralFormBaseChange D R :=
  1 ⊗ₜ ⟨QuantizedEnvelopingAlgebra.k D (laurentParameter (FractionRing ℤ[T;T⁻¹])) y,
    k_mem_integralForm y⟩

theorem specializedK_def (y : Y) :
    specializedK D R y =
      1 ⊗ₜ ⟨QuantizedEnvelopingAlgebra.k D (laurentParameter (FractionRing ℤ[T;T⁻¹])) y,
        k_mem_integralForm y⟩ :=
  (rfl)

/-- The image `[K_y; c choose n] = 1 ⊗ [K_y; c choose n] ∈ U_R` of the full-lattice toral
binomial. -/
noncomputable def specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    IntegralFormBaseChange D R :=
  1 ⊗ₜ ⟨_, toralBinomial_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) y c n⟩

theorem specializedToralBinomial_def (y : Y) (c : ℤ) (n : ℕ) :
    specializedToralBinomial D R y c n =
      1 ⊗ₜ ⟨_, toralBinomial_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) y c n⟩ :=
  (rfl)

/-- The image `[Kᵢ; 0 choose n] = 1 ⊗ [Kᵢ; 0 choose n] ∈ U_R` of the simple-coroot toral
binomial, in `vᵢ`. -/
noncomputable def specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    IntegralFormBaseChange D R :=
  1 ⊗ₜ ⟨_, simpleToralBinomial_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i n⟩

theorem specializedSimpleToralBinomial_def (i : ι) (n : ℕ) :
    specializedSimpleToralBinomial D R i n =
      1 ⊗ₜ ⟨_, simpleToralBinomial_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i n⟩ :=
  (rfl)

/-- The image `Eᵢ^(r) = 1 ⊗ Eᵢ^(r) ∈ U_R` of the divided power of `Eᵢ`, in `vᵢ`. -/
noncomputable def specializedDividedE (i : ι) (r : ℕ) : IntegralFormBaseChange D R :=
  1 ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i r⟩

theorem specializedDividedE_def (i : ι) (r : ℕ) :
    specializedDividedE D R i r =
      1 ⊗ₜ ⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i r⟩ :=
  (rfl)

/-- The image `Fᵢ^(r) = 1 ⊗ Fᵢ^(r) ∈ U_R` of the divided power of `Fᵢ`, in `vᵢ`. -/
noncomputable def specializedDividedF (i : ι) (r : ℕ) : IntegralFormBaseChange D R :=
  1 ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i r⟩

theorem specializedDividedF_def (i : ι) (r : ℕ) :
    specializedDividedF D R i r =
      1 ⊗ₜ ⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := FractionRing ℤ[T;T⁻¹]) i r⟩ :=
  (rfl)

@[simp] theorem specializedK_zero : specializedK D R 0 = 1 := by
  rw [specializedK_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (k_zero D _))

@[simp] theorem specializedK_mul_specializedK (y z : Y) :
    specializedK D R y * specializedK D R z = specializedK D R (y + z) := by
  rw [specializedK_def, specializedK_def, specializedK_def, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul]
  exact congrArg _ (Subtype.ext (k_mul_k D _ y z))

theorem specializedK_add (y z : Y) :
    specializedK D R (y + z) = specializedK D R y * specializedK D R z :=
  (specializedK_mul_specializedK D R y z).symm

@[simp] theorem specializedToralBinomial_zero (y : Y) (c : ℤ) :
    specializedToralBinomial D R y c 0 = 1 := by
  rw [specializedToralBinomial_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (toralBinomial_zero D _ _ y c))

@[simp] theorem specializedSimpleToralBinomial_zero (i : ι) :
    specializedSimpleToralBinomial D R i 0 = 1 := by
  rw [specializedSimpleToralBinomial_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (simpleToralBinomial_zero D _ i))

@[simp] theorem specializedDividedE_zero (i : ι) : specializedDividedE D R i 0 = 1 := by
  rw [specializedDividedE_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (quantumDividedPower_zero _ _))

@[simp] theorem specializedDividedF_zero (i : ι) : specializedDividedF D R i 0 = 1 := by
  rw [specializedDividedF_def, Algebra.TensorProduct.one_def]
  exact congrArg _ (Subtype.ext (quantumDividedPower_zero _ _))

/-- `[K_y; c + 1 choose t + 1] = v^(t+1) [K_y; c choose t + 1] + v^(t-c) K_y⁻¹ [K_y; c choose t]` in
the specialized integral form. This is the base change of `toralBinomial_add_one`. -/
theorem specializedToralBinomial_add_one (y : Y) (c : ℤ) (t : ℕ) :
    specializedToralBinomial D R y (c + 1) (t + 1) =
      algebraMap ℤ[T;T⁻¹] R (T ((t : ℤ) + 1)) • specializedToralBinomial D R y c (t + 1) +
        algebraMap ℤ[T;T⁻¹] R (T ((t : ℤ) - c)) •
          (specializedK D R (-y) * specializedToralBinomial D R y c t) := by
  have ht := zpow_sub_zpow_neg_ne_zero
    (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])) t
  have h : (⟨_, toralBinomial_mem_integralForm y (c + 1) (t + 1)⟩ :
      integralForm D (FractionRing ℤ[T;T⁻¹])) =
      T (R := ℤ) ((t : ℤ) + 1) • ⟨_, toralBinomial_mem_integralForm y c (t + 1)⟩ +
        T (R := ℤ) ((t : ℤ) - c) • (⟨_, k_mem_integralForm (-y)⟩ *
          ⟨_, toralBinomial_mem_integralForm y c t⟩) := by
    refine Subtype.ext ((toralBinomial_add_one D _ ht y c).trans ?_)
    simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_mul,
      ← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul]
  simp only [specializedToralBinomial_def, specializedK_def, h, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, TensorProduct.tmul_add, TensorProduct.tmul_smul, algebraMap_smul]

/-! ### Powers of `Eᵢ^(1)` and `Fᵢ^(1)` -/

/-- `x^(1)` to the power `n` is `[n]! x^(n)`, with an integral coefficient. -/
private theorem quantumDividedPower_one_pow_laurentParameter (i : ι)
    (x : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))) (n : ℕ) :
    quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) x 1 ^ n =
      laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n) •
        quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) x n := by
  have hd := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D
    (FractionRing ℤ[T;T⁻¹]) i
  rw [quantumDividedPower_one_pow (quantumFactorial_ne_zero hd n),
    ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) (laurentEval (genericUnit ℤ ^ D.symmetrizer i) _),
    algebraMap_laurentEval_genericUnit_pow, laurentEval_laurentQuantumFactorial
      (by simpa using hd.sub_inv_ne_zero), Units.val_pow_eq_pow_val, val_laurentParameterUnit]

/-- `(Eᵢ^(1))ⁿ = [n]! Eᵢ^(n)` in `U_R`, with the quantum factorial in the parameter `v^dᵢ`. -/
theorem specializedDividedE_one_pow (i : ι) (n : ℕ) :
    specializedDividedE D R i 1 ^ n =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (laurentQuantumFactorial n)) • specializedDividedE D R i n := by
  rw [specializedDividedE_def, specializedDividedE_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  congr 1
  ext
  rw [Subalgebra.coe_pow, Subalgebra.coe_smul, quantumDividedPower_one_pow_laurentParameter]

/-- `(Fᵢ^(1))ⁿ = [n]! Fᵢ^(n)` in `U_R`, with the quantum factorial in the parameter `v^dᵢ`. -/
theorem specializedDividedF_one_pow (i : ι) (n : ℕ) :
    specializedDividedF D R i 1 ^ n =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (laurentQuantumFactorial n)) • specializedDividedF D R i n := by
  rw [specializedDividedF_def, specializedDividedF_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  congr 1
  ext
  rw [Subalgebra.coe_pow, Subalgebra.coe_smul, quantumDividedPower_one_pow_laurentParameter]

/-- If `v^dᵢ = 1` in `R`, for example if `v = 1`, then `(Eᵢ^(1))ⁿ = n! Eᵢ^(n)` in `U_R`. So
`Eᵢ^(n)` is `(Eᵢ^(1))ⁿ / n!` if `n!` is invertible in `R`. -/
theorem specializedDividedE_one_pow_of_algebraMap_T_eq_one {i : ι}
    (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) = 1) (n : ℕ) :
    specializedDividedE D R i 1 ^ n = (n.factorial : R) • specializedDividedE D R i n := by
  rw [specializedDividedE_one_pow,
    algebraMap_laurentEval_laurentQuantumFactorial_of_algebraMap_T_eq_one hR]

/-- If `v^dᵢ = 1` in `R`, for example if `v = 1`, then `(Fᵢ^(1))ⁿ = n! Fᵢ^(n)` in `U_R`. So
`Fᵢ^(n)` is `(Fᵢ^(1))ⁿ / n!` if `n!` is invertible in `R`. -/
theorem specializedDividedF_one_pow_of_algebraMap_T_eq_one {i : ι}
    (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) = 1) (n : ℕ) :
    specializedDividedF D R i 1 ^ n = (n.factorial : R) • specializedDividedF D R i n := by
  rw [specializedDividedF_one_pow,
    algebraMap_laurentEval_laurentQuantumFactorial_of_algebraMap_T_eq_one hR]

end QuantizedEnvelopingAlgebra

end TauCeti
