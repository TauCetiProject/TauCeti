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
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormChevalley D K` and
  `TauCeti.QuantizedEnvelopingAlgebra.specializedChevalley D R`: the Chevalley involutions of `U_A`
  and `U_R`. The latter exchanges the `Eᵢ^(n)` and the `Fᵢ^(n)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_pow`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_pow`: `(Eᵢ^(1))ⁿ = [n]! Eᵢ^(n)` and
  `(Fᵢ^(1))ⁿ = [n]! Fᵢ^(n)` in `U_R`, with `[n]!` in the parameter `v^dᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_sq_of_algebraMap_T_eq_one`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_sq_of_algebraMap_T_eq_one`:
  the squares at `v = 1`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The specialized integral form `U_R = R ⊗_A U_A`, for a commutative `A = ℤ[v, v⁻¹]`-algebra
`R`. -/
abbrev IntegralFormBaseChange : Type _ := R ⊗[ℤ[T;T⁻¹]] integralForm D (FractionRing ℤ[T;T⁻¹])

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

/-! ### The Chevalley involution -/

/-- The Chevalley involution of `U_A`, the restriction of the Chevalley involution of `U_v`. -/
noncomputable def integralFormChevalley (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K] :
    integralForm D K ≃ₐ[ℤ[T;T⁻¹]] integralForm D K :=
  let f : integralForm D K →ₐ[ℤ[T;T⁻¹]] integralForm D K :=
    ((((chevalleyInvolution D (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]).toAlgHom).comp
      (integralForm D K).val).codRestrict (integralForm D K) fun x =>
        chevalleyInvolution_mem_integralForm x.property
  -- On underlying elements `f` is `chevalleyInvolution D (laurentParameter K)`, by definition.
  have h : f.comp f = AlgHom.id _ _ :=
    AlgHom.ext fun x => Subtype.ext
      (chevalleyInvolution_chevalleyInvolution D (laurentParameter K) x)
  AlgEquiv.ofAlgHom f f h h

variable {D} in
@[simp]
theorem coe_integralFormChevalley {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]
    (x : integralForm D K) :
    (integralFormChevalley D K x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      chevalleyInvolution D (laurentParameter K) x :=
  (rfl)

/-- The Chevalley involution of `U_R`, which exchanges the `Eᵢ^(n)` and the `Fᵢ^(n)`. -/
noncomputable def specializedChevalley :
    IntegralFormBaseChange D R ≃ₐ[R] IntegralFormBaseChange D R :=
  Algebra.TensorProduct.congr AlgEquiv.refl (integralFormChevalley D (FractionRing ℤ[T;T⁻¹]))

section Chevalley

variable {D R}

theorem specializedChevalley_tmul (r : R) (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    specializedChevalley D R (r ⊗ₜ x) =
      r ⊗ₜ ⟨chevalleyInvolution D (laurentParameter (FractionRing ℤ[T;T⁻¹])) x,
        chevalleyInvolution_mem_integralForm x.property⟩ :=
  -- `Algebra.TensorProduct.congr` acts on pure tensors factor by factor, by definition.
  (rfl)

@[simp]
theorem specializedChevalley_specializedDividedF (i : ι) (n : ℕ) :
    specializedChevalley D R (specializedDividedF D R i n) = specializedDividedE D R i n := by
  rw [specializedDividedF_def, specializedChevalley_tmul, specializedDividedE_def]
  exact congrArg _ (Subtype.ext (by simp))

@[simp]
theorem specializedChevalley_specializedDividedE (i : ι) (n : ℕ) :
    specializedChevalley D R (specializedDividedE D R i n) = specializedDividedF D R i n := by
  rw [specializedDividedF_def, specializedDividedE_def, specializedChevalley_tmul]
  exact congrArg _ (Subtype.ext (by simp))

end Chevalley

/-! ### Powers of `Eᵢ^(1)` and `Fᵢ^(1)` -/

/-- `x^(1)` to the power `n` is `[n]! x^(n)`, with an integral coefficient. -/
private theorem quantumDividedPower_one_pow_laurentParameter (i : ι)
    (x : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))) (n : ℕ) :
    quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) x 1 ^ n =
      laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n) •
        quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) x n := by
  have hd := (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])).pow
    (D.symmetrizer_pos i)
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
  exact congrArg _ (Subtype.ext (quantumDividedPower_one_pow_laurentParameter D i _ n))

/-- `(Fᵢ^(1))ⁿ = [n]! Fᵢ^(n)` in `U_R`, with the quantum factorial in the parameter `v^dᵢ`. -/
theorem specializedDividedF_one_pow (i : ι) (n : ℕ) :
    specializedDividedF D R i 1 ^ n =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (laurentQuantumFactorial n)) • specializedDividedF D R i n := by
  rw [specializedDividedF_def, specializedDividedF_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  exact congrArg _ (Subtype.ext (quantumDividedPower_one_pow_laurentParameter D i _ n))

/-- At `v = 1` the square of `Eᵢ^(1)` is `2 Eᵢ^(2)`. So `Eᵢ^(2)` is `(Eᵢ^(1))² / 2` if `2` is
invertible in `R`. -/
theorem specializedDividedE_one_sq_of_algebraMap_T_eq_one
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) :
    specializedDividedE D R i 1 ^ 2 = (2 : R) • specializedDividedE D R i 2 := by
  rw [specializedDividedE_one_pow,
    algebraMap_laurentEval_laurentQuantumFactorial_of_algebraMap_T_eq_one hR, Nat.factorial_two,
    Nat.cast_ofNat]

/-- At `v = 1` the square of `Fᵢ^(1)` is `2 Fᵢ^(2)`. So `Fᵢ^(2)` is `(Fᵢ^(1))² / 2` if `2` is
invertible in `R`. -/
theorem specializedDividedF_one_sq_of_algebraMap_T_eq_one
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) :
    specializedDividedF D R i 1 ^ 2 = (2 : R) • specializedDividedF D R i 2 := by
  rw [specializedDividedF_one_pow,
    algebraMap_laurentEval_laurentQuantumFactorial_of_algebraMap_T_eq_one hR, Nat.factorial_two,
    Nat.cast_ofNat]

end QuantizedEnvelopingAlgebra

end TauCeti
