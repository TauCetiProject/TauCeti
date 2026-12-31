/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Sum
import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.Algebra.TensorProduct.BaseChange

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
* `TauCeti.QuantizedEnvelopingAlgebra.specializedKUnitsHom D R`: the units `K_y` of `U_R`, as a
  group homomorphism from `Y`.
* `TauCeti.QuantizedEnvelopingAlgebra.toSpecialized D R`: the homomorphism `U_A → U_R`, `x ↦ 1 ⊗ x`.
* `specializedToral`: the family of all toral generators of `U_R`, indexed by `ToralIndex`.
* `integralToralValue`, `specializedToralValue`: the values at the toral generators attached
  to a weight, in `A` and in `R`.
* `specializedBaseChangeEquiv D R S`: the isomorphism `S ⊗_R U_R ≃ U_S` for an `R`-algebra `S`.

## Main results

* `specializedToralBinomial_mul_specializedDividedF`,
  `specializedDividedE_mul_specializedToralBinomial`: the commutation of `[K_y; c choose m]` with
  `Fᵢ^(n)` and `Eᵢ^(n)`.
* `specializedToralValue_eq_laurentEval`, `specializedToralValue_eq`: `specializedToralValue` in
  terms of the image `q` of `v`, over a commutative ring and over a field.
* `pairwise_exists_isUnit_specializedToralValue_sub`: the values at two different weights differ by
  a unit of `R` at some toral generator.
* `isGenericQuantumParameter_laurentParameter_pow_symmetrizer`: `vᵢ` is generic in every field into
  which `A` embeds.
* `sum_quantumDividedPower_mul_eq_zero`: a quantum Serre relation of `U_v` between elements whose
  divided powers lie in `U_A` is a relation between these divided powers in `U_A`.
* `one_tmul_eq_sum_smul`: a linear relation over `A` between elements of `U_A`, checked in `U_v`,
  holds in `U_R`.
* `specializedDividedE_mul_specializedDividedE`, `specializedDividedF_mul_specializedDividedF`:
  `Eᵢ^(a) Eᵢ^(b) = [a + b choose a]ᵢ Eᵢ^(a+b)` in `U_R`, and the same for `Fᵢ`, where the
  coefficient is the image in `R` of `laurentQuantumBinomialAt D i (a + b) a`.
* `specializedToralBinomial_add_one`: the Pascal recurrence for the toral binomials in `U_R`.
* `laurentQuantumInteger_smul_specializedToralBinomial_succ`: the recursion in the lower index,
  `[m+1] [K_y; c choose m+1] = [K_y; c-1 choose m] [K_y; c choose 1]` in `U_R`, for every `R`.
* `adjoin_one_tmul_image_integralFormGenerators`: the images `1 ⊗ x` of the generators `x` of `U_A`
  generate `U_R` over `R`.
* `flat_integralFormBaseChange_of_field`: over a field `k`, `U_k` is flat.
* `algebraMap_smul_toSpecialized`: a relation `a x = y` of `U_v` with `a ∈ A` and `x, y ∈ U_A` holds
  in `U_R`.
* `specializedK_mul_specializedDividedE_mul_specializedK_neg`,
  `specializedK_mul_specializedDividedF_mul_specializedK_neg`: conjugation by `K_y` multiplies
  `1 ⊗ Eᵢ^(r)` by `v^(r⟨αᵢ, y⟩)` and `1 ⊗ Fᵢ^(r)` by `v^(-r⟨αᵢ, y⟩)`, for every `R`.
* `toSpecialized_pow`, `specializedDividedE_one_pow`, `specializedDividedF_one_pow`: the relation
  `xⁿ = [n]! x^(n)` in `U_R`, for every `R`. If `[n]!` is zero in `R`, then `xⁿ = 0`.
* `specializedDividedE_one_pow_of_algebraMap_T_eq_one`,
  `specializedDividedF_one_pow_of_algebraMap_T_eq_one`: `(Eᵢ^(1))ⁿ = n! Eᵢ^(n)` and
  `(Fᵢ^(1))ⁿ = n! Fᵢ^(n)` if `v^dᵢ = 1`, in particular at `v = 1`.
* `toSpecialized_quantumDividedPower`, `quantumDividedPower_specializedDividedE`,
  `quantumDividedPower_specializedDividedF`: over a field `K`, the specialized divided powers are
  the divided powers `xⁿ / [n]!` formed in `U_K`, when `[n]! ≠ 0` in `K`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open Finset LaurentPolynomial TensorProduct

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

/-- If the divided powers of the `xₗ` lie in `U_A`, a quantum Serre relation between `xᵢ` and `xⱼ`
holds in `U_A` as the relation `∑ (-1)^r xᵢ^(r) xⱼ^(1) xᵢ^(N-r) = 0` between divided powers, where
`N = 1 - aᵢⱼ` for `i ≠ j`. Here `U_A` is formed over any field `K` with an algebra structure over
`ℤ[v, v⁻¹]`. -/
theorem sum_quantumDividedPower_mul_eq_zero {D : CartanDatum ι X Y} {K : Type*} [Field K]
    [Algebra ℤ[T;T⁻¹] K] {x : ι → QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hx : ∀ l n, quantumDividedPower (laurentParameter K ^ D.symmetrizer l) (x l) n ∈
      integralForm D K) {i j : ι} (h : serreSum D (laurentParameter K) x i j = 0) :
    ∑ r ∈ range (D.serreLength i j + 1), (-1 : ℤ) ^ r •
      ((⟨_, hx i r⟩ : integralForm D K) * ⟨_, hx j 1⟩ * ⟨_, hx i (D.serreLength i j - r)⟩) = 0 := by
  -- `xⱼ^(1)` is a scalar multiple of `xⱼ`, so the sum is a multiple of the Serre sum.
  have hj : ((⟨_, hx j 1⟩ : integralForm D K) : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      (quantumFactorial (laurentParameter K ^ D.symmetrizer j) 1)⁻¹ • x j :=
    (quantumDividedPower_def _ _ 1).trans (by rw [pow_one])
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero,
    ← smul_zero (quantumFactorial (laurentParameter K ^ D.symmetrizer j) 1)⁻¹, ← h, serreSum_def,
    smul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [AddSubgroupClass.coe_zsmul, Subalgebra.coe_mul, Subalgebra.coe_mul, hj, mul_smul_comm,
    smul_mul_assoc, smul_comm, ← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- The specialized integral form `U_R = R ⊗_A U_A`, for a commutative `A = ℤ[v, v⁻¹]`-algebra
`R`. -/
abbrev IntegralFormBaseChange : Type _ := R ⊗[ℤ[T;T⁻¹]] integralForm D (FractionRing ℤ[T;T⁻¹])

/-- Over a field `k`, `U_k` is flat. This is stated because instance search does not find it. -/
instance flat_integralFormBaseChange_of_field (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k] :
    Module.Flat k (IntegralFormBaseChange D k) :=
  have := Module.Free.of_divisionRing k (IntegralFormBaseChange D k)
  .of_free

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

/-- The toral units `K_y` of `U_R`, as a group homomorphism from `Y`. -/
noncomputable def specializedKUnitsHom : Multiplicative Y →* (IntegralFormBaseChange D R)ˣ where
  toFun y := ⟨specializedK D R y.toAdd, specializedK D R (-y.toAdd), by simp, by simp⟩
  map_one' := Units.ext (specializedK_zero D R)
  map_mul' y z := Units.ext (specializedK_add D R y.toAdd z.toAdd)

@[simp] theorem val_specializedKUnitsHom (y : Y) :
    ((specializedKUnitsHom D R (.ofAdd y) : (IntegralFormBaseChange D R)ˣ) :
      IntegralFormBaseChange D R) = specializedK D R y := (rfl)

@[simp] theorem val_inv_specializedKUnitsHom (y : Y) :
    (((specializedKUnitsHom D R (.ofAdd y))⁻¹ : (IntegralFormBaseChange D R)ˣ) :
      IntegralFormBaseChange D R) = specializedK D R (-y) := (rfl)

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

/-- `[K_y; c choose m] Fᵢ^(n) = Fᵢ^(n) [K_y; c - n⟨αᵢ, y⟩ choose m]` in `U_R`. -/
theorem specializedToralBinomial_mul_specializedDividedF (y : Y) (c : ℤ) (m : ℕ) (i : ι) (n : ℕ) :
    specializedToralBinomial D R y c m * specializedDividedF D R i n =
      specializedDividedF D R i n *
        specializedToralBinomial D R y (c - n * D.pairing (D.root i) y) m := by
  rw [specializedToralBinomial_def, specializedToralBinomial_def, specializedDividedF_def,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg _ (Subtype.ext (toralBinomial_mul_quantumDividedPower_f _ _ _ _ _ _))

/-- `Eᵢ^(n) [K_y; c choose m] = [K_y; c - n⟨αᵢ, y⟩ choose m] Eᵢ^(n)` in `U_R`. -/
theorem specializedDividedE_mul_specializedToralBinomial (y : Y) (c : ℤ) (m : ℕ) (i : ι) (n : ℕ) :
    specializedDividedE D R i n * specializedToralBinomial D R y c m =
      specializedToralBinomial D R y (c - n * D.pairing (D.root i) y) m *
        specializedDividedE D R i n := by
  rw [specializedToralBinomial_def, specializedToralBinomial_def, specializedDividedE_def,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg _ (Subtype.ext (quantumDividedPower_e_mul_toralBinomial _ _ _ _ _ _))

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

/-! ### The map `U_A → U_R` -/

/-- The homomorphism `U_A → U_R`, `x ↦ 1 ⊗ x`. -/
noncomputable abbrev toSpecialized :
    integralForm D (FractionRing ℤ[T;T⁻¹]) →ₐ[ℤ[T;T⁻¹]] IntegralFormBaseChange D R :=
  Algebra.TensorProduct.includeRight

theorem toSpecialized_apply (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    toSpecialized D R x = 1 ⊗ₜ x :=
  Algebra.TensorProduct.includeRight_apply x

/-- An identity `a x = y` in `U_v`, with `a ∈ A` and `x, y ∈ U_A`, holds in `U_R`. This is how the
relations of `U_v`, whose denominators are cleared by `a`, are carried to `U_R`. -/
theorem algebraMap_smul_toSpecialized {a : ℤ[T;T⁻¹]}
    {x y : integralForm D (FractionRing ℤ[T;T⁻¹])}
    (h : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) a •
      (x : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))) = y) :
    algebraMap ℤ[T;T⁻¹] R a • toSpecialized D R x = toSpecialized D R y := by
  have h' := one_tmul_eq_sum_smul D R (t := {()}) (c := fun _ => a) (x := fun _ => x) (y := y)
    (by rw [Finset.sum_singleton]; exact h.symm)
  rw [Finset.sum_singleton] at h'
  rw [algebraMap_smul, toSpecialized_apply, toSpecialized_apply, h']

/-- The images `1 ⊗ x` of the generators `x` of `U_A` generate `U_R` as an `R`-algebra. -/
theorem adjoin_one_tmul_image_integralFormGenerators :
    Algebra.adjoin R ((fun x : integralForm D (FractionRing ℤ[T;T⁻¹]) => (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) ''
      ((↑) ⁻¹' integralFormGenerators D (FractionRing ℤ[T;T⁻¹]))) = ⊤ :=
  Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _
    (adjoin_preimage_integralFormGenerators D (FractionRing ℤ[T;T⁻¹]))

/-! ### Conjugation by the torus -/

/-- If `K_y x K_(-y) = v^n x` in `U_v` for an element `x` of `U_A`, then the same relation holds in
`U_R`, with the image of `v` in place of `v`. -/
private theorem specializedK_mul_toSpecialized_mul_specializedK_neg
    {x : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))}
    (hx : x ∈ integralForm D (FractionRing ℤ[T;T⁻¹])) {y : Y} {n : ℤ}
    (h : k D _ y * x * k D _ (-y) = laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ n • x) :
    specializedK D R y * toSpecialized D R ⟨x, hx⟩ * specializedK D R (-y) =
      algebraMap ℤ[T;T⁻¹] R (T n) • toSpecialized D R ⟨x, hx⟩ := by
  rw [specializedK_def, specializedK_def]
  simp only [← toSpecialized_apply D R, ← map_mul]
  refine (algebraMap_smul_toSpecialized D R ?_).symm
  rw [algebraMap_T_eq_laurentParameter_zpow, Subalgebra.coe_mul, Subalgebra.coe_mul]
  exact h.symm

/-- `K_y Eᵢ^(r) K_(-y) = v^(r⟨αᵢ, y⟩) Eᵢ^(r)` in `U_R`, for every commutative `A`-algebra `R`. -/
theorem specializedK_mul_specializedDividedE_mul_specializedK_neg (y : Y) (i : ι) (r : ℕ) :
    specializedK D R y * specializedDividedE D R i r * specializedK D R (-y) =
      algebraMap ℤ[T;T⁻¹] R (T (r * D.pairing (D.root i) y)) • specializedDividedE D R i r := by
  rw [specializedDividedE_def, ← toSpecialized_apply]
  refine specializedK_mul_toSpecialized_mul_specializedK_neg D R _ ?_
  rw [k_mul_quantumDividedPower_e, smul_mul_assoc, mul_assoc, k_mul_k_neg, mul_one,
    ← zpow_natCast, ← zpow_mul, mul_comm (r : ℤ)]

/-- `K_y Fᵢ^(r) K_(-y) = v^(-r⟨αᵢ, y⟩) Fᵢ^(r)` in `U_R`, for every commutative `A`-algebra `R`. -/
theorem specializedK_mul_specializedDividedF_mul_specializedK_neg (y : Y) (i : ι) (r : ℕ) :
    specializedK D R y * specializedDividedF D R i r * specializedK D R (-y) =
      algebraMap ℤ[T;T⁻¹] R (T (-(r * D.pairing (D.root i) y))) • specializedDividedF D R i r := by
  rw [specializedDividedF_def, ← toSpecialized_apply]
  refine specializedK_mul_toSpecialized_mul_specializedK_neg D R _ ?_
  rw [k_mul_quantumDividedPower_f, smul_mul_assoc, mul_assoc, k_mul_k_neg, mul_one,
    ← zpow_natCast, ← zpow_mul, mul_comm (r : ℤ), neg_mul]

/-! ### Divided powers -/

variable {D} in
/-- If all divided powers `x^(n)` in `v^d` lie in `U_A`, then `xⁿ = [n]! x^(n)` holds in `U_R` for
the images of `x = x^(1)` and `x^(n)`. Here `[n]!` is the quantum factorial in `v^d`, an element
of `A`. -/
theorem toSpecialized_pow {d : ℕ} (hd : 0 < d)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))}
    (hx : ∀ n, quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ d) x n ∈
      integralForm D (FractionRing ℤ[T;T⁻¹])) (n : ℕ) :
    toSpecialized D R ⟨_, hx 1⟩ ^ n =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial n)) •
        toSpecialized D R ⟨_, hx n⟩ := by
  have hv := (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])).pow hd
  have hvn := quantumFactorial_ne_zero hv n
  rw [← map_pow]
  refine (algebraMap_smul_toSpecialized D R ?_).symm
  rw [algebraMap_laurentEval_laurentQuantumFactorial hvn, Subalgebra.coe_pow]
  dsimp only
  rw [quantumDividedPower_one hv.sub_inv_ne_zero, quantumFactorial_smul_quantumDividedPower hvn]

/-- `[m+1] [K_y; c choose m+1] = [K_y; c-1 choose m] [K_y; c choose 1]` in `U_R`, for every
commutative `A`-algebra `R`. The quantum integer `[m+1]` is an element of `A`. -/
theorem laurentQuantumInteger_smul_specializedToralBinomial_succ (y : Y) (c : ℤ) (m : ℕ) :
    algebraMap ℤ[T;T⁻¹] R (laurentQuantumInteger (m + 1)) •
        specializedToralBinomial D R y c (m + 1) =
      specializedToralBinomial D R y (c - 1) m * specializedToralBinomial D R y c 1 := by
  have hv := isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])
  have h := quantumInteger_smul_toralBinomial_succ (D := D) (q := laurentParameter _)
    (zpow_sub_zpow_neg_ne_zero hv m) y m c
  rw [sub_self, quantumInteger_zero, zero_smul, zero_add, add_sub_cancel_right] at h
  have hq : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (laurentQuantumInteger (m + 1)) =
      quantumInteger (laurentParameter (FractionRing ℤ[T;T⁻¹])) (m + 1) := by
    rw [algebraMap_eq_laurentEval_laurentParameter,
      laurentEval_laurentQuantumInteger (by simpa using hv.sub_inv_ne_zero),
      val_laurentParameterUnit]
  have h' := algebraMap_smul_toSpecialized D R
    (x := ⟨_, toralBinomial_mem_integralForm y c (m + 1)⟩)
    (y := ⟨_, toralBinomial_mem_integralForm y (c - 1) m⟩ *
      ⟨_, toralBinomial_mem_integralForm y c 1⟩) (by rwa [hq, Subalgebra.coe_mul])
  simpa only [map_mul, toSpecialized_apply, specializedToralBinomial_def] using h'

/-- `(1 ⊗ Eᵢ)ⁿ = [n]ᵢ! (1 ⊗ Eᵢ^(n))` in `U_R`, for every commutative `A`-algebra `R`. If `[n]ᵢ!`
is zero in `R`, for instance at a root of unity, this says that `(1 ⊗ Eᵢ)ⁿ = 0`. -/
theorem specializedDividedE_one_pow (i : ι) (n : ℕ) :
    specializedDividedE D R i 1 ^ n =
      algebraMap ℤ[T;T⁻¹] R
          (laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n)) •
        specializedDividedE D R i n := by
  simpa only [specializedDividedE_def, toSpecialized_apply] using
    toSpecialized_pow R (D.symmetrizer_pos i) (quantumDividedPower_e_mem_integralForm i) n

/-- `(1 ⊗ Fᵢ)ⁿ = [n]ᵢ! (1 ⊗ Fᵢ^(n))` in `U_R`, for every commutative `A`-algebra `R`. If `[n]ᵢ!`
is zero in `R`, for instance at a root of unity, this says that `(1 ⊗ Fᵢ)ⁿ = 0`. -/
theorem specializedDividedF_one_pow (i : ι) (n : ℕ) :
    specializedDividedF D R i 1 ^ n =
      algebraMap ℤ[T;T⁻¹] R
          (laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n)) •
        specializedDividedF D R i n := by
  simpa only [specializedDividedF_def, toSpecialized_apply] using
    toSpecialized_pow R (D.symmetrizer_pos i) (quantumDividedPower_f_mem_integralForm i) n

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

variable {D R}

/-- The product of two divided powers in `vᵢ` of an element of `U_v`, all of whose divided powers
lie in `U_A`, specialized to `U_R`. -/
private theorem one_tmul_quantumDividedPower_mul (i : ι)
    {u : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))}
    (hu : ∀ n, quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i)
      u n ∈ integralForm D (FractionRing ℤ[T;T⁻¹])) (a b : ℕ) :
    (1 ⊗ₜ ⟨_, hu a⟩ * 1 ⊗ₜ ⟨_, hu b⟩ : IntegralFormBaseChange D R) =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i (a + b) a) • 1 ⊗ₜ ⟨_, hu (a + b)⟩ := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, algebraMap_smul, ← TensorProduct.tmul_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]),
    algebraMap_laurentQuantumBinomialAt]
  simpa using quantumDividedPower_mul_quantumDividedPower u (quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)) (a + b))

variable (D R)

/-- `Eᵢ^(a) Eᵢ^(b) = [a + b choose a]ᵢ Eᵢ^(a+b)` in `U_R`. Over a field the coefficient is the
binomial at `qᵢ`, by `algebraMap_laurentQuantumBinomialAt`. -/
theorem specializedDividedE_mul_specializedDividedE (i : ι) (a b : ℕ) :
    specializedDividedE D R i a * specializedDividedE D R i b =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i (a + b) a) •
        specializedDividedE D R i (a + b) := by
  simpa only [specializedDividedE_def] using
    one_tmul_quantumDividedPower_mul i (quantumDividedPower_e_mem_integralForm i) a b

/-- `Fᵢ^(a) Fᵢ^(b) = [a + b choose a]ᵢ Fᵢ^(a+b)` in `U_R`. Over a field the coefficient is the
binomial at `qᵢ`, by `algebraMap_laurentQuantumBinomialAt`. -/
theorem specializedDividedF_mul_specializedDividedF (i : ι) (a b : ℕ) :
    specializedDividedF D R i a * specializedDividedF D R i b =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i (a + b) a) •
        specializedDividedF D R i (a + b) := by
  simpa only [specializedDividedF_def] using
    one_tmul_quantumDividedPower_mul i (quantumDividedPower_f_mem_integralForm i) a b

section Field

variable (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

variable {D K} in
/-- If all divided powers `x^(n)` in `v^d` lie in `U_A`, then the image of `x^(n)` in `U_K` is the
divided power in `q^d` of the image of `x^(1) = x`, for every `n` with `[n]! ≠ 0` in `q^d`. -/
theorem toSpecialized_quantumDividedPower {d : ℕ} (hd : 0 < d)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))}
    (hx : ∀ n, quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ d) x n ∈
      integralForm D (FractionRing ℤ[T;T⁻¹])) {n : ℕ}
    (hn : quantumFactorial (laurentParameter K ^ d) n ≠ 0) :
    toSpecialized D K ⟨_, hx n⟩ =
      quantumDividedPower (laurentParameter K ^ d) (toSpecialized D K ⟨_, hx 1⟩) n := by
  have h := toSpecialized_pow K hd hx n
  rw [algebraMap_laurentEval_laurentQuantumFactorial hn] at h
  rw [quantumDividedPower_def _ (toSpecialized D K _), h, inv_smul_smul₀ hn]

/-- **Divided powers in `U_K`**: `1 ⊗ Eᵢ^(n)` is `(1 ⊗ Eᵢ)ⁿ / [n]ᵢ!` if `[n]ᵢ! ≠ 0`. This holds for
every `n` when `q` is not a root of unity. -/
@[simp] theorem quantumDividedPower_specializedDividedE {i : ι} {n : ℕ}
    (hn : quantumFactorial (laurentParameter K ^ D.symmetrizer i) n ≠ 0) :
    quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (specializedDividedE D K i 1) n =
      specializedDividedE D K i n := by
  simpa only [specializedDividedE_def, toSpecialized_apply] using
    (toSpecialized_quantumDividedPower (D.symmetrizer_pos i)
      (quantumDividedPower_e_mem_integralForm i) hn).symm

/-- **Divided powers in `U_K`**: `1 ⊗ Fᵢ^(n)` is `(1 ⊗ Fᵢ)ⁿ / [n]ᵢ!` if `[n]ᵢ! ≠ 0`. This holds for
every `n` when `q` is not a root of unity. -/
@[simp] theorem quantumDividedPower_specializedDividedF {i : ι} {n : ℕ}
    (hn : quantumFactorial (laurentParameter K ^ D.symmetrizer i) n ≠ 0) :
    quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (specializedDividedF D K i 1) n =
      specializedDividedF D K i n := by
  simpa only [specializedDividedF_def, toSpecialized_apply] using
    (toSpecialized_quantumDividedPower (D.symmetrizer_pos i)
      (quantumDividedPower_f_mem_integralForm i) hn).symm

end Field

/-! ### The family of toral generators and its values at a weight -/

/-- The indices of the toral generators of `U_R`: `K_y`, `[K_y; c choose n]` and
`[Kᵢ; 0 choose n]`. -/
abbrev ToralIndex (ι Y : Type*) : Type _ := Y ⊕ (Y × ℤ × ℕ) ⊕ (ι × ℕ)

/-- The toral generators `K_y`, `[K_y; c choose n]` and `[Kᵢ; 0 choose n]` of `U_R`. -/
noncomputable def specializedToral : ToralIndex ι Y → IntegralFormBaseChange D R :=
  Sum.elim (specializedK D R) (Sum.elim (fun p => specializedToralBinomial D R p.1 p.2.1 p.2.2)
    fun p => specializedSimpleToralBinomial D R p.1 p.2)

@[simp] theorem specializedToral_inl (y : Y) :
    specializedToral D R (.inl y) = specializedK D R y :=
  (rfl)

@[simp] theorem specializedToral_inr_inl (y : Y) (c : ℤ) (n : ℕ) :
    specializedToral D R (.inr (.inl (y, c, n))) = specializedToralBinomial D R y c n :=
  (rfl)

@[simp] theorem specializedToral_inr_inr (i : ι) (n : ℕ) :
    specializedToral D R (.inr (.inr (i, n))) = specializedSimpleToralBinomial D R i n :=
  (rfl)

section ToralValue

omit [DecidableEq ι]

/-- The values in `ℤ[v, v⁻¹]` at the toral generators attached to the weight `μ`: `v^⟨μ, y⟩` at
`K_y`, `[⟨μ, y⟩ + c choose n]` at `[K_y; c choose n]`, and `[⟨μ, hᵢ⟩ choose n]` in the parameter
`v^dᵢ` at `[Kᵢ; 0 choose n]`. -/
noncomputable def integralToralValue (μ : X) : ToralIndex ι Y → ℤ[T;T⁻¹] :=
  Sum.elim (fun y => T (D.pairing μ y))
    (Sum.elim (fun p => signedLaurentQuantumBinomial (D.pairing μ p.1 + p.2.1) p.2.2)
      fun p => laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer p.1)).unit)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot p.1)) p.2))

@[simp] theorem integralToralValue_inl (μ : X) (y : Y) :
    integralToralValue D μ (.inl y) = T (D.pairing μ y) :=
  (rfl)

@[simp] theorem integralToralValue_inr_inl (μ : X) (y : Y) (c : ℤ) (n : ℕ) :
    integralToralValue D μ (.inr (.inl (y, c, n))) =
      signedLaurentQuantumBinomial (D.pairing μ y + c) n :=
  (rfl)

@[simp] theorem integralToralValue_inr_inr (μ : X) (i : ι) (n : ℕ) :
    integralToralValue D μ (.inr (.inr (i, n))) =
      laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer i)).unit)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i)) n) :=
  (rfl)

/-- The values in `R` at the toral generators attached to the weight `μ`: the images of the values
`integralToralValue D μ` in `ℤ[v, v⁻¹]`. -/
noncomputable def specializedToralValue (μ : X) (a : ToralIndex ι Y) : R :=
  algebraMap ℤ[T;T⁻¹] R (integralToralValue D μ a)

theorem specializedToralValue_def (μ : X) (a : ToralIndex ι Y) :
    specializedToralValue D R μ a = algebraMap ℤ[T;T⁻¹] R (integralToralValue D μ a) :=
  (rfl)

@[simp] theorem specializedToralValue_inl (μ : X) (y : Y) :
    specializedToralValue D R μ (.inl y) = algebraMap ℤ[T;T⁻¹] R (T (D.pairing μ y)) :=
  (rfl)

@[simp] theorem specializedToralValue_inr_inl (μ : X) (y : Y) (c : ℤ) (n : ℕ) :
    specializedToralValue D R μ (.inr (.inl (y, c, n))) =
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing μ y + c) n) :=
  (rfl)

@[simp] theorem specializedToralValue_inr_inr (μ : X) (i : ι) (n : ℕ) :
    specializedToralValue D R μ (.inr (.inr (i, n))) =
      algebraMap ℤ[T;T⁻¹] R (laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer i)).unit)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i)) n)) :=
  (rfl)

/-- The values at the toral generators attached to the weight `μ` in terms of the unit `q ∈ Rˣ`
given by the image of `v`: `q^⟨μ, y⟩` at `K_y`, the value at `q` of `[⟨μ, y⟩ + c choose n]` at
`[K_y; c choose n]`, and the value at `q^dᵢ` of `[⟨μ, hᵢ⟩ choose n]` at `[Kᵢ; 0 choose n]`. -/
theorem specializedToralValue_eq_laurentEval (μ : X) {q : Rˣ}
    (hq : algebraMap ℤ[T;T⁻¹] R (T 1) = q) :
    specializedToralValue D R μ = Sum.elim (fun y => ((q ^ D.pairing μ y : Rˣ) : R))
      (Sum.elim (fun p => laurentEval (R := ℤ) q
          (signedLaurentQuantumBinomial (D.pairing μ p.1 + p.2.1) p.2.2))
        fun p => laurentEval (R := ℤ) (q ^ D.symmetrizer p.1)
          (signedLaurentQuantumBinomial (D.pairing μ (D.coroot p.1)) p.2)) := by
  funext a
  rcases a with y | ⟨y, c, n⟩ | ⟨i, n⟩
  · exact (algebraMap_eq_laurentEval _ hq _).trans (laurentEval_T _ _)
  · exact algebraMap_eq_laurentEval _ hq _
  · refine (RingHom.map_laurentEval _ _ _).trans
      (congrArg (fun u => laurentEval (R := ℤ) u _) (Units.ext ?_))
    rw [Units.coe_map, Units.val_pow_eq_pow_val, ← hq, ← map_pow, T_pow]
    simp

/-- The values at the toral generators attached to the weight `μ` over a field, in terms of the
image `laurentParameter K` of `v`. -/
theorem specializedToralValue_eq (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K] (μ : X) :
    specializedToralValue D K μ = Sum.elim (fun y => laurentParameter K ^ D.pairing μ y)
      (Sum.elim (fun p => laurentEval (laurentParameterUnit K)
          (signedLaurentQuantumBinomial (D.pairing μ p.1 + p.2.1) p.2.2))
        fun p => laurentEval (R := ℤ) (laurentParameterUnit K ^ D.symmetrizer p.1)
          (signedLaurentQuantumBinomial (D.pairing μ (D.coroot p.1)) p.2)) := by
  rw [specializedToralValue_eq_laurentEval D K μ
    ((laurentParameter_def K).symm.trans (val_laurentParameterUnit K).symm)]
  simp only [Units.val_zpow_eq_zpow_val, val_laurentParameterUnit]

/-- For weights `μ ≠ ν` the values at `μ` and `ν` of some toral binomial `[K_y; c choose n]` differ
by a unit of `R`. -/
theorem exists_isUnit_toralBinomial_value_sub {μ ν : X} (h : μ ≠ ν) :
    ∃ (y : Y) (c : ℤ) (n : ℕ),
      IsUnit (algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing μ y + c) n) -
        algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing ν y + c) n)) := by
  obtain ⟨y, hy⟩ : ∃ y, D.pairing μ y < D.pairing ν y := by
    obtain ⟨y, hy⟩ : ∃ y, D.pairing μ y ≠ D.pairing ν y := by
      by_contra! hall
      exact h ((LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext hall))
    rcases lt_or_gt_of_ne hy with hlt | hlt
    · exact ⟨y, hlt⟩
    · exact ⟨-y, by simpa only [map_neg] using neg_lt_neg hlt⟩
  -- Shift by `-⟨μ, y⟩` and take `n = ⟨ν, y⟩ - ⟨μ, y⟩`: the two values are `0` and `1`.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, D.pairing ν y + -D.pairing μ y = ((d + 1 : ℕ) : ℤ) :=
    ⟨(D.pairing ν y - D.pairing μ y - 1).toNat, by omega⟩
  refine ⟨y, -D.pairing μ y, d + 1, ?_⟩
  have h0 : signedLaurentQuantumBinomial 0 (d + 1) = 0 :=
    (signedLaurentQuantumBinomial_natCast 0 (d + 1)).trans (laurentQuantumBinomial_zero_succ d)
  simp only [add_neg_cancel, hd, h0, signedLaurentQuantumBinomial_natCast,
    laurentQuantumBinomial_self, map_zero, map_one, zero_sub, isUnit_one.neg]

/-- Different weights are separated by a unit of `R` at some toral generator. -/
theorem pairwise_exists_isUnit_specializedToralValue_sub : Pairwise fun μ ν : X =>
    ∃ a : ToralIndex ι Y, IsUnit (specializedToralValue D R μ a - specializedToralValue D R ν a) :=
  fun _ _ h =>
    let ⟨y, c, n, hu⟩ := exists_isUnit_toralBinomial_value_sub D R h
    ⟨.inr (.inl (y, c, n)), by simpa only [specializedToralValue_inr_inl] using hu⟩

end ToralValue

/-! ### Change of the coefficient ring -/

section Map

variable (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S]

/-- The homomorphism `U_R → U_S`, `r ⊗ x ↦ r ⊗ x`, for an `R`-algebra `S`. -/
noncomputable def specializedMap : IntegralFormBaseChange D R →ₐ[R] IntegralFormBaseChange D S :=
  Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id ℤ[T;T⁻¹] _)

variable {D R}

@[simp]
theorem specializedMap_tmul (r : R) (x : integralForm D (FractionRing ℤ[T;T⁻¹])) :
    specializedMap D R S (r ⊗ₜ x) = algebraMap R S r ⊗ₜ x := by
  simp [specializedMap, Algebra.ofId_apply]

@[simp]
theorem specializedMap_specializedK (y : Y) :
    specializedMap D R S (specializedK D R y) = specializedK D S y := by
  simp [specializedK_def]

@[simp]
theorem specializedMap_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    specializedMap D R S (specializedToralBinomial D R y c n) =
      specializedToralBinomial D S y c n := by
  simp [specializedToralBinomial_def]

@[simp]
theorem specializedMap_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    specializedMap D R S (specializedSimpleToralBinomial D R i n) =
      specializedSimpleToralBinomial D S i n := by
  simp [specializedSimpleToralBinomial_def]

@[simp]
theorem specializedMap_specializedDividedE (i : ι) (n : ℕ) :
    specializedMap D R S (specializedDividedE D R i n) = specializedDividedE D S i n := by
  simp [specializedDividedE_def]

@[simp]
theorem specializedMap_specializedDividedF (i : ι) (n : ℕ) :
    specializedMap D R S (specializedDividedF D R i n) = specializedDividedF D S i n := by
  simp [specializedDividedF_def]

variable (D R) in
/-- The specializations are compatible with extension of scalars: `S ⊗_R U_R ≃ U_S`,
`s ⊗ u ↦ s u`, for an `R`-algebra `S`. -/
noncomputable def specializedBaseChangeEquiv :
    S ⊗[R] IntegralFormBaseChange D R ≃ₐ[S] IntegralFormBaseChange D S :=
  TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv ℤ[T;T⁻¹] R
    (integralForm D (FractionRing ℤ[T;T⁻¹])) S

@[simp]
theorem specializedBaseChangeEquiv_tmul (s : S) (u : IntegralFormBaseChange D R) :
    specializedBaseChangeEquiv D R S (s ⊗ₜ u) = s • specializedMap D R S u := by
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    rw [specializedMap_tmul, smul_tmul', smul_eq_mul, mul_comm, ← Algebra.smul_def]
    exact TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_tmul ..
  | add u u' h h' => rw [tmul_add, map_add, h, h', map_add, smul_add]

/-- The inverse of `S ⊗_R U_R ≃ U_S` sends the image of `u ∈ U_R` in `U_S` to `1 ⊗ u`. -/
@[simp]
theorem specializedBaseChangeEquiv_symm_specializedMap (u : IntegralFormBaseChange D R) :
    (specializedBaseChangeEquiv D R S).symm (specializedMap D R S u) = 1 ⊗ₜ u := by
  rw [AlgEquiv.symm_apply_eq, specializedBaseChangeEquiv_tmul, one_smul]

end Map

end QuantizedEnvelopingAlgebra

end TauCeti
