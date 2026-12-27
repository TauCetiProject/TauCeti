/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Coefficient
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Borel.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# The coefficients of an element of `U` at a simple root

Let `U` be the quantized enveloping algebra of a Cartan datum over a field, at a parameter `q` for
which `qᵢ` is generic, that is, neither zero nor a root of unity. Every element of `U⁻` is a sum
`∑ₘ cₘ(x) Fᵢ^(m)` for unique `cₘ(x)` in the image of the kernel of the skew derivative `Rᵢ`
(`TauCeti.halfCoeff`). The maps `cₘ` extend to `U`, by `cₘ(p t n) = p t cₘ(n)` for `p ∈ U⁺`,
`t ∈ U⁰` and `n ∈ U⁻`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.lowerCoeff`: the linear map `cₘ : U → U`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.lowerCoeff_mul_of_mem_positiveBorel`: `cₘ` is left linear over
  the positive Borel subalgebra `U⁺U⁰`.
* `TauCeti.QuantizedEnvelopingAlgebra.sum_lowerCoeff_mul`: `u = ∑ₘ cₘ(u) Fᵢ^(m)`.
* `TauCeti.QuantizedEnvelopingAlgebra.lowerCoeff_mul_quantumDividedPower_self`:
  `cₘ(u Fᵢ^(s)) = [m choose s] cₘ₋ₛ(u)`.
* `TauCeti.QuantizedEnvelopingAlgebra.lowerCoeff_lowerCoeff`: `cₘ(cₙ(u))` is `cₙ(u)` for `m = 0` and
  `0` otherwise.
* `TauCeti.QuantizedEnvelopingAlgebra.lowerCoeff_mul_negativeHalf`:
  `cₘ(u y) = ∑ₜ cₜ(u) cₘ(Fᵢ^(t) y)` for `y ∈ U⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.lowerCoeff_mul_torus`: `cₘ(u t) = cₘ(u) t'` for `t ∈ U⁰`,
  where `t'` is the element with `Fᵢ^(m) t = t' Fᵢ^(m)`.
* `TauCeti.QuantizedEnvelopingAlgebra.mul_quantumDividedPower_f_injective`: right multiplication by
  `Fᵢ^(n)` is injective.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.2 and §38.1.
-/

public section

noncomputable section

open Finset TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι}

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "φ⁺" => positiveHalf D q
local notation "φ⁻" => negativeHalf D q
local notation "F^(" n ")" => quantumDividedPower (q ^ CartanDatum.symmetrizer D i) (f D q i) n
local notation "θ^(" n ")" => quantumDividedPower (q ^ CartanDatum.symmetrizer D i)
  (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i) n
local notation "c[" hi ", " m "]" => halfCoeff (cartanBraiding D q) (cartanBraiding_symm D q) i
  (cartanBraiding_self D q i) (quantumFactorial_ne_zero hi) m

/-! ### The coefficients -/

variable (hi : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- The linear map `cₘ : U → U` with `cₘ(p t n) = p t cₘ(n)` for `p ∈ U⁺`, `t ∈ U⁰` and `n ∈ U⁻`,
where `n = ∑ₘ cₘ(n) Fᵢ^(m)` and `cₘ(n)` is in the image of the kernel of `Rᵢ`. -/
def lowerCoeff (m : ℕ) : U →ₗ[K] U :=
  (oppositeTriangularEquiv hi.of_pow.ne_zero).conj
    (.lTensor H (.lTensor (AddMonoidAlgebra K Y) c[hi, m]))

/-- `cₘ(p t n) = p t cₘ(n)` for `t ∈ U⁰` the image of an element of `K[Y]`. -/
@[simp]
theorem lowerCoeff_mul_torusAlgHom_mul (m : ℕ) (x z : H) (a : AddMonoidAlgebra K Y) :
    lowerCoeff hi m (φ⁺ x * (torusAlgHom D q a * φ⁻ z)) =
      φ⁺ x * (torusAlgHom D q a * φ⁻ (c[hi, m] z)) := by
  simp only [lowerCoeff, LinearEquiv.conj_apply_apply, oppositeTriangularEquiv_symm_mul,
    LinearMap.lTensor_tmul, oppositeTriangularEquiv_apply, oppositeTriangularMap_tmul]

/-- `cₘ(p K_y n) = p K_y cₘ(n)`. -/
@[simp]
theorem lowerCoeff_mul (m : ℕ) (x z : H) (y : Y) :
    lowerCoeff hi m (φ⁺ x * (k D q y * φ⁻ z)) = φ⁺ x * (k D q y * φ⁻ (c[hi, m] z)) := by
  simpa using lowerCoeff_mul_torusAlgHom_mul hi m x z (.single y 1)

/-- On `U⁻` the map `cₘ` is the coefficient of `Fᵢ^(m)`. -/
@[simp]
theorem lowerCoeff_negativeHalf (m : ℕ) (z : H) :
    lowerCoeff hi m (φ⁻ z) = φ⁻ (c[hi, m] z) := by
  simpa using lowerCoeff_mul hi m 1 z 0

/-- The value of `cₘ` at the product of `p K_y n` with an element of `U⁻`. -/
private theorem lowerCoeff_mul_mul_negativeHalf (m : ℕ) (x z w : H) (y : Y) :
    lowerCoeff hi m (φ⁺ x * (k D q y * φ⁻ z) * φ⁻ w) =
      φ⁺ x * (k D q y * φ⁻ (c[hi, m] (z * w))) := by
  simp only [mul_assoc, ← map_mul (negativeHalf D q), lowerCoeff_mul]

/-- `cₘ` is left linear over the positive Borel subalgebra `U⁺U⁰`. -/
theorem lowerCoeff_mul_of_mem_positiveBorel (m : ℕ) {t : U} (ht : t ∈ positiveBorel D q) (u : U) :
    lowerCoeff hi m (t * u) = t * lowerCoeff hi m u := by
  rw [positiveBorel_def] at ht
  induction ht using Algebra.adjoin_induction generalizing u with
  | mem t ht =>
    induction u using oppositeTriangular_induction with
    | mon x w z =>
      rcases ht with ⟨j, rfl⟩ | ⟨y, rfl⟩
      · have h (z : H) : φ⁺ (halfGenerator χ hχ j) * (φ⁺ x * (k D q w * φ⁻ z)) =
            φ⁺ (halfGenerator χ hχ j * x) * (k D q w * φ⁻ z) := by
          rw [map_mul, mul_assoc]
        rw [← positiveHalf_generator, h, lowerCoeff_mul, lowerCoeff_mul, h]
      · have h (z : H) : k D q y * (φ⁺ x * (k D q w * φ⁻ z)) =
            φ⁺ (halfScale χ hχ (fun j => q ^ D.pairing (D.root j) y) x) *
              (k D q (y + w) * φ⁻ z) := by
          rw [← mul_assoc, k_mul_positiveHalf, mul_assoc, k_mul_k_assoc]
        rw [h, lowerCoeff_mul, lowerCoeff_mul, h]
    | add u u' hu hu' => rw [mul_add, map_add, hu, hu', map_add, mul_add]
  | algebraMap c => rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | add s t _ _ hs ht => rw [add_mul, add_mul, map_add, hs, ht]
  | mul s t _ _ hs ht => rw [mul_assoc, hs, ht, mul_assoc]

/-- `cₘ` is left linear over `U⁰`. -/
theorem lowerCoeff_mul_of_mem_torus (m : ℕ) {t : U} (ht : t ∈ Algebra.adjoin K (Set.range (k D q)))
    (u : U) : lowerCoeff hi m (t * u) = t * lowerCoeff hi m u := by
  refine lowerCoeff_mul_of_mem_positiveBorel hi m ?_ u
  rw [positiveBorel_def]
  exact Algebra.adjoin_mono Set.subset_union_right ht

/-- From some `N` on the `cₘ(u)` are `0`, and the partial sums of `∑ₘ cₘ(u) Fᵢ^(m)` are `u`. -/
private theorem exists_lowerCoeff_cutoff (u : U) : ∃ N, (∀ m, N ≤ m → lowerCoeff hi m u = 0) ∧
    ∀ M, N ≤ M → ∑ m ∈ range M, lowerCoeff hi m u * F^(m) = u := by
  induction u using oppositeTriangular_induction with
  | mon x y z =>
    obtain ⟨N, hN⟩ := exists_halfCoeff_eq_zero (cartanBraiding_self D q i)
      (quantumFactorial_ne_zero hi) z
    refine ⟨N, fun m hm => by rw [lowerCoeff_mul, hN m hm, map_zero, mul_zero, mul_zero],
      fun M hM => ?_⟩
    conv_rhs => rw [← sum_halfCoeff_mul _ _ fun m hm => hN m (hM.trans hm)]
    simp only [lowerCoeff_mul, map_sum, mul_sum, map_mul, map_quantumDividedPower,
      negativeHalf_generator, mul_assoc]
  | add u u' hu hu' =>
    obtain ⟨N, hN, hs⟩ := hu
    obtain ⟨N', hN', hs'⟩ := hu'
    refine ⟨max N N', fun m hm => ?_, fun M hM => ?_⟩
    · rw [map_add, hN m (le_of_max_le_left hm), hN' m (le_of_max_le_right hm), add_zero]
    · simp only [map_add, add_mul, sum_add_distrib]
      rw [hs M (le_of_max_le_left hM), hs' M (le_of_max_le_right hM)]

/-- Only finitely many of the `cₘ(u)` are not `0`. -/
theorem exists_lowerCoeff_eq_zero (u : U) : ∃ N, ∀ m, N ≤ m → lowerCoeff hi m u = 0 :=
  (exists_lowerCoeff_cutoff hi u).imp fun _ h => h.1

/-- **The decomposition at a simple root**: `u = ∑ₘ cₘ(u) Fᵢ^(m)`. -/
theorem sum_lowerCoeff_mul {u : U} {N : ℕ} (hN : ∀ m, N ≤ m → lowerCoeff hi m u = 0) :
    ∑ m ∈ range N, lowerCoeff hi m u * F^(m) = u := by
  obtain ⟨N', -, hN'⟩ := exists_lowerCoeff_cutoff hi u
  rw [← eventually_constant_sum (fun m hm => by rw [hN m hm, zero_mul]) (le_max_left N N'),
    hN' _ (le_max_right N N')]

/-- `cₘ(u Fᵢ^(s)) = [m choose s] cₘ₋ₛ(u)`. For `s > m` the coefficient is `0`. -/
theorem lowerCoeff_mul_quantumDividedPower_self (u : U) (s m : ℕ) :
    lowerCoeff hi m (u * F^(s)) =
      quantumBinomial (q ^ D.symmetrizer i) m s • lowerCoeff hi (m - s) u := by
  induction u using oppositeTriangular_induction with
  | mon x y z =>
    rw [← negativeHalf_generator, ← map_quantumDividedPower, lowerCoeff_mul_mul_negativeHalf,
      halfCoeff_mul_quantumDividedPower_self]
    simp only [lowerCoeff_mul, map_smul, mul_smul_comm]
  | add u u' hu hu' => rw [add_mul, map_add, hu, hu', map_add, smul_add]

include hi in
/-- Right multiplication by `Fᵢ^(n)` on `U` is injective, if `qᵢ` is generic. -/
theorem mul_quantumDividedPower_f_injective (n : ℕ) :
    Function.Injective fun u : U => u * F^(n) := by
  refine (injective_iff_map_eq_zero (AddMonoidHom.mulRight F^(n))).2 fun u hu => ?_
  rw [AddMonoidHom.mulRight_apply] at hu
  rw [← sum_lowerCoeff_mul hi (u := u) (N := 0) fun m _ => ?_, sum_range_zero]
  have h := lowerCoeff_mul_quantumDividedPower_self hi u n (m + n)
  rw [hu, map_zero, Nat.add_sub_cancel] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (quantumBinomial_ne_zero_of_quantumFactorial_ne_zero
    (quantumFactorial_ne_zero hi _) (Nat.le_add_left n m))

/-- `cₘ(cₙ(u) y) = cₙ(u) cₘ(y)` for `y ∈ U⁻`. -/
theorem lowerCoeff_lowerCoeff_mul_negativeHalf (m n : ℕ) (u : U) (z : H) :
    lowerCoeff hi m (lowerCoeff hi n u * φ⁻ z) = lowerCoeff hi n u * φ⁻ (c[hi, m] z) := by
  induction u using oppositeTriangular_induction with
  | mon x y w =>
    rw [lowerCoeff_mul hi n, lowerCoeff_mul_mul_negativeHalf,
      halfCoeff_mul_of_mem _ _ (halfCoeff_mem _ _ n w)]
    simp only [map_mul, mul_assoc]
  | add u u' hu hu' => rw [map_add, add_mul, map_add, hu, hu', add_mul]

/-- The coefficients of a coefficient: `cₘ(cₙ(u))` is `cₙ(u)` for `m = 0` and `0` otherwise. -/
@[simp]
theorem lowerCoeff_lowerCoeff (m n : ℕ) (u : U) :
    lowerCoeff hi m (lowerCoeff hi n u) = if m = 0 then lowerCoeff hi n u else 0 := by
  simpa [apply_ite] using lowerCoeff_lowerCoeff_mul_negativeHalf hi m n u 1

/-- **The coefficients of a product with an element of `U⁻`**: `cₘ(u y) = ∑ₜ cₜ(u) cₘ(Fᵢ^(t) y)`. -/
theorem lowerCoeff_mul_negativeHalf {u : U} {N : ℕ}
    (hN : ∀ m, N ≤ m → lowerCoeff hi m u = 0) (m : ℕ) (z : H) :
    lowerCoeff hi m (u * φ⁻ z) =
      ∑ n ∈ range N, lowerCoeff hi n u * φ⁻ (c[hi, m] (θ^(n) * z)) := by
  conv_lhs => rw [← sum_lowerCoeff_mul hi hN]
  rw [sum_mul, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_assoc, ← negativeHalf_generator, ← map_quantumDividedPower, ← map_mul,
    lowerCoeff_lowerCoeff_mul_negativeHalf]

/-! ### Right multiplication by the torus -/

/-- `cₘ(u K_y) = q^(m ⟨αᵢ, y⟩) cₘ(u) K_y`. -/
theorem lowerCoeff_mul_k (m : ℕ) (u : U) (y : Y) : lowerCoeff hi m (u * k D q y) =
    (q ^ D.pairing (D.root i) y) ^ m • (lowerCoeff hi m u * k D q y) := by
  induction u using oppositeTriangular_induction with
  | mon x w z =>
    simp only [mul_assoc, negativeHalf_mul_k, k_mul_k_assoc, lowerCoeff_mul, halfCoeff_halfScale,
      torusScale_apply, map_neg, neg_neg, map_smul, mul_smul_comm]
  | add u u' hu hu' => rw [add_mul, map_add, hu, hu', map_add, add_mul, smul_add]

/-- **The maps `cₘ` and right multiplication by the torus**: `cₘ(u t) = cₘ(u) t'` if `t ∈ U⁰` and
`Fᵢ^(m) t = t' Fᵢ^(m)`. -/
theorem lowerCoeff_mul_torus {m : ℕ} {t t' : U} (ht : t ∈ Algebra.adjoin K (Set.range (k D q)))
    (h : F^(m) * t = t' * F^(m)) (u : U) :
    lowerCoeff hi m (u * t) = lowerCoeff hi m u * t' := by
  refine mul_quantumDividedPower_f_injective hi m ?_
  -- After multiplication by `Fᵢ^(m)` the statement is linear in `t` and can be checked at `K_y`.
  dsimp only
  rw [mul_assoc _ t', ← h]
  clear h
  rw [← range_torusAlgHom] at ht
  obtain ⟨a, rfl⟩ := ht
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | single y c =>
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, torusAlgHom_single, mul_smul_comm,
      map_smul, smul_mul_assoc, lowerCoeff_mul_k, quantumDividedPower_f_mul_k, mul_assoc]

end TauCeti.QuantizedEnvelopingAlgebra
