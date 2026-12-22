/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation

/-!
# Divided powers and the integral form on weight vectors

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` with weight spaces `M_μ`. A word in
the divided powers `Fᵢ^(n)` lowers the weight by the weight of the word
(`list_prod_quantumDividedPower_f_smul_mem_weightSpace`).

For `q = v` the image of `T` in a field `K` over `A = ℤ[v, v⁻¹]`, and Lusztig's integral form `U_A`:

* `[K_y; c choose m]` acts on a vector of weight `μ` by the Laurent Gaussian
  `[⟨μ, y⟩ + c choose m]_v`, when `[m]_v! ≠ 0` (`toralBinomial_smul_of_mem_weightSpace`);
* the toral part `U_A^0` acts on a weight vector by scalars from `A`
  (`exists_smul_eq_of_mem_integralFormTorus`);
* the positive part `U_A^+` acts by scalars from `A` on a vector killed by every `Eᵢ`
  (`exists_smul_eq_of_mem_integralFormPositive`);
* on a vector `m` of weight `μ` with `Eᵢ m = 0`, when `[j+r]_(vᵢ)! ≠ 0`,
  `Eᵢ^(r) Fᵢ^(j+r) m = [⟨μ, hᵢ⟩ - j choose r]_(vᵢ) Fᵢ^(j) m`
  (`quantumDividedPower_e_smul_quantumDividedPower_f_add_smul`).

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K]

/-! ### Words in the divided powers -/

section Weight

variable {q : K} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {mu : X} {m : M}

/-- The word `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ)` in the divided powers lowers the weight by
`n₁ α_(i₁) + ⋯ + nₖ α_(iₖ)`. -/
theorem list_prod_quantumDividedPower_f_smul_mem_weightSpace (hm : m ∈ weightSpace D q M mu)
    (d : ι → K) (l : List (ι × ℕ)) :
    (l.map fun p => quantumDividedPower (d p.1) (f D q p.1) p.2).prod • m ∈
      weightSpace D q M (mu - (l.map fun p => p.2 • D.root p.1).sum) := by
  induction l with
  | nil => simpa using hm
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, mul_smul, List.sum_cons]
    rw [add_comm, ← sub_sub]
    exact quantumDividedPower_f_smul_mem_weightSpace ih p.1 p.2 _

end Weight

/-! ### The integral form on highest-weight vectors -/

section IntegralForm

variable [Algebra ℤ[T;T⁻¹] K] {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)

/-- The elements of `U_v` acting on `m` by a scalar from `ℤ[v, v⁻¹]`, an `ℤ[v, v⁻¹]`-subalgebra. -/
private def scalarSubalgebra (m : M) : Subalgebra ℤ[T;T⁻¹] U where
  carrier := {x | ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m}
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by rw [mul_smul, hb, smul_comm, ha, smul_smul, map_mul, mul_comm]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [add_smul, ha, hb, map_add, add_smul]⟩
  algebraMap_mem' a := ⟨a, by
    rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K U, algebraMap_smul]⟩

/-- The toral binomial `[K_y; c choose m]` acts on a vector of weight `μ` by the Laurent Gaussian
`[⟨μ, y⟩ + c choose m]_v`, when `[m]_v! ≠ 0`. -/
theorem toralBinomial_smul_of_mem_weightSpace {mu : X} {w : M} (hw : w ∈ weightSpace D v M mu)
    (y : Y) (c : ℤ) {m : ℕ} (hm : quantumFactorial v m ≠ 0) :
    toralBinomial D v v y c m • w =
      algebraMap ℤ[T;T⁻¹] K (signedLaurentQuantumBinomial (D.pairing mu y + c) m) • w :=
  toralBinomial_smul_of_k_smul_zpow (D := D) (mem_weightSpace.mp hw y) c hm

/-- On a weight vector, the toral part `U_A^0` of the integral form acts by scalars from
`ℤ[v, v⁻¹]`. -/
theorem exists_smul_eq_of_mem_integralFormTorus {mu : X} {m : M}
    (hm : m ∈ weightSpace D v M mu) {x : U} (hx : x ∈ integralFormTorus D K) :
    ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m := by
  suffices integralFormTorus D K ≤ scalarSubalgebra m from this hx
  rw [integralFormTorus_def, Algebra.adjoin_le_iff]
  rintro _ (⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩)
  · exact ⟨T (D.pairing mu y), by
    rw [algebraMap_T_eq_laurentParameter_zpow]; exact mem_weightSpace.mp hm y⟩
  · by_cases hn : quantumFactorial v n = 0
    · exact ⟨0, by simp [toralBinomial_eq_zero_of_quantumFactorial_eq_zero D v hn]⟩
    · exact ⟨_, toralBinomial_smul_of_mem_weightSpace hm y c hn⟩

/-- On a vector killed by every `Eᵢ`, the positive part `U_A^+` of the integral form acts by
scalars from `ℤ[v, v⁻¹]`. -/
theorem exists_smul_eq_of_mem_integralFormPositive {m : M} (hm : ∀ i, e D v i • m = 0) {x : U}
    (hx : x ∈ integralFormPositive D K) :
    ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m := by
  suffices integralFormPositive D K ≤ scalarSubalgebra m from this hx
  rw [integralFormPositive_def, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨i, n⟩, rfl⟩
  rcases n with _ | n
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simpa using quantumDividedPower_e_succ_smul (hm i) n _⟩

/-- On a vector `m` of weight `μ` killed by `Eᵢ`,
`Eᵢ^(r) Fᵢ^(j+r) m = [⟨μ, hᵢ⟩ - j choose r]_(vᵢ) Fᵢ^(j) m` for the divided powers in `vᵢ = v^(dᵢ)`,
when `[j+r]_(vᵢ)! ≠ 0`. -/
theorem quantumDividedPower_e_smul_quantumDividedPower_f_add_smul {mu : X} {m : M}
    (hm : m ∈ weightSpace D v M mu) {i : ι} (he : e D v i • m = 0) {r j : ℕ}
    (hq : quantumFactorial (v ^ D.symmetrizer i) (j + r) ≠ 0) :
    quantumDividedPower (v ^ D.symmetrizer i) (e D v i) r •
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) (j + r) • m =
      laurentEval (R := ℤ) (laurentParameterUnit K ^ D.symmetrizer i)
          (signedLaurentQuantumBinomial (D.pairing mu (D.coroot i) - j) r) •
        quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j • m := by
  have hk : k D v (D.simpleTorus i) • m =
      (((laurentParameterUnit K ^ D.symmetrizer i) ^ D.pairing mu (D.coroot i) : Kˣ) : K) • m := by
    simpa [simpleK_def] using simpleK_smul_of_mem_weightSpace hm i
  have h := laurentEval_zpow_toralBinomialPolynomial (laurentParameterUnit K ^ D.symmetrizer i)
    (D.pairing mu (D.coroot i)) (-j) (m := r)
    (by simpa using quantumFactorial_ne_zero_of_le (Nat.le_add_left r j) hq)
  rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit, ← sub_eq_add_neg] at h
  -- Only the summand with no divided power of `Eᵢ` on the right survives on `m`.
  have hlow (t : ℕ) (ht : t ∈ Finset.range r) :
      quantumDividedPower (v ^ D.symmetrizer i) (e D v i) (r - t) • m = 0 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_one_of_ne_zero
      (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp ht))
    rw [hs, quantumDividedPower_e_succ_smul he]
  have hc : 2 * (r : ℤ) - r - ((j + r : ℕ) : ℤ) = -j := by push_cast; ring
  rw [← mul_smul, quantumDividedPower_e_mul_quantumDividedPower_f i r (j + r)
      (by rwa [Nat.max_eq_right (Nat.le_add_left r j)]),
    Nat.min_eq_left (Nat.le_add_left r j), Finset.sum_range_succ, add_smul, Finset.sum_smul,
    Finset.sum_eq_zero fun t ht => by rw [mul_smul, hlow t ht, smul_zero]]
  simp only [zero_add, Nat.sub_self, quantumDividedPower_zero, mul_one, Nat.add_sub_cancel,
    mul_smul, hc]
  rw [toralBinomial_smul_of_k_smul D _ hk, h, smul_comm]

end IntegralForm

end TauCeti.QuantizedEnvelopingAlgebra
