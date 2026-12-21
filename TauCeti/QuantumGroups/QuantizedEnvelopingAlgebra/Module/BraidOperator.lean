/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.StringLift
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Ring.Parity
import TauCeti.QuantumGroups.QuantumInteger.Vandermonde

/-!
# Lusztig's operators on integrable modules

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` which is integrable along an index
`i`, with `qᵢ = q^(dᵢ)` generic. Every vector of `M` is a sum of vectors `Fᵢ^(n) u`, where
`u ∈ M_λ`, `Eᵢ u = 0` and `n ≤ ⟨λ, hᵢ⟩`, and **Lusztig's operator** `Tᵢ : M ≃ M` reverses each of
these strings up to a scalar: with `n + m = ⟨λ, hᵢ⟩`,

`Tᵢ (Fᵢ^(n) u) = (-1)^m qᵢ^(m(n+1)) Fᵢ^(m) u`.

Equivalently, on `v ∈ M_λ`,

`Tᵢ v = Σ (-1)^b qᵢ^(b - ac) Eᵢ^(a) Fᵢ^(b) Eᵢ^(c) v`,

over `a, b, c ≥ 0` with `a - b + c = -⟨λ, hᵢ⟩`.

This file constructs `Tᵢ` from the string decomposition, as a `K`-linear automorphism of `M`, and
proves the second formula, that `Tᵢ` maps `M_λ` onto `M_(sᵢλ)`, and that it commutes with
`U`-linear maps. Only local nilpotence of `Eᵢ` and `Fᵢ` for the given `i` is used, so for a module
integrable along a set `S` there is an operator `Tᵢ` for every `i ∈ S` (apply
`IsIntegrableAlong.mono`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator`: Lusztig's operator `Tᵢ` on `M`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_quantumDividedPower_f_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_symm_quantumDividedPower_f_smul`: the
  string formulas for `Tᵢ` and `Tᵢ⁻¹`.
* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_eq_sum`: the formula for `Tᵢ` on `M_λ` as
  a sum of monomials in the divided powers of `Eᵢ` and `Fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_moduleBraidOperator_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.map_moduleBraidOperator_symm_weightSpace`: `Tᵢ` and `Tᵢ⁻¹` map
  `M_λ` onto `M_(sᵢλ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_moduleBraidOperator`: `Tᵢ` commutes with `U`-linear maps.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {i : ι}

/-! ### Reversing strings -/

section StringReversal

variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (r s : ℕ → ℕ → K)

/-- The linear map sending `Fᵢ^(n) u` to `r n m • Fᵢ^(m) u` for `u ∈ M_λ` with `Eᵢ u = 0` and
`n + m = ⟨λ, hᵢ⟩`. -/
private noncomputable def stringReversal : M →ₗ[K] M :=
  stringLift (fun lam n => r n (D.pairing lam (D.coroot i) - n).toNat •
    Algebra.lsmul K K M (quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing lam (D.coroot i) - n).toNat)) hM hgen

private theorem stringReversal_smul {lam : X} {u : M} {n m : ℕ} (hu : u ∈ weightSpace D q M lam)
    (he : e D q i • u = 0) (hnm : D.pairing lam (D.coroot i) = n + m) :
    stringReversal hM hgen r (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
      r n m • quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u := by
  rw [stringReversal, stringLift_quantumDividedPower_f_smul _ hM hgen hu he (by omega),
    show (D.pairing lam (D.coroot i) - n).toNat = m by omega, LinearMap.smul_apply,
    Algebra.lsmul_coe]

/-- Reversing strings twice, with inverse coefficients, is the identity. -/
private theorem stringReversal_comp (hrs : ∀ n m, r n m * s m n = 1) :
    stringReversal hM hgen s ∘ₗ stringReversal hM hgen r = LinearMap.id :=
  hM.linearMap_ext hgen fun lam u n m hu he hnm => by
    rw [LinearMap.comp_apply, stringReversal_smul hM hgen r hu he hnm, map_smul,
      stringReversal_smul hM hgen s hu he (n := m) (m := n) (by omega), smul_smul, hrs, one_smul,
      LinearMap.id_apply]

/-- Reversing strings reflects weights, whatever the coefficients. -/
private theorem stringReversal_mem_weightSpace {lam : X} {u : M}
    (hu : u ∈ weightSpace D q M lam) :
    stringReversal hM hgen r u ∈ weightSpace D q M (D.reflection i lam) := by
  obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [hus.eq_sum, map_finsuppSum]
  refine sum_mem fun n hn => ?_
  obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing (Finsupp.mem_support_iff.mp hn))
  dsimp only
  rw [stringReversal_smul hM hgen r (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm]
  convert Submodule.smul_mem _ _
    (quantumDividedPower_f_smul_mem_weightSpace (hus.mem_weightSpace n) i m) using 2
  rw [D.pairing_add_nsmul_root_coroot_self] at hm
  rw [D.reflection_apply, show D.pairing lam (D.coroot i) = (m : ℤ) - n by omega]
  module

end StringReversal

/-! ### The operator `Tᵢ` -/

variable (D q M) in
/-- **Lusztig's operator** `Tᵢ` on a module integrable along `i`, for generic `qᵢ`: the linear
automorphism with `Tᵢ (Fᵢ^(n) u) = (-1)^m qᵢ^(m(n+1)) Fᵢ^(m) u` for `u ∈ M_λ` with `Eᵢ u = 0` and
`n + m = ⟨λ, hᵢ⟩` (`moduleBraidOperator_quantumDividedPower_f_smul`). -/
noncomputable def moduleBraidOperator (i : ι) (hM : IsIntegrableAlong D q M {i})
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) : M ≃ₗ[K] M :=
  .ofLinearMap
    (stringReversal hM hgen fun n m => (-1) ^ m * (q ^ D.symmetrizer i) ^ (m * (n + 1)))
    (stringReversal hM hgen fun m n => ((-1) ^ m * (q ^ D.symmetrizer i) ^ (m * (n + 1)))⁻¹)
    (stringReversal_comp hM hgen _ _ fun _ _ =>
      inv_mul_cancel₀ (mul_ne_zero (by simp) (pow_ne_zero _ hgen.ne_zero)))
    (stringReversal_comp hM hgen _ _ fun _ _ =>
      mul_inv_cancel₀ (mul_ne_zero (by simp) (pow_ne_zero _ hgen.ne_zero)))

section

variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **The string formula for `Tᵢ`**: `Tᵢ (Fᵢ^(n) u) = (-1)^m qᵢ^(m(n+1)) Fᵢ^(m) u` for `u ∈ M_λ`
with `Eᵢ u = 0` and `n + m = ⟨λ, hᵢ⟩`. -/
theorem moduleBraidOperator_quantumDividedPower_f_smul {lam : X} {u : M} {n m : ℕ}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
    (hnm : D.pairing lam (D.coroot i) = n + m) :
    moduleBraidOperator D q M i hM hgen
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
      ((-1) ^ m * (q ^ D.symmetrizer i) ^ (m * (n + 1))) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u := by
  rw [moduleBraidOperator, LinearEquiv.coe_ofLinearMap, stringReversal_smul hM hgen _ hu he hnm]

/-- **The string formula for `Tᵢ⁻¹`**: `Tᵢ⁻¹ (Fᵢ^(m) u) = ((-1)^m qᵢ^(m(n+1)))⁻¹ Fᵢ^(n) u` for
`u ∈ M_λ` with `Eᵢ u = 0` and `n + m = ⟨λ, hᵢ⟩`. -/
theorem moduleBraidOperator_symm_quantumDividedPower_f_smul {lam : X} {u : M} {n m : ℕ}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
    (hnm : D.pairing lam (D.coroot i) = n + m) :
    (moduleBraidOperator D q M i hM hgen).symm
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u) =
      ((-1) ^ m * (q ^ D.symmetrizer i) ^ (m * (n + 1)))⁻¹ •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u := by
  rw [moduleBraidOperator, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    stringReversal_smul hM hgen _ hu he (n := m) (m := n) (by omega)]

/-- `Tᵢ` maps `M_λ` into `M_(sᵢλ)`. -/
theorem moduleBraidOperator_mem_weightSpace {lam : X} {u : M} (hu : u ∈ weightSpace D q M lam) :
    moduleBraidOperator D q M i hM hgen u ∈ weightSpace D q M (D.reflection i lam) := by
  rw [moduleBraidOperator, LinearEquiv.coe_ofLinearMap]
  exact stringReversal_mem_weightSpace hM hgen _ hu

/-- `Tᵢ⁻¹` maps `M_λ` into `M_(sᵢλ)`. -/
theorem moduleBraidOperator_symm_mem_weightSpace {lam : X} {u : M}
    (hu : u ∈ weightSpace D q M lam) :
    (moduleBraidOperator D q M i hM hgen).symm u ∈ weightSpace D q M (D.reflection i lam) := by
  rw [moduleBraidOperator, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap]
  exact stringReversal_mem_weightSpace hM hgen _ hu

/-- **`Tᵢ` induces the simple reflection on weights**: `Tᵢ M_λ = M_(sᵢλ)`. -/
@[simp]
theorem map_moduleBraidOperator_weightSpace (lam : X) :
    (weightSpace D q M lam).map (moduleBraidOperator D q M i hM hgen).toLinearMap =
      weightSpace D q M (D.reflection i lam) := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact moduleBraidOperator_mem_weightSpace hM hgen hu
  · refine ⟨_, ?_, (moduleBraidOperator D q M i hM hgen).apply_symm_apply v⟩
    simpa using moduleBraidOperator_symm_mem_weightSpace hM hgen hv

/-- `Tᵢ⁻¹` induces the simple reflection on weights: `Tᵢ⁻¹ M_λ = M_(sᵢλ)`. -/
@[simp]
theorem map_moduleBraidOperator_symm_weightSpace (lam : X) :
    (weightSpace D q M lam).map (moduleBraidOperator D q M i hM hgen).symm.toLinearMap =
      weightSpace D q M (D.reflection i lam) := by
  rw [Submodule.map_symm_eq_iff, map_moduleBraidOperator_weightSpace, D.reflection_reflection]

private theorem braidTerm_scalar {t : K} (ht : t ≠ 0) {a b c d m : ℕ} (hb : b + d = a + m) :
    (-1) ^ b * t ^ ((a : ℤ) + c + (m - (d + c : ℕ)) - a * c) =
      (-1) ^ (c + m + (d + c)) * (-1) ^ a * (t ^ ((c : ℤ) + (m - (d + c : ℕ))) *
        t ^ ((a : ℤ) * ((d : ℕ) + 1 - (d + c : ℕ)))) := by
  congr 1
  · rw [← pow_add, show c + m + (d + c) + a = b + 2 * (d + c) by omega, neg_one_pow_add_two_mul]
  · rw [← zpow_add₀ ht]
    exact congrArg (t ^ ·) (by push_cast; ring)

include hM hgen in
/-- `Eᵢ^(a) Fᵢ^(m + a) u = [k choose a] Fᵢ^(m) u` when `Eᵢ u = 0` and `⟨λ, hᵢ⟩ = m + k`. For `a > k`
both sides vanish. -/
private theorem e_smul_f_add_smul {lam : X} {u : M} {m k : ℕ} (hu : u ∈ weightSpace D q M lam)
    (he : e D q i • u = 0) (hmk : D.pairing lam (D.coroot i) = m + k) (a : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m + a) • u =
      quantumBinomial (q ^ D.symmetrizer i) k a •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u := by
  rcases lt_or_ge k a with ha | ha
  · have h := f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
      (hM.exists_pow_f_smul_eq_zero rfl u)
    have h0 : quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m + a) • u = 0 := by
      rw [quantumDividedPower_def, smul_assoc, pow_smul_eq_zero_of_le (by omega) h, smul_zero]
    rw [h0, smul_zero, quantumBinomial_eq_zero_of_lt _ ha, zero_smul]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha
    exact quantumDividedPower_e_smul_quantumDividedPower_f_add_smul i
      (quantumFactorial_ne_zero hgen _) hu he (by rw [hmk]; push_cast; ring)

include hM hgen in
/-- The monomial `Eᵢ^(a) Fᵢ^(b) Eᵢ^(c)` on the string vector `Fᵢ^(d + c) u`, where `b + d = a + m`
and `⟨λ, hᵢ⟩ = d + c + m`. -/
private theorem braidMonomial_smul {lam : X} {u : M} {a b c d m : ℕ}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
    (hp : D.pairing lam (D.coroot i) = (d + c : ℕ) + m) (hb : b + d = a + m) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) b •
        quantumDividedPower (q ^ D.symmetrizer i) (e D q i) c •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (d + c) • u =
      (quantumBinomial (q ^ D.symmetrizer i) (c + m) c *
          quantumBinomial (q ^ D.symmetrizer i) (a + m) d *
          quantumBinomial (q ^ D.symmetrizer i) (d + c) a) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u := by
  have hE := e_smul_f_add_smul hM hgen hu he (m := d) (k := c + m)
    (by rw [hp]; push_cast; ring) c
  have hF : quantumDividedPower (q ^ D.symmetrizer i) (f D q i) b •
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) d • u =
        quantumBinomial (q ^ D.symmetrizer i) (a + m) d •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m + a) • u := by
    rw [← mul_smul, quantumDividedPower_mul_quantumDividedPower _ (quantumFactorial_ne_zero hgen _),
      smul_assoc, hb, add_comm a m, ← quantumBinomial_symm _ (show d ≤ m + a by omega),
      show m + a - d = b by omega]
  have hE' := e_smul_f_add_smul hM hgen hu he (m := m) (k := d + c) (by rw [hp]; ring) a
  rw [hE, smul_comm _ (quantumBinomial _ (c + m) c), hF,
    smul_comm _ (quantumBinomial _ (c + m) c), smul_comm _ (quantumBinomial _ (a + m) d), hE',
    smul_smul, smul_smul]

include hM hgen in
/-- The term `(a, c)` of `moduleBraidOperator_eq_sum` on a string vector `Fᵢ^(n) u` is a multiple of
`Fᵢ^(m) u`, `n + m = ⟨λ, hᵢ⟩`. -/
private theorem braidTerm_smul {lam : X} {u : M} {n m : ℕ} (hu : u ∈ weightSpace D q M lam)
    (he : e D q i • u = 0) (hnm : D.pairing lam (D.coroot i) = n + m) (a c : ℕ) :
    (if 0 ≤ (a : ℤ) + c + (m - n) then
        ((-1) ^ ((a : ℤ) + c + (m - n)).toNat *
          (q ^ D.symmetrizer i) ^ ((a : ℤ) + c + (m - n) - a * c)) •
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) ((a : ℤ) + c + (m - n)).toNat •
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) c •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u else 0) =
      (if c ≤ n then (-1) ^ (c + m + n) * (q ^ D.symmetrizer i) ^ ((c : ℤ) + (m - n)) *
          quantumBinomial (q ^ D.symmetrizer i) (c + m) c *
          ((-1) ^ a * (q ^ D.symmetrizer i) ^ ((a : ℤ) * ((n - c : ℕ) + 1 - n)) *
            quantumBinomial (q ^ D.symmetrizer i) n a *
            quantumBinomial (q ^ D.symmetrizer i) (a + m) (n - c)) else 0) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u := by
  rcases lt_or_ge n c with hc | hc
  · have h0 : quantumDividedPower (q ^ D.symmetrizer i) (e D q i) c •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u = 0 := by
      rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc,
        smul_comm (e D q i ^ c), e_pow_smul_f_pow_smul_eq_zero i he hc, smul_zero, smul_zero]
    simp [h0, show ¬c ≤ n by omega]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [ite_eq_left hc, Nat.add_sub_cancel]
  rcases lt_or_ge (a + m) d with hb | hb
  · rw [ite_eq_right (by omega), quantumBinomial_eq_zero_of_lt _ hb, mul_zero, mul_zero, zero_smul]
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hb
  rw [ite_eq_left (by omega), show ((a : ℤ) + c + (m - (d + c : ℕ))).toNat = b by omega,
    braidMonomial_smul hM hgen hu he hnm hb.symm, smul_smul, braidTerm_scalar hgen.ne_zero hb.symm]
  congr 1
  ring

/-- The scalars of `braidTerm_smul` add up to the scalar of the string formula. -/
private theorem sum_braidTerm {t : K} (ht : t ≠ 0) {n m N : ℕ} (hN : n < N) :
    ∑ a ∈ Finset.range N, ∑ c ∈ Finset.range N,
      (if c ≤ n then (-1) ^ (c + m + n) * t ^ ((c : ℤ) + (m - n)) * quantumBinomial t (c + m) c *
        ((-1) ^ a * t ^ ((a : ℤ) * ((n - c : ℕ) + 1 - n)) * quantumBinomial t n a *
          quantumBinomial t (a + m) (n - c)) else 0) = (-1) ^ m * t ^ (m * (n + 1)) := by
  have hinner (c : ℕ) : ∑ a ∈ Finset.range N, (-1 : K) ^ a *
      t ^ ((a : ℤ) * ((n - c : ℕ) + 1 - n)) * quantumBinomial t n a *
        quantumBinomial t (a + m) (n - c) =
      if n ≤ n - c then (-1) ^ n * t ^ (n * (m + 1)) * quantumBinomial t m (n - c - n) else 0 := by
    rw [← sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add ht]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hN) fun a _ ha => ?_).symm
    rw [quantumBinomial_eq_zero_of_lt t (by simpa using ha), mul_zero, zero_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp only [Nat.zero_le, ite_true, ← Finset.mul_sum, hinner]
    have h : t ^ ((m : ℤ) - n) * t ^ (n * (m + 1)) = t ^ (m * (n + 1)) := by
      rw [← zpow_natCast t (n * (m + 1)), ← zpow_natCast t (m * (n + 1)), ← zpow_add₀ ht]
      exact congrArg (t ^ ·) (by push_cast; ring)
    have hs : (-1 : K) ^ (m + n) * (-1) ^ n = (-1) ^ m := by
      simpa only [add_comm m n] using neg_one_pow_add_mul_neg_one_pow (α := K) n m
    simp only [Nat.sub_zero, le_refl, ite_true, Nat.sub_self, quantumBinomial_zero_right, zero_add,
      Nat.cast_zero, mul_one]
    rw [← h, ← hs]
    ring
  · intro c _ hc
    split_ifs with hcn
    · rw [← Finset.mul_sum, hinner, ite_eq_right (by omega), mul_zero]
    · exact Finset.sum_const_zero
  · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h

/-- **Lusztig's formula for `Tᵢ`** on a vector `v ∈ M_λ`, `p = ⟨λ, hᵢ⟩`:
`Tᵢ v = Σ (-1)^b qᵢ^(b - ac) Eᵢ^(a) Fᵢ^(b) Eᵢ^(c) v`, over `a, b, c ≥ 0` with `a - b + c = -p`. The
sum may be cut off at `a, c < N` for any `N` with `Eᵢᴺ v = 0`. -/
theorem moduleBraidOperator_eq_sum {lam : X} {v : M} (hv : v ∈ weightSpace D q M lam) {N : ℕ}
    (hN : e D q i ^ N • v = 0) :
    moduleBraidOperator D q M i hM hgen v =
      ∑ a ∈ Finset.range N, ∑ c ∈ Finset.range N,
        if 0 ≤ (a : ℤ) + c + D.pairing lam (D.coroot i) then
          ((-1) ^ ((a : ℤ) + c + D.pairing lam (D.coroot i)).toNat *
            (q ^ D.symmetrizer i) ^ ((a : ℤ) + c + D.pairing lam (D.coroot i) - a * c)) •
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
              ((a : ℤ) + c + D.pairing lam (D.coroot i)).toNat •
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) c • v
        else 0 := by
  obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hv
  have hlt {n : ℕ} (hn : us n ≠ 0) : n < N := by
    by_contra h
    exact hn (hus.eq_zero_of_e_pow_smul_eq_zero hgen hN (not_lt.mp h))
  have hterm (P : Prop) [Decidable P] (r : K) (x y z : QuantizedEnvelopingAlgebra D q) :
      (if P then r • x • y • z • v else 0) = ∑ n ∈ us.support, if P then r • x • y • z •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • us n else 0 := by
    split_ifs
    · conv_lhs => rw [hus.eq_sum]
      simp only [Finsupp.sum, Finset.smul_sum]
    · exact Finset.sum_const_zero.symm
  simp only [hterm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  conv_lhs => rw [hus.eq_sum, map_finsuppSum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn := Finsupp.mem_support_iff.mp hn
  obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing hn)
  have hp : D.pairing lam (D.coroot i) = (m : ℤ) - n := by
    rw [D.pairing_add_nsmul_root_coroot_self] at hm
    omega
  simp only [hp, braidTerm_smul hM hgen (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm,
    ← Finset.sum_smul]
  rw [sum_braidTerm hgen.ne_zero (hlt hn), moduleBraidOperator_quantumDividedPower_f_smul hM hgen
    (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm]

/-- **Naturality**: `Tᵢ` commutes with `U`-linear maps. -/
theorem map_moduleBraidOperator {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (hN : IsIntegrableAlong D q N {i}) (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (m : M) :
    g (moduleBraidOperator D q M i hM hgen m) = moduleBraidOperator D q N i hN hgen (g m) := by
  suffices h : g.restrictScalars K ∘ₗ (moduleBraidOperator D q M i hM hgen).toLinearMap =
      (moduleBraidOperator D q N i hN hgen).toLinearMap ∘ₗ g.restrictScalars K from
    LinearMap.congr_fun h m
  refine hM.linearMap_ext hgen fun lam u n m hu he hnm => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply]
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hnm, g.map_smul_of_tower,
    map_smul, map_smul, moduleBraidOperator_quantumDividedPower_f_smul hN hgen
      (map_mem_weightSpace g hu) (by rw [← map_smul, he, map_zero]) hnm]

end

end TauCeti.QuantizedEnvelopingAlgebra
