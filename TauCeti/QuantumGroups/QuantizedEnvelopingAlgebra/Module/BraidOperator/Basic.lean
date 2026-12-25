/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.StringLift
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Ring.Parity
import TauCeti.QuantumGroups.QuantumInteger.Injective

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
integrable along a set `S` there is an operator `Tᵢ` for every `i ∈ S` with `qᵢ` generic (apply
`IsIntegrableAlong.mono`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator`: Lusztig's operator `Tᵢ` on `M`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_quantumDividedPower_f_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_symm_quantumDividedPower_f_smul`: the
  string formulas for `Tᵢ` and `Tᵢ⁻¹`.
* In the namespace `TauCeti.QuantizedEnvelopingAlgebra`,
  `moduleBraidOperator_quantumDividedPower_f_smul_of_e_smul_f_smul`:
  the string formula for `Tᵢ` on vectors that need not be weight vectors.
* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_eq_sum`: the formula for `Tᵢ` on `M_λ` as
  a sum of monomials in the divided powers of `Eᵢ` and `Fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_moduleBraidOperator_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.map_moduleBraidOperator_symm_weightSpace`: `Tᵢ` and `Tᵢ⁻¹` map
  `M_λ` onto `M_(sᵢλ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_apply_of_intertwines`: `T_y Θ = Θ Tᵢ` for
  a linear map `Θ` between integrable modules that intertwines `Eᵢ, Fᵢ` with `E_y, F_y`, if
  `dᵢ = d_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_moduleBraidOperator`: `Tᵢ` commutes with `U`-linear maps
  between modules integrable along `i`.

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

/-- The scalars `t^(a(b+1))` and `t^(b(a+1))` of the string formula for `Tᵢ` at the two ends of a
string differ by the factor `t^(a-b)`, for `t ≠ 0`. -/
theorem zpow_sub_mul_pow_mul_add_one {G₀ : Type*} [GroupWithZero G₀] {t : G₀} (ht : t ≠ 0)
    (a b : ℕ) : t ^ ((a : ℤ) - b) * t ^ (b * (a + 1)) = t ^ (a * (b + 1)) := by
  rw [← zpow_natCast t (b * (a + 1)), ← zpow_natCast t (a * (b + 1)), ← zpow_add₀ ht]
  exact congrArg (t ^ ·) (by push_cast; ring)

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
    (stringReversal_comp_stringReversal hM hgen _ _ fun _ _ =>
      inv_mul_cancel₀ (mul_ne_zero (by simp) (pow_ne_zero _ hgen.ne_zero)))
    (stringReversal_comp_stringReversal hM hgen _ _ fun _ _ =>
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
  rw [moduleBraidOperator, LinearEquiv.coe_ofLinearMap,
    stringReversal_quantumDividedPower_f_smul hM hgen _ hu he hnm]

/-- The string formula for `Tᵢ` on vectors that need not be weight vectors: if `Eᵢ w = 0` and
`Eᵢ Fᵢ w = [n + m] w`, then `Tᵢ (Fᵢ^(n) w) = (-1)^m qᵢ^(m(n + 1)) Fᵢ^(m) w`, for generic `qᵢ`
and `M` integrable along `i`. -/
theorem moduleBraidOperator_quantumDividedPower_f_smul_of_e_smul_f_smul
    {w : M} {n m : ℕ} (he : e D q i • w = 0)
    (hef : e D q i • f D q i • w = quantumInteger (q ^ D.symmetrizer i) (n + m : ℕ) • w) :
    moduleBraidOperator D q M i hM hgen
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w) =
      ((-1) ^ m * (q ^ D.symmetrizer i) ^ (m * (n + 1))) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • w := by
  classical
  have hw : w ∈ ⨆ mu, weightSpace D q M mu := by
    rw [isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule]
    exact Submodule.mem_top
  obtain ⟨x, hx⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ _).mp hw
  rw [DFinsupp.sum] at hx
  have hind := iSupIndep_weightSpace (D := D) (M := M) hgen.of_pow
  -- The weight components of `w` have the same two properties.
  have hex (mu : X) (hmu : mu ∈ x.support) : e D q i • (x mu : M) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (hind.comp (add_left_injective (D.root i))) x.support (fun mu => e D q i • (x mu : M))
      (fun mu _ => e_smul_mem_weightSpace (x mu).property i)
      (by rw [← Finset.smul_sum, hx, he]) mu hmu
  have hstring (mu : X) (hmu : mu ∈ x.support) : e D q i • f D q i • (x mu : M) =
      quantumInteger (q ^ D.symmetrizer i) (D.pairing mu (D.coroot i)) • (x mu : M) := by
    simpa [quantumInteger_one hgen.sub_inv_ne_zero] using
      e_smul_f_pow_succ_smul_of_e_smul_eq_zero i (x mu).property (hex mu hmu) 0
  have hint (mu : X) (hmu : mu ∈ x.support) : e D q i • f D q i • (x mu : M) =
      quantumInteger (q ^ D.symmetrizer i) (n + m : ℕ) • (x mu : M) :=
    (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind x.support
      (fun mu => e D q i • f D q i • (x mu : M)) (fun mu => quantumInteger _ _ • (x mu : M))
      (fun mu hmu => ⟨by rw [hstring mu hmu]; exact Submodule.smul_mem _ _ (x mu).property,
        Submodule.smul_mem _ _ (x mu).property⟩)
      (by simp only [← Finset.smul_sum, hx, hef]) mu hmu
  -- So all of them have the weight `n + m` for `hᵢ`, and the string formula applies to each.
  have hpair (mu : X) (hmu : mu ∈ x.support) : D.pairing mu (D.coroot i) = n + m := by
    have hx0 : (x mu : M) ≠ 0 := by simpa using hmu
    have h0 : 0 ≤ D.pairing mu (D.coroot i) := not_lt.mp fun h =>
      hx0 (eq_zero_of_e_smul_eq_zero_of_pairing_neg i hgen (x mu).property (hex mu hmu)
        (hM.exists_pow_f_smul_eq_zero (Set.mem_singleton i) _) h)
    obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le h0
    have h := smul_left_injective K hx0 ((hstring mu hmu).symm.trans (hint mu hmu))
    rw [hl] at h ⊢
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (hgen.quantumInteger_natCast_injective h)
  rw [← hx]
  simp only [Finset.smul_sum, map_sum]
  exact Finset.sum_congr rfl fun mu hmu =>
    moduleBraidOperator_quantumDividedPower_f_smul hM hgen (x mu).property (hex mu hmu)
      (hpair mu hmu)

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
    stringReversal_quantumDividedPower_f_smul hM hgen _ hu he (n := m) (m := n) (by omega)]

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
      weightSpace D q M (D.reflection i lam) :=
  (Submodule.map_equiv_eq_iff_mapsTo _ _ _).mpr
    ⟨fun _ hu => moduleBraidOperator_mem_weightSpace hM hgen hu, fun _ hv => by
      simpa using moduleBraidOperator_symm_mem_weightSpace hM hgen hv⟩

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

include hgen in
/-- The monomial `Eᵢ^(a) Fᵢ^(b) Eᵢ^(c)` on the string vector `Fᵢ^(d + c) u`, where `u ∈ M_λ`,
`Eᵢ u = 0`, `b + d = a + m` and `⟨λ, hᵢ⟩ = d + c + m`, for generic `qᵢ`. -/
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
  have hE := quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq i
    (a := c) (b := d) (k := c + m) (quantumFactorial_ne_zero hgen _) hu he
    (by rw [hp]; push_cast; ring)
  have hF : quantumDividedPower (q ^ D.symmetrizer i) (f D q i) b •
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) d • u =
        quantumBinomial (q ^ D.symmetrizer i) (a + m) d •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m + a) • u := by
    rw [← mul_smul, quantumDividedPower_mul_quantumDividedPower _ (quantumFactorial_ne_zero hgen _),
      smul_assoc, hb, add_comm a m, ← quantumBinomial_symm _ (show d ≤ m + a by omega),
      show m + a - d = b by omega]
  have hE' := quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq i
    (a := a) (b := m) (k := d + c) (quantumFactorial_ne_zero hgen _) hu he (by rw [hp]; ring)
  simp only [hE, hF, hE', smul_comm (M := QuantizedEnvelopingAlgebra D q) (N := K),
    smul_smul (M := K), mul_assoc]

include hgen in
/-- The term `(a, c)` of `moduleBraidOperator_eq_sum` on a string vector `Fᵢ^(n) u` is a multiple of
`Fᵢ^(m) u`, for `u ∈ M_λ` with `Eᵢ u = 0` and `n + m = ⟨λ, hᵢ⟩`, and generic `qᵢ`. -/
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
  · simp [quantumDividedPower_e_smul_quantumDividedPower_f_smul_eq_zero i he hc,
      show ¬c ≤ n by omega]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [ite_eq_left hc, Nat.add_sub_cancel]
  rcases lt_or_ge (a + m) d with hb | hb
  · rw [ite_eq_right (by omega), quantumBinomial_eq_zero_of_lt _ hb, mul_zero, mul_zero, zero_smul]
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hb
  rw [ite_eq_left (by omega), show ((a : ℤ) + c + (m - (d + c : ℕ))).toNat = b by omega,
    braidMonomial_smul hgen hu he hnm hb.symm, smul_smul, braidTerm_scalar hgen.ne_zero hb.symm]
  congr 1
  ring

/-- The scalars of `braidTerm_smul` add up to the scalar of the string formula, for
`t ≠ 0` and `n < N`. -/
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
    have hs : (-1 : K) ^ (m + n) * (-1) ^ n = (-1) ^ m := by
      simpa only [add_comm m n] using neg_one_pow_add_mul_neg_one_pow (α := K) n m
    simp only [Nat.sub_zero, le_refl, ite_true, Nat.sub_self, quantumBinomial_zero_right, zero_add,
      Nat.cast_zero, mul_one]
    rw [← zpow_sub_mul_pow_mul_add_one ht m n, ← hs]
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
  conv_rhs => rw [hus.eq_sum]
  simp only [Finsupp.sum, Finset.smul_sum, Finset.ite_sum_zero]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  conv_lhs => rw [hus.eq_sum, map_finsuppSum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn := Finsupp.mem_support_iff.mp hn
  obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing hn)
  have hp : D.pairing lam (D.coroot i) = (m : ℤ) - n := by
    rw [D.pairing_add_nsmul_root_coroot_self] at hm
    omega
  simp only [hp, braidTerm_smul hgen (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm,
    ← Finset.sum_smul]
  rw [sum_braidTerm hgen.ne_zero (hlt hn), moduleBraidOperator_quantumDividedPower_f_smul hM hgen
    (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm]

/-- **Conjugation of Lusztig's operators by an intertwiner.** Let `M` be integrable along `i` and
`N` integrable along `y`, with `dᵢ = d_y` and `qᵢ = q_y` generic. If `Θ : M → N` is a linear map
with `Θ(Eᵢ m) = E_y Θ(m)` and `Θ(Fᵢ m) = F_y Θ(m)`, then `T_y Θ = Θ Tᵢ`. Nothing is assumed on how
`Θ` moves the weights. -/
theorem moduleBraidOperator_apply_of_intertwines {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N] {y : ι}
    (hi : IsIntegrableAlong D q M {i}) (hy : IsIntegrableAlong D q N {y})
    (hgi : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hgy : IsGenericQuantumParameter (q ^ D.symmetrizer y)) {Θ : M →ₗ[K] N}
    (he : ∀ m, Θ (e D q i • m) = e D q y • Θ m) (hf : ∀ m, Θ (f D q i • m) = f D q y • Θ m)
    (hd : D.symmetrizer i = D.symmetrizer y) (m : M) :
    moduleBraidOperator D q N y hy hgy (Θ m) = Θ (moduleBraidOperator D q M i hi hgi m) := by
  have hpow (n : ℕ) (v : M) : Θ (f D q i ^ n • v) = f D q y ^ n • Θ v := by
    simpa only [smul_iterate_apply] using
      (show Function.Semiconj Θ (f D q i • ·) (f D q y • ·) from hf).iterate_right n v
  have hdiv (n : ℕ) (v : M) :
      Θ (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • v) =
        quantumDividedPower (q ^ D.symmetrizer y) (f D q y) n • Θ v := by
    rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, map_smul, hpow, smul_assoc,
      hd]
  suffices h : (moduleBraidOperator D q N y hy hgy).toLinearMap ∘ₗ Θ =
      Θ ∘ₗ (moduleBraidOperator D q M i hi hgi).toLinearMap from LinearMap.congr_fun h m
  refine hi.linearMap_ext hgi fun lam u n m hu hu0 hnm => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [moduleBraidOperator_quantumDividedPower_f_smul hi hgi hu hu0 hnm, hdiv,
    LinearMap.map_smul, hdiv,
    moduleBraidOperator_quantumDividedPower_f_smul_of_e_smul_f_smul hy hgy (m := m)
      (by rw [← he, hu0, map_zero]) ?_, hd]
  have h := e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hu hu0 0
  simp only [zero_add, pow_one, pow_zero, one_smul, Nat.cast_zero, sub_zero, hnm,
    quantumInteger_one hgi.sub_inv_ne_zero, one_mul] at h
  rw [← hf, ← he, h, LinearMap.map_smul, hd, Nat.cast_add]

/-- **Naturality**: `Tᵢ` commutes with `U`-linear maps between modules integrable along `i`, for
generic `qᵢ`. -/
theorem map_moduleBraidOperator {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (hN : IsIntegrableAlong D q N {i}) (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (m : M) :
    g (moduleBraidOperator D q M i hM hgen m) = moduleBraidOperator D q N i hN hgen (g m) := by
  exact (moduleBraidOperator_apply_of_intertwines hM hN hgen hgen (Θ := g.restrictScalars K)
    (fun _ => map_smul g _ _) (fun _ => map_smul g _ _) rfl m).symm

end

end TauCeti.QuantizedEnvelopingAlgebra
