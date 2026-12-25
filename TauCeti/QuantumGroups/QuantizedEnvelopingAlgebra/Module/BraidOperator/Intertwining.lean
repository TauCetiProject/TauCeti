/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BraidOperator.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic
import TauCeti.QuantumGroups.QuantumInteger.Binomial

/-!
# Lusztig's operators intertwine the braid automorphisms

Let `Tᵢ : M ≃ M` be Lusztig's operator (`moduleBraidOperator`) on a module `M` over
`U = QuantizedEnvelopingAlgebra D q` integrable along `i`, for generic `q`. This file proves
`Tᵢ (u • m) = Tᵢ(u) • Tᵢ m` for `u ∈ U`, where `Tᵢ(u)` is the algebra automorphism `braidOperator`.

It is enough to treat the generators. For `K_y`, `Eᵢ` and `Fᵢ` this is the string formula. For `Eⱼ`,
`j ≠ i`, put `N = -aᵢⱼ`, so that `Tᵢ(Eⱼ)` is the top raising string `x_N`. Since `Eⱼ` commutes with
`Fᵢ`, and `x_N` with `Kᵢ⁻¹Eᵢ`, the vectors `m` with `Tᵢ (Eⱼ m) = x_N Tᵢ m` are stable under `Fᵢ`, so
one may assume `Eᵢ m = 0`; there the identity is an alternating sum of quantum binomial
coefficients. The case of `Fⱼ` follows from that of `Eⱼ` by letting `U` act through the Chevalley
involution, which changes `Tᵢ` on `M_μ` by the factor `(-qᵢ)^⟨μ, hᵢ⟩`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_smul`: `Tᵢ (u • m) = Tᵢ(u) • Tᵢ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_symm_smul`: the same for `Tᵢ⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {i : ι}

section RankOne

variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- `Tᵢ (K_y m) = K_(sᵢy) Tᵢ m`, for `M` integrable along `i` and `qᵢ` generic. -/
theorem moduleBraidOperator_k_smul (y : Y) (m : M) :
    moduleBraidOperator D q M i hM hgen (k D q y • m) =
      k D q (D.coreflection i y) • moduleBraidOperator D q M i hM hgen m := by
  suffices h : (moduleBraidOperator D q M i hM hgen).toLinearMap ∘ₗ
      DistribSMul.toLinearMap K M (k D q y) =
        DistribSMul.toLinearMap K M (k D q (D.coreflection i y)) ∘ₗ
          (moduleBraidOperator D q M i hM hgen).toLinearMap from LinearMap.congr_fun h m
  refine hM.linearMap_ext hgen fun lam u n m hu _ _ => ?_
  have hv := quantumDividedPower_f_smul_mem_weightSpace hu i n (q ^ D.symmetrizer i)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DistribSMul.toLinearMap_apply]
  rw [mem_weightSpace.mp hv, map_smul,
    mem_weightSpace.mp (moduleBraidOperator_mem_weightSpace hM hgen hv),
    D.pairing_reflection_coreflection]

/-- `Tᵢ (Fᵢ m) = -Kᵢ⁻¹Eᵢ Tᵢ m`, for `M` integrable along `i` and `qᵢ` generic. -/
theorem moduleBraidOperator_f_smul_self (m : M) :
    moduleBraidOperator D q M i hM hgen (f D q i • m) =
      -(simpleKInv D q i * e D q i) • moduleBraidOperator D q M i hM hgen m := by
  suffices h : (moduleBraidOperator D q M i hM hgen).toLinearMap ∘ₗ
      DistribSMul.toLinearMap K M (f D q i) =
        DistribSMul.toLinearMap K M (-(simpleKInv D q i * e D q i)) ∘ₗ
          (moduleBraidOperator D q M i hM hgen).toLinearMap from LinearMap.congr_fun h m
  refine hM.linearMap_ext hgen fun lam u n m hu he hnm => ?_
  have hq := hgen.ne_zero
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DistribSMul.toLinearMap_apply]
  -- `Fᵢ Fᵢ^(n) = [n + 1] Fᵢ^(n + 1)`
  rw [← mul_smul, mul_quantumDividedPower_self _ (quantumFactorial_ne_zero hgen _), smul_assoc,
    map_smul]
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hnm, neg_smul, mul_smul,
    smul_comm (e D q i)]
  rcases m with _ | m
  · have h0 : quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (n + 1) • u = 0 := by
      rw [quantumDividedPower_def, smul_assoc, pow_smul_eq_zero_of_le (by omega)
        (f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hu he (hM.exists_pow_f_smul_eq_zero rfl u)),
        smul_zero]
    simp [h0, he]
  · have h1 := quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq i
      (quantumFactorial_ne_zero hgen _) hu he
      (a := 1) (b := m) (k := 1 + n) (by rw [hnm]; push_cast; ring)
    rw [quantumDividedPower_one hgen.sub_inv_ne_zero, quantumBinomial_one_right
      hgen.sub_inv_ne_zero] at h1
    rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he (n := n + 1) (m := m)
      (by rw [hnm]; push_cast; ring), h1, smul_comm (simpleKInv D q i),
      smul_comm (simpleKInv D q i), simpleKInv_smul_of_mem_weightSpace
        (quantumDividedPower_f_smul_mem_weightSpace hu i m _),
      D.pairing_sub_nsmul_root_coroot_self, hnm, smul_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have h2 : (q ^ D.symmetrizer i) ^ ((m + 1) * (n + 1)) *
        (q ^ D.symmetrizer i) ^ (-((n : ℤ) + (m + 1 : ℕ) - 2 * m)) =
          (q ^ D.symmetrizer i) ^ (m * (n + 1 + 1)) := by
      rw [← zpow_natCast _ ((m + 1) * (n + 1)), ← zpow_natCast _ (m * (n + 1 + 1)),
        ← zpow_add₀ hq]
      exact congrArg (_ ^ ·) (by push_cast; ring)
    rw [← h2, show ((1 + n : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
    ring

/-- `Tᵢ (Eᵢ m) = -FᵢKᵢ Tᵢ m`, for `M` integrable along `i` and `qᵢ` generic. -/
theorem moduleBraidOperator_e_smul_self (m : M) :
    moduleBraidOperator D q M i hM hgen (e D q i • m) =
      -(f D q i * simpleK D q i) • moduleBraidOperator D q M i hM hgen m := by
  suffices h : (moduleBraidOperator D q M i hM hgen).toLinearMap ∘ₗ
      DistribSMul.toLinearMap K M (e D q i) =
        DistribSMul.toLinearMap K M (-(f D q i * simpleK D q i)) ∘ₗ
          (moduleBraidOperator D q M i hM hgen).toLinearMap from LinearMap.congr_fun h m
  refine hM.linearMap_ext hgen fun lam u n m hu he hnm => ?_
  have hq := hgen.ne_zero
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DistribSMul.toLinearMap_apply]
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hnm, neg_smul, mul_smul,
    smul_comm (simpleK D q i), simpleK_smul_of_mem_weightSpace
      (quantumDividedPower_f_smul_mem_weightSpace hu i m _),
    D.pairing_sub_nsmul_root_coroot_self, hnm]
  -- `Fᵢ Fᵢ^(m) = [m + 1] Fᵢ^(m + 1)`
  rw [smul_comm (f D q i), smul_comm (f D q i), ← mul_smul (f D q i) (quantumDividedPower _ _ m),
    mul_quantumDividedPower_self _ (quantumFactorial_ne_zero hgen _), smul_assoc]
  rcases n with _ | n
  · have h0 : quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m + 1) • u = 0 := by
      rw [quantumDividedPower_def, smul_assoc, pow_smul_eq_zero_of_le (by omega)
        (f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hu he (hM.exists_pow_f_smul_eq_zero rfl u)),
        smul_zero]
    simp [h0, he]
  · have h1 := quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq i
      (quantumFactorial_ne_zero hgen _) hu he
      (a := 1) (b := n) (k := 1 + m) (by rw [hnm]; push_cast; ring)
    rw [quantumDividedPower_one hgen.sub_inv_ne_zero, quantumBinomial_one_right
      hgen.sub_inv_ne_zero] at h1
    rw [h1, map_smul, moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he (n := n)
      (m := m + 1) (by rw [hnm]; push_cast; ring), smul_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have h2 : (q ^ D.symmetrizer i) ^ (m * (n + 1 + 1)) *
        (q ^ D.symmetrizer i) ^ (((n + 1 : ℕ) : ℤ) + m - 2 * m) =
          (q ^ D.symmetrizer i) ^ ((m + 1) * (n + 1)) := by
      rw [← zpow_natCast _ ((m + 1) * (n + 1)), ← zpow_natCast _ (m * (n + 1 + 1)),
        ← zpow_add₀ hq]
      exact congrArg (_ ^ ·) (by push_cast; ring)
    rw [← h2, show ((1 + m : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
    ring

/-- The coefficient identity behind `moduleBraidOperator_e_smul_of_e_smul_eq_zero`. -/
private theorem sum_top_scalar {t : K} (ht : t ≠ 0) {N l s m : ℕ} (hs : s ≤ N)
    (hm : m + N = l + s) :
    ∑ r ∈ Finset.range (N + 1), (if r ≤ l ∧ N ≤ r + s then
      (-1 : K) ^ l * t ^ l * ((-1) ^ r * t ^ (-(r : ℤ))) *
        (quantumBinomial t (l - r + s) (l - r) * quantumBinomial t s (N - r)) else 0) =
      (-1) ^ m * t ^ (m * (s + 1)) := by
  have key := sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add ht s s m
  rw [ite_eq_left le_rfl, Nat.sub_self, quantumBinomial_zero_right, mul_one] at key
  have hterm (a : ℕ) (ha : a ∈ Finset.range (N + 1)) :
      (if N - a ≤ l ∧ N ≤ N - a + s then
        (-1 : K) ^ l * t ^ l * ((-1) ^ (N - a) * t ^ (-((N - a : ℕ) : ℤ))) *
          (quantumBinomial t (l - (N - a) + s) (l - (N - a)) *
            quantumBinomial t s (N - (N - a))) else 0) =
        (-1) ^ (m + s) * t ^ ((m : ℤ) - s) * ((-1 : K) ^ a * t ^ ((a : ℤ) * (s + 1 - s)) *
          quantumBinomial t s a * quantumBinomial t (a + m) s) := by
    have ha : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    split_ifs with h
    · obtain ⟨b, hb⟩ : ∃ b, l = N - a + b := Nat.exists_eq_add_of_le h.1
      have hbinom : quantumBinomial t (b + s) b = quantumBinomial t (a + m) s := by
        rw [← quantumBinomial_symm t (Nat.le_add_right b s), Nat.add_sub_cancel_left]
        congr 1
        omega
      have hsign : (-1 : K) ^ l * (-1) ^ (N - a) = (-1) ^ (m + s) * (-1) ^ a := by
        rw [← pow_add, ← pow_add, show l + (N - a) = b + 2 * (N - a) by omega,
          show m + s + a = b + 2 * s by omega, pow_add, pow_add, pow_mul, pow_mul]
        simp
      have hpow : t ^ l * t ^ (-((N - a : ℕ) : ℤ)) =
          t ^ ((m : ℤ) - s) * t ^ ((a : ℤ) * (s + 1 - s)) := by
        rw [← zpow_natCast t l, ← zpow_add₀ ht, ← zpow_add₀ ht]
        exact congrArg (t ^ ·) (by push_cast [Nat.cast_sub ha]; omega)
      rw [show l - (N - a) = b by omega, Nat.sub_sub_self ha, hbinom]
      linear_combination (quantumBinomial t (a + m) s * quantumBinomial t s a) *
        (t ^ l * t ^ (-((N - a : ℕ) : ℤ)) * hsign + (-1) ^ (m + s) * (-1) ^ a * hpow)
    · rcases lt_or_ge s a with h1 | h1
      · simp [quantumBinomial_eq_zero_of_lt t h1]
      · simp [quantumBinomial_eq_zero_of_lt t (show a + m < s by omega)]
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hs)) (fun a _ ha => by
      rw [quantumBinomial_eq_zero_of_lt t (by simpa using ha), mul_zero, zero_mul]), key]
  have hsign : (-1 : K) ^ (m + s) * (-1) ^ s = (-1) ^ m := by
    rw [← pow_add, add_assoc, ← two_mul, pow_add, pow_mul]
    simp
  have hpow : t ^ ((m : ℤ) - s) * t ^ (s * (m + 1)) = t ^ (m * (s + 1)) := by
    rw [← zpow_natCast t (s * (m + 1)), ← zpow_natCast t (m * (s + 1)), ← zpow_add₀ ht]
    exact congrArg (t ^ ·) (by push_cast; ring)
  rw [← hsign, ← hpow]
  ring

include hM hgen in
/-- A term of `Tᵢ(Eⱼ) Tᵢ u`, for `Eᵢ u = 0`, on a string vector `Fᵢ^(s) w`. -/
private theorem top_term_smul {mu : X} {w : M} {N l s m r : ℕ} (hw : w ∈ weightSpace D q M mu)
    (he : e D q i • w = 0) (hsm : D.pairing mu (D.coroot i) = s + m) (hm : m + N = l + s)
    (hr : r ≤ N) (hl : r ≤ l) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (N - r) •
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (l - r) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s • w =
      (if N ≤ r + s then quantumBinomial (q ^ D.symmetrizer i) (l - r + s) (l - r) *
        quantumBinomial (q ^ D.symmetrizer i) s (N - r) else 0) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • w := by
  rw [← mul_smul (quantumDividedPower _ (f D q i) (l - r)),
    quantumDividedPower_mul_quantumDividedPower _ (quantumFactorial_ne_zero hgen _), smul_assoc,
    show l - r + s = m + (N - r) by omega]
  split_ifs with h
  · rw [smul_comm, quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq i
      (quantumFactorial_ne_zero hgen _) hw he (k := s) (by rw [hsm]; ring), smul_smul]
  · rw [quantumDividedPower_def _ (f D q i) (m + (N - r)), smul_assoc,
      pow_smul_eq_zero_of_le (by omega) (f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hw he
        (hM.exists_pow_f_smul_eq_zero rfl w))]
    simp

include hgen in
/-- For `u ∈ M_λ` with `Eᵢ u = 0` and `l = ⟨λ, hᵢ⟩`, `Eⱼ Eᵢ^(r) Fᵢ^(l) u` is `Fᵢ^(l-r) Eⱼ u` for
`r ≤ l` and `0` otherwise. -/
private theorem e_smul_dividedPower_smul_dividedPower_smul {j : ι} (hij : i ≠ j) {lam : X} {u : M}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0) {l : ℕ}
    (hl : D.pairing lam (D.coroot i) = l) (r : ℕ) :
    e D q j • quantumDividedPower (q ^ D.symmetrizer i) (e D q i) r •
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) l • u =
        if r ≤ l then quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (l - r) • e D q j • u
        else 0 := by
  split_ifs with h
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq i
        (quantumFactorial_ne_zero hgen _) hu he (k := r)
      (by rw [hl]; push_cast; ring), quantumBinomial_self, one_smul,
      Nat.add_sub_cancel, ← mul_smul, ← mul_smul,
      ((commute_e_f D q hij.symm).symm.quantumDividedPower_left _ b).eq]
  · rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc,
      smul_comm (e D q i ^ r), e_pow_smul_f_pow_smul_eq_zero i he (not_le.mp h)]
    simp

/-- `Tᵢ (Eⱼ u) = Tᵢ(Eⱼ) Tᵢ u` for `u ∈ M_λ` with `Eᵢ u = 0`. -/
private theorem moduleBraidOperator_e_smul_of_e_smul_eq_zero {j : ι} (hij : i ≠ j) {lam : X} {u : M}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0) {l : ℕ}
    (hl : D.pairing lam (D.coroot i) = l) :
    moduleBraidOperator D q M i hM hgen (e D q j • u) =
      adStringE D q i j (-D.cartan i j).toNat • moduleBraidOperator D q M i hM hgen u := by
  have hNc := D.natCast_toNat_neg_cartan hij
  set N := (-D.cartan i j).toNat
  have hw := e_smul_mem_weightSpace hu j
  obtain ⟨ws, hws, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hw
  -- `Tᵢ u = (-1)^l qᵢ^l Fᵢ^(l) u`
  have hTu := moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he (n := 0) (m := l)
    (by rw [hl]; simp)
  rw [quantumDividedPower_zero, one_smul, zero_add, mul_one] at hTu
  rw [hTu, adStringE_def, qCommString_def, Finset.sum_smul]
  simp only [smul_assoc, mul_smul, smul_comm (quantumDividedPower _ (e D q i) _) (_ : K),
    smul_comm (e D q j) (_ : K),
    e_smul_dividedPower_smul_dividedPower_smul hgen hij hu he hl]
  conv_lhs => rw [hws.eq_sum, map_finsuppSum]
  have hexp (r : ℕ) : (if r ≤ l then quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (l - r) •
      e D q j • u else 0) = ∑ s ∈ ws.support, if r ≤ l then
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (l - r) •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s • ws s else 0 := by
    split_ifs
    · conv_lhs => rw [hws.eq_sum]
      rw [Finsupp.sum, Finset.smul_sum]
    · exact Finset.sum_const_zero.symm
  simp only [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs := Finsupp.mem_support_iff.mp hs
  have hsN : s ≤ N := by
    by_contra h
    exact hs (hws.eq_zero_of_e_pow_smul_eq_zero hgen
      (e_pow_serreLength_smul_e_smul_eq_zero (quantumFactorial_ne_zero hgen _) he)
      (by rw [D.serreLength_eq_toNat_add_one hij]; omega))
  obtain ⟨m, hm⟩ := Int.le.dest (hws.le_pairing hs)
  have hmN : m + N = l + s := by
    have h := hm
    rw [D.pairing_add_nsmul_root_coroot_self, map_add, LinearMap.add_apply, hl,
      D.pairing_root_coroot] at h
    omega
  dsimp only
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen (hws.mem_weightSpace s)
    (hws.e_smul_eq_zero s) hm.symm, ← sum_top_scalar hgen.ne_zero hsN hmN, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hrl : r ≤ l
  · rw [ite_eq_left hrl, top_term_smul hM hgen (hws.mem_weightSpace s) (hws.e_smul_eq_zero s)
      hm.symm hmN hr hrl]
    simp only [smul_smul]
    congr 1
    have hexp : (r : ℤ) * (D.cartan i j + N - 1) = -r := by rw [hNc]; ring
    simp only [hrl, true_and, hexp]
    split_ifs <;> ring
  · simp [hrl]

/-- **`Tᵢ (Eⱼ m) = Tᵢ(Eⱼ) Tᵢ m`** for `j ≠ i`, where `Tᵢ(Eⱼ)` is the top raising string,
`M` is integrable along `i` and `qᵢ` is generic. -/
theorem moduleBraidOperator_e_smul_of_ne {j : ι} (hij : i ≠ j) (m : M) :
    moduleBraidOperator D q M i hM hgen (e D q j • m) =
      adStringE D q i j (-D.cartan i j).toNat • moduleBraidOperator D q M i hM hgen m := by
  suffices h : (moduleBraidOperator D q M i hM hgen).toLinearMap ∘ₗ
      DistribSMul.toLinearMap K M (e D q j) =
        DistribSMul.toLinearMap K M (adStringE D q i j (-D.cartan i j).toNat) ∘ₗ
          (moduleBraidOperator D q M i hM hgen).toLinearMap from LinearMap.congr_fun h m
  refine hM.linearMap_ext hgen fun lam u n m hu he hnm => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DistribSMul.toLinearMap_apply]
  rw [quantumDividedPower_def, smul_assoc, smul_comm (e D q j), LinearEquiv.map_smul,
    LinearEquiv.map_smul, smul_comm (adStringE D q i j _)]
  congr 1
  induction n generalizing m with
  | zero =>
    simpa using moduleBraidOperator_e_smul_of_e_smul_eq_zero hM hgen hij hu he (l := m)
      (by rw [hnm]; simp)
  | succ n ih =>
    rw [pow_succ', mul_smul, ← mul_smul (e D q j), (commute_e_f D q hij.symm).eq, mul_smul,
      moduleBraidOperator_f_smul_self, ih (m := m + 1) (by rw [hnm]; push_cast; ring),
      moduleBraidOperator_f_smul_self, neg_smul, neg_smul, smul_neg, ← mul_smul, ← mul_smul,
      (commute_simpleKInv_mul_e_adStringE_top hij (quantumFactorial_ne_zero hgen _)).eq]

end RankOne

/-! ### Lusztig's operators and the Chevalley twist -/

section ChevalleyTwist

variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- On `M_μ`, `Tᵢ` is `(-qᵢ)^⟨μ, hᵢ⟩` times the operator `Tᵢ` of the twisted module. -/
private theorem chevalleyTwist_moduleBraidOperator {mu : X} {v : M}
    (hv : v ∈ weightSpace D q M mu) :
    chevalleyTwist D q M (moduleBraidOperator D q M i hM hgen v) =
      (-q ^ D.symmetrizer i) ^ D.pairing mu (D.coroot i) •
        moduleBraidOperator D q (ChevalleyTwist D q M) i hM.chevalleyTwist hgen
          (chevalleyTwist D q M v) := by
  have hq := hgen.ne_zero
  obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hv
  rw [hus.eq_sum]
  simp only [map_finsuppSum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun n hn => ?_
  obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing (Finsupp.mem_support_iff.mp hn))
  have hu := hus.mem_weightSpace n
  have he := hus.e_smul_eq_zero n
  have hmu : D.pairing mu (D.coroot i) = (m : ℤ) - n := by
    rw [D.pairing_add_nsmul_root_coroot_self] at hm
    omega
  -- `w = Fᵢ^(n+m) uₙ` is the lowest vector of the string, hence killed by the twisted `Eᵢ`
  set w := quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (n + m) • us n with hw
  have hlow (a b : ℕ) (hab : b + a = n + m) :
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) a • chevalleyTwist D q M w =
        chevalleyTwist D q M (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) b • us n) := by
    rw [smul_chevalleyTwist, map_quantumDividedPower, chevalleyInvolution_f, hw, ← hab,
      quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq i
          (quantumFactorial_ne_zero hgen _) hu he (k := a)
        (by rw [← hm]; omega), quantumBinomial_self, one_smul]
  have hwt : chevalleyTwist D q M w ∈ weightSpace D q (ChevalleyTwist D q M)
      (-(mu + n • D.root i - (n + m) • D.root i)) := by
    rw [chevalleyTwist_mem_weightSpace_iff, neg_neg]
    exact quantumDividedPower_f_smul_mem_weightSpace hu i (n + m) _
  have hew : e D q i • chevalleyTwist D q M w = 0 := by
    rw [smul_chevalleyTwist, chevalleyInvolution_e, hw, ← mul_smul,
      mul_quantumDividedPower_self _ (quantumFactorial_ne_zero hgen _), smul_assoc,
      quantumDividedPower_def, smul_assoc, pow_smul_eq_zero_of_le (by omega)
        (f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hu he (hM.exists_pow_f_smul_eq_zero rfl _))]
    simp
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hm.symm, ← hlow m n rfl,
    moduleBraidOperator_quantumDividedPower_f_smul _ hgen hwt hew (n := m) (m := n)
      (by rw [map_neg, LinearMap.neg_apply, D.pairing_sub_nsmul_root_coroot_self, ← hm]
          push_cast; ring), hlow n m (Nat.add_comm m n), LinearEquiv.map_smul, smul_smul, hmu]
  congr 1
  have hs : (-1 : K) ^ ((m : ℤ) - n) * (-1) ^ n = (-1) ^ m := by
    rw [← zpow_natCast, ← zpow_add₀ (by simp), sub_add_cancel, zpow_natCast]
  have hp : (q ^ D.symmetrizer i) ^ ((m : ℤ) - n) * (q ^ D.symmetrizer i) ^ (n * (m + 1)) =
      (q ^ D.symmetrizer i) ^ (m * (n + 1)) := by
    rw [← zpow_natCast _ (n * (m + 1)), ← zpow_natCast _ (m * (n + 1)), ← zpow_add₀ hq]
    exact congrArg (_ ^ ·) (by push_cast; ring)
  rw [neg_eq_neg_one_mul (q ^ D.symmetrizer i), mul_zpow, ← hs, ← hp]
  ring

/-- **`Tᵢ (Fⱼ m) = Tᵢ(Fⱼ) Tᵢ m`** for `j ≠ i`, where `Tᵢ(Fⱼ)` is `(-qᵢ)^(-aᵢⱼ)` times the top
lowering string, `M` is integrable along `i` and `qᵢ` is generic. -/
theorem moduleBraidOperator_f_smul_of_ne {j : ι} (hij : i ≠ j) (m : M) :
    moduleBraidOperator D q M i hM hgen (f D q j • m) =
      ((-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat •
        adStringF D q i j (-D.cartan i j).toNat) • moduleBraidOperator D q M i hM hgen m := by
  suffices h : (moduleBraidOperator D q M i hM hgen).toLinearMap ∘ₗ
      DistribSMul.toLinearMap K M (f D q j) =
        DistribSMul.toLinearMap K M ((-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat •
          adStringF D q i j (-D.cartan i j).toNat) ∘ₗ
          (moduleBraidOperator D q M i hM hgen).toLinearMap from LinearMap.congr_fun h m
  refine hM.linearMap_ext hgen fun lam u n m hu _ _ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DistribSMul.toLinearMap_apply]
  have hv := quantumDividedPower_f_smul_mem_weightSpace hu i n (q ^ D.symmetrizer i)
  generalize quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u = v at hv ⊢
  apply (chevalleyTwist D q M).injective
  have hf : chevalleyTwist D q M (f D q j • v) = e D q j • chevalleyTwist D q M v := by
    rw [smul_chevalleyTwist, chevalleyInvolution_e]
  have hy (w : M) : chevalleyTwist D q M (adStringF D q i j (-D.cartan i j).toNat • w) =
      adStringE D q i j (-D.cartan i j).toNat • chevalleyTwist D q M w := by
    rw [smul_chevalleyTwist, chevalleyInvolution_adStringE]
  have hc : (-q ^ D.symmetrizer i) ^ D.pairing (lam - n • D.root i - D.root j) (D.coroot i) =
      (-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat *
        (-q ^ D.symmetrizer i) ^ D.pairing (lam - n • D.root i) (D.coroot i) := by
    rw [← zpow_natCast _ (-D.cartan i j).toNat, ← zpow_add₀ (neg_ne_zero.mpr hgen.ne_zero),
      D.natCast_toNat_neg_cartan hij, map_sub D.pairing _ (D.root j), LinearMap.sub_apply,
      D.pairing_root_coroot]
    congr 1
    ring
  rw [chevalleyTwist_moduleBraidOperator hM hgen (f_smul_mem_weightSpace hv j), hf,
    moduleBraidOperator_e_smul_of_ne _ hgen hij, hc]
  rw [smul_assoc, LinearEquiv.map_smul, hy, chevalleyTwist_moduleBraidOperator hM hgen hv,
    smul_comm (adStringE D q i j _) (_ : K), smul_smul]

end ChevalleyTwist

/-! ### The intertwining property -/

/-- **`Tᵢ` intertwines the braid automorphism**: `Tᵢ (u • m) = Tᵢ(u) • Tᵢ m` for every `u ∈ U` and
every `m` in a module integrable along `i`, where all `qⱼ` are generic and `Tᵢ(u)` is
`braidOperator hgen i u`. -/
theorem moduleBraidOperator_smul (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hM : IsIntegrableAlong D q M {i}) (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    moduleBraidOperator D q M i hM (hgen i) (u • m) =
      braidOperator hgen i u • moduleBraidOperator D q M i hM (hgen i) m := by
  induction u using QuantizedEnvelopingAlgebra.induction generalizing m with
  | algebraMap' c => simp [algebraMap_smul]
  | e j =>
    rcases eq_or_ne i j with rfl | hij
    · rw [moduleBraidOperator_e_smul_self, braidOperator_e_self]
    · rw [moduleBraidOperator_e_smul_of_ne hM (hgen i) hij, braidOperator_e_of_ne hgen hij]
  | f j =>
    rcases eq_or_ne i j with rfl | hij
    · rw [moduleBraidOperator_f_smul_self, braidOperator_f_self]
    · rw [moduleBraidOperator_f_smul_of_ne hM (hgen i) hij, braidOperator_f_of_ne hgen hij]
  | k y => rw [moduleBraidOperator_k_smul, braidOperator_k]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]

/-- `Tᵢ⁻¹ (u • m) = Tᵢ⁻¹(u) • Tᵢ⁻¹ m` for every `u ∈ U` and every `m` in a module integrable along
`i`, for all `qⱼ` generic. -/
theorem moduleBraidOperator_symm_smul
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hM : IsIntegrableAlong D q M {i}) (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    (moduleBraidOperator D q M i hM (hgen i)).symm (u • m) =
      (braidOperator hgen i).symm u • (moduleBraidOperator D q M i hM (hgen i)).symm m := by
  rw [LinearEquiv.symm_apply_eq, moduleBraidOperator_smul, AlgEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end TauCeti.QuantizedEnvelopingAlgebra
