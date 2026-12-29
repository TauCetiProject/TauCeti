/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BraidOperator.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
import TauCeti.Algebra.GroupWithZero.Power
import TauCeti.Algebra.Ring.Parity
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.WordGenerator
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic
import TauCeti.QuantumGroups.QuantumInteger.Semilinear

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
* `TauCeti.QuantizedEnvelopingAlgebra.chevalleyTwist_moduleBraidOperator`: for `M` integrable along
  `i` and `qᵢ` generic, `Tᵢ` on `M_μ` is `(-qᵢ)^⟨μ, hᵢ⟩` times `Tᵢ` on the Chevalley twist of `M`.
* `TauCeti.QuantizedEnvelopingAlgebra.list_prod_map_moduleBraidOperator_smul`: a word in the
  operators `Tᵢ` on `M` intertwines the same word in the automorphisms `Tᵢ` of `U`.
* `TauCeti.QuantizedEnvelopingAlgebra.isIntegrableAlong_of_list_prod_map_braidOperator_eq`: if the
  word on `U` sends `Eᵢ` to `E_y`, and `M` is integrable along `i`, then also along `y`.
* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_list_prod_map`: `T_y w = w Tᵢ` on `M`, for
  a word `w` whose automorphism of `U` sends `Eᵢ` to `E_y`.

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

/-- To prove `Tᵢ (x m) = y Tᵢ m` for all `m ∈ M`, it is enough to treat the vectors `m = Fᵢ^(n) u`
of the strings along `i`. -/
private theorem moduleBraidOperator_smul_eq_of_forall_string {x y : QuantizedEnvelopingAlgebra D q}
    (H : ∀ (lam : X) (u : M) (n m : ℕ), u ∈ weightSpace D q M lam → e D q i • u = 0 →
      D.pairing lam (D.coroot i) = n + m →
        moduleBraidOperator D q M i hM hgen
            (x • quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
          y • moduleBraidOperator D q M i hM hgen
            (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u)) (m : M) :
    moduleBraidOperator D q M i hM hgen (x • m) = y • moduleBraidOperator D q M i hM hgen m :=
  LinearMap.congr_fun (hM.linearMap_ext hgen
    (g := (moduleBraidOperator D q M i hM hgen).toLinearMap ∘ₗ DistribSMul.toLinearMap K M x)
    (h := DistribSMul.toLinearMap K M y ∘ₗ (moduleBraidOperator D q M i hM hgen).toLinearMap) H) m

/-- `Tᵢ (K_y m) = K_(sᵢy) Tᵢ m`, for `M` integrable along `i` and `qᵢ` generic. -/
@[simp]
theorem moduleBraidOperator_k_smul (y : Y) (m : M) :
    moduleBraidOperator D q M i hM hgen (k D q y • m) =
      k D q (D.coreflection i y) • moduleBraidOperator D q M i hM hgen m := by
  refine moduleBraidOperator_smul_eq_of_forall_string hM hgen (fun lam u n m hu _ _ => ?_) m
  have hv := quantumDividedPower_f_smul_mem_weightSpace hu i n (q ^ D.symmetrizer i)
  rw [mem_weightSpace.mp hv, map_smul,
    mem_weightSpace.mp (moduleBraidOperator_mem_weightSpace hM hgen hv),
    D.pairing_reflection_coreflection]

/-- `Tᵢ (Fᵢ m) = -Kᵢ⁻¹Eᵢ Tᵢ m`, for `M` integrable along `i` and `qᵢ` generic. -/
@[simp]
theorem moduleBraidOperator_f_smul_self (m : M) :
    moduleBraidOperator D q M i hM hgen (f D q i • m) =
      -(simpleKInv D q i * e D q i) • moduleBraidOperator D q M i hM hgen m := by
  refine moduleBraidOperator_smul_eq_of_forall_string hM hgen (fun lam u n m hu he hnm => ?_) m
  -- `Fᵢ Fᵢ^(n) = [n + 1] Fᵢ^(n + 1)`
  rw [← mul_smul, mul_quantumDividedPower_self _ (quantumFactorial_ne_zero hgen _), smul_assoc,
    map_smul, moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hnm, neg_smul, mul_smul]
  rcases m with _ | m
  · have h0 := quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
      (hM.exists_pow_f_smul_eq_zero rfl u) (n := n + 1) (by omega) (q ^ D.symmetrizer i)
    simp [h0, he]
  · -- `T Fᵢ^(n + 1) u`, `Eᵢ Fᵢ^(m + 1) u` and `Kᵢ⁻¹ Fᵢ^(m) u` are multiples of `Fᵢ^(m) u`.
    have hT := moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he (n := n + 1) (m := m)
      (by rw [hnm]; push_cast; ring)
    have hE := e_smul_quantumDividedPower_f_succ_smul_of_e_smul_eq_zero i hu he
      (quantumFactorial_ne_zero hgen (m + 1))
    have hK := simpleKInv_smul_of_mem_weightSpace
      (quantumDividedPower_f_smul_mem_weightSpace hu i m (q ^ D.symmetrizer i)) i
    rw [show D.pairing lam (D.coroot i) - m = (n : ℤ) + 1 by rw [hnm]; push_cast; ring] at hE
    rw [D.pairing_sub_nsmul_root_coroot_self, hnm,
      show -((n : ℤ) + (m + 1 : ℕ) - 2 * m) = (m : ℤ) - (n + 1 : ℕ) by push_cast; ring] at hK
    -- Collect the scalars.
    simp only [hT, hE, hK, smul_comm (e D q i) (_ : K), smul_comm (simpleKInv D q i) (_ : K),
      smul_smul (M := K), ← neg_smul]
    congr 1
    rw [← zpow_sub_mul_pow_mul_add_one hgen.ne_zero m (n + 1)]
    ring

/-- `Tᵢ (Eᵢ m) = -FᵢKᵢ Tᵢ m`, for `M` integrable along `i` and `qᵢ` generic. -/
@[simp]
theorem moduleBraidOperator_e_smul_self (m : M) :
    moduleBraidOperator D q M i hM hgen (e D q i • m) =
      -(f D q i * simpleK D q i) • moduleBraidOperator D q M i hM hgen m := by
  refine moduleBraidOperator_smul_eq_of_forall_string hM hgen (fun lam u n m hu he hnm => ?_) m
  -- `Kᵢ Fᵢ^(m) u` is a multiple of `Fᵢ^(m) u`, and `Fᵢ Fᵢ^(m) = [m + 1] Fᵢ^(m + 1)`.
  have hK := simpleK_smul_of_mem_weightSpace
    (quantumDividedPower_f_smul_mem_weightSpace hu i m (q ^ D.symmetrizer i)) i
  have hF : f D q i • quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u =
      quantumInteger (q ^ D.symmetrizer i) (m + 1) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (m + 1) • u := by
    rw [← mul_smul, mul_quantumDividedPower_self _ (quantumFactorial_ne_zero hgen _), smul_assoc]
  rw [D.pairing_sub_nsmul_root_coroot_self, hnm] at hK
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hnm, neg_smul, mul_smul]
  simp only [hK, hF, smul_comm (simpleK D q i) (_ : K), smul_comm (f D q i) (_ : K)]
  rcases n with _ | n
  · have h0 := quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
      (hM.exists_pow_f_smul_eq_zero rfl u) (n := m + 1) (by omega) (q ^ D.symmetrizer i)
    simp [h0, he]
  · -- `Eᵢ Fᵢ^(n + 1) u` is a multiple of `Fᵢ^(n) u`, and `T Fᵢ^(n) u` of `Fᵢ^(m + 1) u`.
    have hT := moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he (n := n) (m := m + 1)
      (by rw [hnm]; push_cast; ring)
    have hE := e_smul_quantumDividedPower_f_succ_smul_of_e_smul_eq_zero i hu he
      (quantumFactorial_ne_zero hgen (n + 1))
    rw [show D.pairing lam (D.coroot i) - n = (m : ℤ) + 1 by rw [hnm]; push_cast; ring] at hE
    -- Collect the scalars.
    simp only [hE, map_smul, hT, smul_smul (M := K), ← neg_smul]
    congr 1
    rw [mul_comm (m + 1) (n + 1), ← zpow_sub_mul_pow_mul_add_one hgen.ne_zero (n + 1) m,
      show ((n + 1 : ℕ) : ℤ) + m - 2 * m = (n + 1 : ℕ) - m by ring]
    ring

/-- The coefficient identity behind `moduleBraidOperator_e_smul_of_e_smul_eq_zero`. -/
private theorem sum_top_scalar {t : K} (ht : t ≠ 0) {N l s m : ℕ} (hs : s ≤ N)
    (hm : m + N = l + s) :
    ∑ r ∈ Finset.range (N + 1), (if r ≤ l then
      (-1 : K) ^ l * t ^ l * ((-1) ^ r * t ^ (-(r : ℤ))) *
        (quantumBinomial t (l - r + s) (l - r) * quantumBinomial t s (N - r)) else 0) =
      (-1) ^ m * t ^ (m * (s + 1)) := by
  have key := sum_neg_one_pow_mul_zpow_mul_quantumBinomial_mul_quantumBinomial_add ht s s m
  rw [ite_eq_left le_rfl, Nat.sub_self, quantumBinomial_zero_right, mul_one] at key
  have hterm (a : ℕ) (ha : a ∈ Finset.range (N + 1)) :
      (if N - a ≤ l then
        (-1 : K) ^ l * t ^ l * ((-1) ^ (N - a) * t ^ (-((N - a : ℕ) : ℤ))) *
          (quantumBinomial t (l - (N - a) + s) (l - (N - a)) *
            quantumBinomial t s (N - (N - a))) else 0) =
        (-1) ^ (m + s) * t ^ ((m : ℤ) - s) * ((-1 : K) ^ a * t ^ ((a : ℤ) * (s + 1 - s)) *
          quantumBinomial t s a * quantumBinomial t (a + m) s) := by
    have ha : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    split_ifs with h
    · obtain ⟨b, hb⟩ : ∃ b, l = N - a + b := Nat.exists_eq_add_of_le h
      have hbinom : quantumBinomial t (b + s) b = quantumBinomial t (a + m) s := by
        rw [← quantumBinomial_symm t (Nat.le_add_right b s), Nat.add_sub_cancel_left]
        congr 1
        omega
      have hsign : (-1 : K) ^ l * (-1) ^ (N - a) = (-1) ^ (m + s) * (-1) ^ a := by
        rw [← pow_add, ← pow_add, show l + (N - a) = b + 2 * (N - a) by omega,
          show m + s + a = b + 2 * s by omega, neg_one_pow_add_two_mul,
          neg_one_pow_add_two_mul]
      have hpow : t ^ l * t ^ (-((N - a : ℕ) : ℤ)) =
          t ^ ((m : ℤ) - s) * t ^ ((a : ℤ) * (s + 1 - s)) := by
        rw [← zpow_natCast t l, ← zpow_add₀ ht, ← zpow_add₀ ht]
        exact congrArg (t ^ ·) (by push_cast [Nat.cast_sub ha]; omega)
      rw [show l - (N - a) = b by omega, Nat.sub_sub_self ha, hbinom]
      linear_combination (quantumBinomial t (a + m) s * quantumBinomial t s a) *
        (t ^ l * t ^ (-((N - a : ℕ) : ℤ)) * hsign + (-1) ^ (m + s) * (-1) ^ a * hpow)
    · rw [quantumBinomial_eq_zero_of_lt t (show a + m < s by omega), mul_zero, mul_zero]
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hs)) (fun a _ ha => by
      rw [quantumBinomial_eq_zero_of_lt t (by simpa using ha), mul_zero, zero_mul]), key]
  have hsign : (-1 : K) ^ (m + s) * (-1) ^ s = (-1) ^ m := by
    simpa only [add_comm s m] using neg_one_pow_add_mul_neg_one_pow (α := K) s m
  rw [← hsign, ← zpow_sub_mul_pow_mul_add_one ht m s]
  ring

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
  · have hE := quantumDividedPower_e_sub_smul_quantumDividedPower_f_smul i hu he hl
      (quantumFactorial_ne_zero hgen _) (Nat.sub_le l r)
    rw [Nat.sub_sub_self h] at hE
    rw [hE, ← mul_smul, ← mul_smul,
      ((commute_e_f D q hij.symm).symm.quantumDividedPower_left _ (l - r)).eq]
  · rw [quantumDividedPower_e_smul_quantumDividedPower_f_smul_eq_zero i he (not_le.mp h), smul_zero]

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
  rw [hws.eq_sum, map_finsuppSum]
  simp only [Finsupp.sum, Finset.smul_sum, Finset.ite_sum_zero]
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
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen (hws.mem_weightSpace s)
    (hws.e_smul_eq_zero s) hm.symm, ← sum_top_scalar hgen.ne_zero hsN hmN, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hrl : r ≤ l
  · rw [ite_eq_left hrl, ite_eq_left hrl,
      quantumDividedPower_e_smul_quantumDividedPower_f_smul_quantumDividedPower_f_smul i (n := m)
        (k := s) (quantumFactorial_ne_zero hgen _) (hws.mem_weightSpace s) (hws.e_smul_eq_zero s)
        (by rw [← hm, add_comm]) (by omega)]
    simp only [smul_smul (M := K)]
    congr 1
    rw [show (r : ℤ) * (D.cartan i j + N - 1) = -r by rw [hNc]; ring]
    ring
  · simp [hrl]

/-- **`Tᵢ (Eⱼ m) = Tᵢ(Eⱼ) Tᵢ m`** for `j ≠ i`, where `Tᵢ(Eⱼ)` is the top raising string,
`M` is integrable along `i` and `qᵢ` is generic. -/
theorem moduleBraidOperator_e_smul_of_ne {j : ι} (hij : i ≠ j) (m : M) :
    moduleBraidOperator D q M i hM hgen (e D q j • m) =
      adStringE D q i j (-D.cartan i j).toNat • moduleBraidOperator D q M i hM hgen m := by
  refine moduleBraidOperator_smul_eq_of_forall_string hM hgen (fun lam u n m hu he hnm => ?_) m
  have hF := (moduleBraidOperator D q M i hM hgen).toLinearMap.map_quantumDividedPower_smul
    (moduleBraidOperator_f_smul_self hM hgen) (q ^ D.symmetrizer i) n
  simp only [LinearEquiv.coe_toLinearMap, RingHom.id_apply] at hF
  -- `Fᵢ^(n)` commutes with `Eⱼ`, and its image `(-Kᵢ⁻¹Eᵢ)^(n)` with the top string
  rw [← mul_smul, ← ((commute_e_f D q hij.symm).symm.quantumDividedPower_left _ n).eq, mul_smul, hF,
    moduleBraidOperator_e_smul_of_e_smul_eq_zero hM hgen hij hu he (l := n + m)
      (by rw [hnm, Nat.cast_add]), hF, ← mul_smul, ← mul_smul,
    ((commute_simpleKInv_mul_e_adStringE_top hij
      (quantumFactorial_ne_zero hgen _)).neg_left.quantumDividedPower_left _ n).eq]

end RankOne

/-! ### Lusztig's operators and the Chevalley twist -/

section ChevalleyTwist

variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **Lusztig's operator on the Chevalley twist**: for `M` integrable along `i` and `qᵢ` generic,
the operator `Tᵢ` of `M` is on `M_μ` equal to `(-qᵢ)^⟨μ, hᵢ⟩` times the operator `Tᵢ` of the
Chevalley twist of `M`. -/
theorem chevalleyTwist_moduleBraidOperator {mu : X} {v : M}
    (hv : v ∈ weightSpace D q M mu) :
    chevalleyTwist D q M (moduleBraidOperator D q M i hM hgen v) =
      (-q ^ D.symmetrizer i) ^ D.pairing mu (D.coroot i) •
        moduleBraidOperator D q (ChevalleyTwist D q M) i hM.chevalleyTwist hgen
          (chevalleyTwist D q M v) := by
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
    have hE := quantumDividedPower_e_sub_smul_quantumDividedPower_f_smul i hu he (p := n + m)
      (by rw [← hm, Nat.cast_add]) (quantumFactorial_ne_zero hgen _) (n := b) (by omega)
    rw [show n + m - b = a by omega] at hE
    rw [smul_chevalleyTwist, map_quantumDividedPower, chevalleyInvolution_f, hw, hE]
  have hwt : chevalleyTwist D q M w ∈ weightSpace D q (ChevalleyTwist D q M)
      (-(mu + n • D.root i - (n + m) • D.root i)) := by
    rw [chevalleyTwist_mem_weightSpace_iff, neg_neg]
    exact quantumDividedPower_f_smul_mem_weightSpace hu i (n + m) _
  have hew : e D q i • chevalleyTwist D q M w = 0 := by
    rw [smul_chevalleyTwist, chevalleyInvolution_e, hw, ← mul_smul,
      mul_quantumDividedPower_self _ (quantumFactorial_ne_zero hgen _), smul_assoc,
      quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
        (hM.exists_pow_f_smul_eq_zero rfl _) (by omega), smul_zero, map_zero]
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hm.symm, ← hlow m n rfl,
    moduleBraidOperator_quantumDividedPower_f_smul _ hgen hwt hew (n := m) (m := n)
      (by rw [map_neg, LinearMap.neg_apply, D.pairing_sub_nsmul_root_coroot_self, ← hm]
          push_cast; ring), hlow n m (Nat.add_comm m n), LinearEquiv.map_smul, smul_smul, hmu]
  congr 1
  have hs : (-1 : K) ^ ((m : ℤ) - n) * (-1) ^ n = (-1) ^ m := by
    rw [← zpow_natCast, ← zpow_add₀ (by simp), sub_add_cancel, zpow_natCast]
  rw [neg_eq_neg_one_mul (q ^ D.symmetrizer i), mul_zpow, ← hs,
    ← zpow_sub_mul_pow_mul_add_one hgen.ne_zero m n]
  ring

/-- **`Tᵢ (Fⱼ m) = Tᵢ(Fⱼ) Tᵢ m`** for `j ≠ i`, where `Tᵢ(Fⱼ)` is `(-qᵢ)^(-aᵢⱼ)` times the top
lowering string, `M` is integrable along `i` and `qᵢ` is generic. -/
theorem moduleBraidOperator_f_smul_of_ne {j : ι} (hij : i ≠ j) (m : M) :
    moduleBraidOperator D q M i hM hgen (f D q j • m) =
      ((-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat •
        adStringF D q i j (-D.cartan i j).toNat) • moduleBraidOperator D q M i hM hgen m := by
  refine moduleBraidOperator_smul_eq_of_forall_string hM hgen (fun lam u n m hu _ _ => ?_) m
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

/-! ### Words in Lusztig's operators -/

section Word

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {T : ι → M ≃ₗ[K] M} {w : List ι}
  (hT : ∀ i ∈ w, ∃ hM : IsIntegrableAlong D q M {i}, T i = moduleBraidOperator D q M i hM (hgen i))

include hT

/-- A word in Lusztig's operators on `M` intertwines with the same word in the braid automorphisms
of `U`, for every `qₖ` generic and `M` integrable along the letters of the word. -/
theorem list_prod_map_moduleBraidOperator_smul (u : QuantizedEnvelopingAlgebra D q) (m : M) :
    (w.map T).prod (u • m) = (w.map (braidOperator hgen)).prod u • (w.map T).prod m := by
  induction w with
  | nil => simp
  | cons i w ih =>
    obtain ⟨hM, hi⟩ := hT i List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, AlgEquiv.mul_apply]
    rw [ih fun k hk => hT k (List.mem_cons_of_mem i hk), hi, moduleBraidOperator_smul]

/-- If a word `w` in the braid automorphisms of `U` sends `Eᵢ` to `E_y`, and `M` is integrable along
`i` and the letters of `w`, then `M` is integrable along `y`, for every `qₖ` generic. -/
theorem isIntegrableAlong_of_list_prod_map_braidOperator_eq {y : ι}
    (hi : IsIntegrableAlong D q M {i})
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y) :
    IsIntegrableAlong D q M {y} := by
  have hpow {a b : QuantizedEnvelopingAlgebra D q}
      (hab : (w.map (braidOperator hgen)).prod a = b) (n : ℕ) (m : M) :
      b ^ n • (w.map T).prod m = (w.map T).prod (a ^ n • m) := by
    rw [list_prod_map_moduleBraidOperator_smul hgen hT, map_pow, hab]
  refine .mk hi.isTypeOneWeightModule (fun j hj m => ?_) fun j hj m => ?_
  all_goals
    rw [Set.mem_singleton_iff.mp hj]
    obtain ⟨m, rfl⟩ := (w.map T).prod.surjective m
  · obtain ⟨n, hn⟩ := hi.exists_pow_e_smul_eq_zero rfl m
    exact ⟨n, by rw [hpow he, hn, map_zero]⟩
  · obtain ⟨n, hn⟩ := hi.exists_pow_f_smul_eq_zero rfl m
    exact ⟨n, by rw [hpow (list_prod_map_braidOperator_f_eq_of_e_eq hgen he), hn, map_zero]⟩

/-- **Conjugation of Lusztig's operators.** If a word `w` in the braid automorphisms of `U` sends
`Eᵢ` to `E_y`, then `T_y w = w Tᵢ` on `M`, for every `qₖ` generic and `M` integrable along `i` and
the letters of `w`. -/
theorem moduleBraidOperator_list_prod_map {y : ι} (hi : IsIntegrableAlong D q M {i})
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y) (m : M) :
    moduleBraidOperator D q M y
        (isIntegrableAlong_of_list_prod_map_braidOperator_eq hgen hT hi he) (hgen y)
        ((w.map T).prod m) =
      (w.map T).prod (moduleBraidOperator D q M i hi (hgen i) m) := by
  have h := list_prod_map_moduleBraidOperator_smul hgen hT
  have hf := list_prod_map_braidOperator_f_eq_of_e_eq hgen he
  exact moduleBraidOperator_apply_of_intertwines hi _ (hgen i)
    (Θ := ((w.map T).prod).toLinearMap)
    (fun m => by rw [LinearEquiv.coe_toLinearMap, h, he])
    (fun m => by rw [LinearEquiv.coe_toLinearMap, h, hf])
    (symmetrizer_eq_of_list_prod_map_braidOperator_e_eq hgen he) m

end Word

end TauCeti.QuantizedEnvelopingAlgebra
