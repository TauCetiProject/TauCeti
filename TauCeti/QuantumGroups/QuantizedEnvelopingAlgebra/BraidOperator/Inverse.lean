/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidImage

/-!
# Strings in the braid images of the root generators

For `j ≠ i` and `n = -aᵢⱼ`, Lusztig's inverse braid operator sends `Eⱼ` and `Fⱼ` to
`qᵢ⁻¹`-strings of `Eᵢ` with `Eⱼ` and of `Fᵢ` with `Fⱼ`. This file evaluates the braid images of
these strings: the string of `Tᵢ(Fᵢ) = -Kᵢ⁻¹Eᵢ` with `Tᵢ(Fⱼ)` is `Fⱼ`, and the string of
`Tᵢ(Eᵢ) = -FᵢKᵢ` with `Tᵢ(Eⱼ)` is `(-qᵢ)ⁿ Eⱼ`. These identities say that `Tᵢ` undoes its
candidate inverse on the generators.

## Main results

* `adStringF_succ_mul_e_sub`: the commutator of a lowering string `yᵣ₊₁` with `Eᵢ`.
* `qCommString_normalizedE_adStringF`, `qCommString_normalizedF_adStringE`: the strings of
  `Kᵢ⁻¹Eᵢ` with the top lowering string, and of `FᵢKᵢ` with the top raising string.
* `qCommString_braidImage_f`, `qCommString_braidImage_e`: the braid images of the strings.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §37.1.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

/-- Raising a lowering string: `yᵣ₊₁ Eᵢ - Eᵢ yᵣ₊₁ = -[-aᵢⱼ - r]ᵢ yᵣ Kᵢ` for `i ≠ j`. -/
theorem adStringF_succ_mul_e_sub {i j : ι} (hij : i ≠ j) (r : ℕ)
    (hr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0) :
    adStringF D q i j (r + 1) * e D q i - e D q i * adStringF D q i j (r + 1) =
      -quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r) •
        (adStringF D q i j r * simpleK D q i) := by
  simpa [simpleKInv_def, simpleK_def] using
    congrArg (chevalleyInvolution D q) (adStringE_succ_mul_f_sub hij r hr)

/-- `Kᵢ⁻¹Eᵢ yᵣ₊₁ = qᵢ^(aᵢⱼ + 2r + 2) yᵣ₊₁ Kᵢ⁻¹Eᵢ + [-aᵢⱼ - r]ᵢ qᵢ^(aᵢⱼ + 2r) yᵣ` for `i ≠ j`. -/
theorem normalizedE_mul_adStringF_succ {i j : ι} (hij : i ≠ j) (r : ℕ)
    (hr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0) :
    normalizedE D q i * adStringF D q i j (r + 1) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * ((r : ℤ) + 1)) •
          (adStringF D q i j (r + 1) * normalizedE D q i) +
        (quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r) *
          (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r)) • adStringF D q i j r := by
  have h := congrArg (simpleKInv D q i * ·) (adStringF_succ_mul_e_sub hij r hr)
  have hK1 := simpleKInv_mul_adStringF (D := D) (q := q) i j (r + 1)
  have hK0 := simpleKInv_mul_adStringF (D := D) (q := q) i j r
  simp only [mul_sub, mul_smul_comm, ← mul_assoc, hK1, hK0, smul_mul_assoc] at h
  simp only [mul_assoc, simpleKInv_mul_simpleK, mul_one] at h
  rw [normalizedE_def, mul_assoc]
  push_cast at h ⊢
  linear_combination (norm := module) -h

/-- The `Kᵢ⁻¹Eᵢ`-string in the parameter `qᵢ⁻¹` lowers the top lowering string `yₙ`, `n = -aᵢⱼ`:
its `r`-th term is `qᵢ^(r(n - r - 1)) yₙ₋ᵣ`. -/
theorem qCommString_normalizedE_adStringF {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) {r : ℕ}
    (hr : r ≤ (-D.cartan i j).toNat) :
    qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (normalizedE D q i)
        (adStringF D q i j (-D.cartan i j).toNat) r =
      (q ^ D.symmetrizer i) ^ ((r : ℤ) * ((-D.cartan i j).toNat - r - 1)) •
        adStringF D q i j ((-D.cartan i j).toNat - r) := by
  set n := (-D.cartan i j).toNat with hn_def
  have hn : (n : ℤ) = -D.cartan i j := D.natCast_toNat_neg_cartan hij
  rw [D.serreLength_eq_toNat_add_one hij] at hfac
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero _) hfac
  induction r with
  | zero => simp
  | succ r ih =>
    have hrn : r < n := hr
    have hfr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0 :=
      quantumFactorial_ne_zero_of_le (by omega) hfac
    obtain ⟨s, hs⟩ : ∃ s, n - r = s + 1 := ⟨n - r - 1, by omega⟩
    have hfs : quantumFactorial (q ^ D.symmetrizer i) (s + 1) ≠ 0 :=
      quantumFactorial_ne_zero_of_le (by omega) hfac
    have hstep := mul_qCommString_sub (q := (q ^ D.symmetrizer i)⁻¹) (a := D.cartan i j)
      (normalizedE D q i) (adStringF D q i j n) (r := r) (by rwa [quantumFactorial_inv])
    rw [ih hrn.le, hs, mul_smul_comm, smul_mul_assoc, normalizedE_mul_adStringF_succ hij s hfs,
      quantumInteger_inv] at hstep
    have hr1 : quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) ≠ 0 :=
      quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfr
    have hsr : n - (r + 1) = s := by omega
    rw [hsr]
    refine smul_right_injective _ hr1 ?_
    simp only
    rw [← hstep]
    have hs' : (s : ℤ) = n - r - 1 := by omega
    have e1 : (q ^ D.symmetrizer i)⁻¹ ^ (D.cartan i j + 2 * r) =
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * ((s : ℤ) + 1)) := by
      rw [inv_zpow', hs']; congr 1; omega
    have e2 : -D.cartan i j - s = (r : ℤ) + 1 := by omega
    have e3 : (q ^ D.symmetrizer i) ^ ((r : ℤ) * (n - r - 1)) *
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) =
          (q ^ D.symmetrizer i) ^ (((r + 1 : ℕ) : ℤ) * (n - (r + 1 : ℕ) - 1)) := by
      rw [← zpow_add₀ hq]; congr 1; push_cast; rw [hs']; linear_combination hn
    have e4 : (q ^ D.symmetrizer i) ^ ((r : ℤ) * (n - r - 1)) *
        (quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) *
          (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s)) =
        quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) *
          (q ^ D.symmetrizer i) ^ (((r + 1 : ℕ) : ℤ) * (n - (r + 1 : ℕ) - 1)) := by
      rw [← e3]; ring
    rw [e1, e2]
    linear_combination (norm := module) e4 • adStringF D q i j s

/-- The `FᵢKᵢ`-string in the parameter `qᵢ⁻¹` lowers the top raising string `xₙ`, `n = -aᵢⱼ`, to
`qᵢⁿ Eⱼ`. -/
theorem qCommString_normalizedF_adStringE {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (normalizedF D q i)
        (adStringE D q i j (-D.cartan i j).toNat) (-D.cartan i j).toNat =
      (q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat • e D q j := by
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac
  have h := congrArg (chevalleyInvolution D q) (qCommString_normalizedE_adStringF hij hfac le_rfl)
  have hN : chevalleyInvolution D q (normalizedE D q i) =
      (q ^ D.symmetrizer i) ^ (-2 : ℤ) • normalizedF D q i := by
    rw [normalizedE_def, map_mul, simpleKInv_def, chevalleyInvolution_k, chevalleyInvolution_e,
      neg_neg, ← simpleK_def, simpleK_mul_f, D.cartan_apply_self, normalizedF_def]
  rw [map_qCommString, hN, chevalleyInvolution_adStringF, ← one_smul K (adStringE D q i j _),
    qCommString_smul, Nat.sub_self, map_smul, chevalleyInvolution_adStringF, adStringE_zero,
    mul_one] at h
  have hc : ((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ (-D.cartan i j).toNat ≠ 0 := by
    simp [hq]
  rw [← inv_smul_smul₀ hc (qCommString _ _ _ _ _), h, smul_smul]
  congr 1
  set qi := q ^ D.symmetrizer i
  set n := (-D.cartan i j).toNat
  rw [← zpow_natCast (qi ^ (-2 : ℤ)), ← zpow_mul, ← zpow_neg, ← zpow_natCast qi n,
    ← zpow_add₀ hq]
  congr 1; ring

/-- `Tᵢ` sends the string of `Fᵢ` with `Fⱼ` defining `Tᵢ⁻¹(Fⱼ)` back to `Fⱼ`:
`∑_(r ≤ n) (-1)^r qᵢ^r Tᵢ(Fᵢ)^(n-r) Tᵢ(Fⱼ) Tᵢ(Fᵢ)^(r) = Fⱼ` with `n = -aᵢⱼ`. -/
theorem qCommString_braidImage_f {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (braidImage D q i (.f i))
        (braidImage D q i (.f j)) (-D.cartan i j).toNat = f D q j := by
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac
  rw [braidImage_f_self, braidImage_f_of_ne D q hij, ← normalizedE_def, ← neg_one_smul K,
    qCommString_smul, qCommString_normalizedE_adStringF hij hfac le_rfl, Nat.sub_self,
    adStringF_zero, smul_smul]
  set qi := q ^ D.symmetrizer i
  set n := (-D.cartan i j).toNat
  have e : (n : ℤ) * (n - n - 1) = -(n : ℤ) := by ring
  rw [e, zpow_neg, zpow_natCast qi n, ← mul_pow, neg_one_mul, neg_neg,
    mul_inv_cancel₀ (pow_ne_zero _ hq), one_smul]

/-- `Tᵢ` sends the string of `Eᵢ` with `Eⱼ` defining `Tᵢ⁻¹(Eⱼ)` to `(-qᵢ)ⁿ Eⱼ`, `n = -aᵢⱼ`. -/
theorem qCommString_braidImage_e {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (braidImage D q i (.e i))
        (braidImage D q i (.e j)) (-D.cartan i j).toNat =
      (-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat • e D q j := by
  rw [braidImage_e_self, braidImage_e_of_ne D q hij, ← normalizedF_def, ← neg_one_smul K,
    ← one_smul K (adStringE D q i j _), qCommString_smul, mul_one,
    qCommString_normalizedF_adStringE hij hfac, smul_smul, neg_pow (q ^ D.symmetrizer i)]

end TauCeti.QuantizedEnvelopingAlgebra
