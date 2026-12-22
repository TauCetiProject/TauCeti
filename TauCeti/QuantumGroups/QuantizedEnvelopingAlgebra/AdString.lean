/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString

import TauCeti.Data.Nat.Choose.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# Raising and lowering strings in a quantized enveloping algebra

For nodes `i, j` of a Cartan datum and `r : ℕ`, the raising string
`adStringE D q i j r = ∑_{t ≤ r} (-1)^t qᵢ^(t(aᵢⱼ + r - 1)) Eᵢ^(r-t) Eⱼ Eᵢ^(t)` (`qᵢ = q^(dᵢ)`,
divided powers in `qᵢ`) is, when `[r]ᵢ! ≠ 0`, `[r]ᵢ!⁻¹ ad(Eᵢ)^r (Eⱼ)` for the adjoint action
`ad(Eᵢ) x = Eᵢ x - Kᵢ x Kᵢ⁻¹ Eᵢ` (`TauCeti.mul_qCommString_sub`, `simpleK_mul_adStringE`). The
lowering string `adStringF D q i j r` is its image under the Chevalley involution. For `j ≠ i` and
`n = -aᵢⱼ`, `xₙ` and `(-qᵢ)ⁿ yₙ` are the values of Lusztig's braid operator `Tᵢ` on `Eⱼ` and `Fⱼ`
(`TauCeti.QuantizedEnvelopingAlgebra.braidImage`). This file computes the commutators of these
strings with the generators and with each other, which is what the relations of `U` require of
the braid images.

## Main results

* `adStringE_serreLength_eq_zero`: `x_(1 - aᵢⱼ) = 0` for `i ≠ j` with `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, the
  quantum Serre relation.
* `commute_simpleKInv_mul_e_adStringE_top`, `commute_f_mul_simpleK_adStringF_top`: for `i ≠ j` with
  `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` and `n = -aᵢⱼ`, `xₙ` commutes with `Kᵢ⁻¹ Eᵢ`, and `yₙ` with `Fᵢ Kᵢ`.
* `e_pow_serreLength_smul_e_smul_eq_zero`, `f_pow_serreLength_smul_f_smul_eq_zero`: on a `U`-module,
  if `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, then `Eᵢ m = 0` implies `Eᵢ^(1 - aᵢⱼ) Eⱼ m = 0`, and the same for
  the `F`.
* `adStringE_succ_mul_f_sub`: `xᵣ₊₁ Fᵢ - Fᵢ xᵣ₊₁ = -[-aᵢⱼ - r]ᵢ xᵣ Kᵢ⁻¹`, and its Chevalley
  image `adStringF_succ_mul_e_sub`.
* `adStringE_one_eq_reverse`, `adStringF_one_eq_reverse`: the strings of length one of `j` over
  `i` are the reversed strings of length one of `i` over `j`.
* `smul_adStringE_succ_mul_adStringF_succ_sub`: the recursion for `[xᵣ, yₛ]` in `s`.
* `commute_adStringE_adStringF`: for distinct `j, l`, both different from `i`, `xᵣ` (index `j`) and
  `yₛ` (index `l`) commute.
* `adStringE_mul_adStringF_sub`: for `n = -aᵢⱼ`,
  `[xₙ, yₙ] = (-1)ⁿ qᵢ^(-n) (K_(dⱼhⱼ + n dᵢhᵢ) - K_(-(dⱼhⱼ + n dᵢhᵢ))) / (qⱼ - qⱼ⁻¹)`.
* `sum_fK_adStringE_eq_zero`: the quantum Serre combination of `Fᵢ Kᵢ` (for `Eᵢ`) with `xₙ`
  (for `Eⱼ`) vanishes.

## Implementation notes

`adStringE_mul_adStringF_sub` comes from a closed form of `[s]ᵢ! [xᵣ, yₛ]` for all `s ≤ r`, a
multiple of `K_(dⱼhⱼ + s dᵢhᵢ) Eᵢ^(r-s)` (plus a multiple of `K_(-(dⱼhⱼ + s dᵢhᵢ))` when `r = s`),
proved by induction on `s` from the recursion; the base case `s = 0` is an induction on `r`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 37.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Finset

namespace TauCeti



namespace QuantizedEnvelopingAlgebra

section AdString

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

/-- The raising string `xᵣ = ∑_{t ≤ r} (-1)^t qᵢ^(t(aᵢⱼ + r - 1)) Eᵢ^(r-t) Eⱼ Eᵢ^(t)`. -/
noncomputable def adStringE (i j : ι) (r : ℕ) : QuantizedEnvelopingAlgebra D q :=
  qCommString (q ^ D.symmetrizer i) (D.cartan i j) (e D q i) (e D q j) r

/-- The lowering string `yᵣ = ∑_{t ≤ r} (-1)^t qᵢ^(t(aᵢⱼ + r - 1)) Fᵢ^(r-t) Fⱼ Fᵢ^(t)`. -/
noncomputable def adStringF (i j : ι) (r : ℕ) : QuantizedEnvelopingAlgebra D q :=
  qCommString (q ^ D.symmetrizer i) (D.cartan i j) (f D q i) (f D q j) r

theorem adStringE_def (i j : ι) (r : ℕ) :
    adStringE D q i j r = qCommString (q ^ D.symmetrizer i) (D.cartan i j) (e D q i) (e D q j) r :=
  (rfl)
theorem adStringF_def (i j : ι) (r : ℕ) :
    adStringF D q i j r = qCommString (q ^ D.symmetrizer i) (D.cartan i j) (f D q i) (f D q j) r :=
  (rfl)

@[simp] theorem adStringE_zero (i j : ι) : adStringE D q i j 0 = e D q j := by
  simp [adStringE_def]
@[simp] theorem adStringF_zero (i j : ι) : adStringF D q i j 0 = f D q j := by
  simp [adStringF_def]

@[simp] theorem chevalleyInvolution_adStringE (i j : ι) (r : ℕ) :
    chevalleyInvolution D q (adStringE D q i j r) = adStringF D q i j r := by
  simp [adStringE_def, adStringF_def]
@[simp] theorem chevalleyInvolution_adStringF (i j : ι) (r : ℕ) :
    chevalleyInvolution D q (adStringF D q i j r) = adStringE D q i j r := by
  simp [adStringE_def, adStringF_def]

variable {D q}

theorem adStringE_mem_gradedPiece (i j : ι) (r : ℕ) :
    adStringE D q i j r ∈
      gradedPiece D q ((Finsupp.single j 1 : ι →₀ ℤ) + r • Finsupp.single i 1) := by
  rw [adStringE_def, qCommString_def]
  refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
  have ht : t ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ht)
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (quantumDividedPower_e_mem_gradedPiece (D := D) (q := q) i (r - t)) (e_mem_gradedPiece j))
    (quantumDividedPower_e_mem_gradedPiece (D := D) (q := q) i t)
  convert h using 2
  rw [add_comm (_ • _), add_assoc, ← add_smul, Nat.sub_add_cancel ht]

theorem adStringF_mem_gradedPiece (i j : ι) (r : ℕ) :
    adStringF D q i j r ∈
      gradedPiece D q (-((Finsupp.single j 1 : ι →₀ ℤ) + r • Finsupp.single i 1)) := by
  rw [← chevalleyInvolution_adStringE]
  exact chevalleyInvolution_mem_gradedPiece (adStringE_mem_gradedPiece i j r)

theorem k_mul_adStringE (y : Y) (i j : ι) (r : ℕ) :
    k D q y * adStringE D q i j r =
      q ^ (D.pairing (D.root j) y + r * D.pairing (D.root i) y) •
        (adStringE D q i j r * k D q y) := by
  rw [k_mul_of_mem_gradedPiece y (adStringE_mem_gradedPiece i j r)]
  simp [map_add, Finsupp.linearCombination_single]

theorem k_mul_adStringF (y : Y) (i j : ι) (r : ℕ) :
    k D q y * adStringF D q i j r =
      q ^ (-(D.pairing (D.root j) y + r * D.pairing (D.root i) y)) •
        (adStringF D q i j r * k D q y) := by
  rw [k_mul_of_mem_gradedPiece y (adStringF_mem_gradedPiece i j r)]
  simp [map_add, Finsupp.linearCombination_single]

omit [DecidableEq ι] in
/-- The exponent of `Kᵢ` acting on `xᵣ`: `⟨αⱼ + r αᵢ, dᵢ hᵢ⟩ = dᵢ (aᵢⱼ + 2r)`. -/
private theorem zpow_pairing_adString (i j : ι) (r : ℕ) :
    q ^ (D.pairing (D.root j) (D.simpleTorus i) + r * D.pairing (D.root i) (D.simpleTorus i)) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) := by
  rw [D.pairing_root_simpleTorus, D.pairing_root_simpleTorus_self, D.symmetrizer_mul_cartan,
    ← zpow_natCast, ← zpow_mul]
  congr 1; ring

theorem simpleK_mul_adStringE (i j : ι) (r : ℕ) :
    simpleK D q i * adStringE D q i j r =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) • (adStringE D q i j r * simpleK D q i) := by
  rw [simpleK_def, k_mul_adStringE, zpow_pairing_adString]

theorem simpleKInv_mul_adStringE (i j : ι) (r : ℕ) :
    simpleKInv D q i * adStringE D q i j r =
      (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * r)) •
        (adStringE D q i j r * simpleKInv D q i) := by
  have hexp : q ^ (D.pairing (D.root j) (-D.simpleTorus i) +
      r * D.pairing (D.root i) (-D.simpleTorus i)) =
        (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * r)) := by
    simp only [map_neg, mul_neg, ← neg_add, zpow_neg, zpow_pairing_adString]
  rw [simpleKInv_def, k_mul_adStringE, hexp]

/-- The `Kᵢ`-part of the lowering recursion:
`[Eᵢ, Fᵢ] xᵣ - qᵢ^(aᵢⱼ+2r) xᵣ [Eᵢ, Fᵢ] = [aᵢⱼ + 2r] xᵣ Kᵢ⁻¹`. -/
private theorem commutator_adStringE (i j : ι) (r : ℕ) :
    (e D q i * f D q i - f D q i * e D q i) * adStringE D q i j r -
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) •
          (adStringE D q i j r * (e D q i * f D q i - f D q i * e D q i)) =
      quantumInteger (q ^ D.symmetrizer i) (D.cartan i j + 2 * r) •
        (adStringE D q i j r * simpleKInv D q i) := by
  rw [e_mul_f_sub_f_mul_e_self, quantumInteger_def]
  simp only [smul_mul_assoc, sub_mul, mul_sub, mul_smul_comm, simpleK_mul_adStringE,
    simpleKInv_mul_adStringE, zpow_neg]
  module

private theorem adStringE_lower_step {i j : ι} (r : ℕ)
    (hr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0) (y : QuantizedEnvelopingAlgebra D q)
    (hδ : adStringE D q i j r * f D q i - f D q i * adStringE D q i j r =
      -quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r + 1) • (y * simpleKInv D q i))
    (hy : e D q i * y - (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r - 2) • (y * e D q i) =
      quantumInteger (q ^ D.symmetrizer i) r • adStringE D q i j r) :
    adStringE D q i j (r + 1) * f D q i - f D q i * adStringE D q i j (r + 1) =
      -quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r) •
        (adStringE D q i j r * simpleKInv D q i) := by
  set qi := q ^ D.symmetrizer i
  have hq : qi ≠ 0 := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero r) hr
  have h1 : quantumInteger qi ((r : ℤ) + 1) ≠ 0 := by
    exact quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr
  have hraise := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j) hr
  rw [← adStringE_def, ← adStringE_def] at hraise
  have hKE : simpleKInv D q i * e D q i = qi ^ (-2 : ℤ) • (e D q i * simpleKInv D q i) := by
    rw [simpleKInv_mul_e, D.cartan_apply_self]
  have hw : qi ^ (D.cartan i j + 2 * r) * qi ^ (-2 : ℤ) = qi ^ (D.cartan i j + 2 * r - 2) := by
    rw [← zpow_add₀ hq]; ring_nf
  have hB : e D q i * (adStringE D q i j r * f D q i - f D q i * adStringE D q i j r) -
      qi ^ (D.cartan i j + 2 * r) •
        ((adStringE D q i j r * f D q i - f D q i * adStringE D q i j r) * e D q i) =
      -(quantumInteger qi (-D.cartan i j - r + 1) * quantumInteger qi r) •
        (adStringE D q i j r * simpleKInv D q i) := by
    have hy' := congrArg (· * simpleKInv D q i) hy
    simp only [sub_mul, smul_mul_assoc, ← hw, ← smul_smul] at hy'
    rw [hδ, smul_mul_assoc, mul_smul_comm, mul_assoc y, hKE, mul_smul_comm, ← mul_assoc,
      ← mul_assoc]
    linear_combination (norm := module) (-quantumInteger qi (-D.cartan i j - r + 1)) • hy'
  have hsub := quantumInteger_sub qi r (-D.cartan i j - r)
  rw [show (r : ℤ) - (-D.cartan i j - r) = D.cartan i j + 2 * r by ring] at hsub
  refine smul_right_injective _ h1 ?_
  simp only
  rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← hraise, commutator_twistedComm_left,
    commutator_adStringE, hB, hsub, smul_smul]
  module

/-- Lowering a raising string: `xᵣ₊₁ Fᵢ - Fᵢ xᵣ₊₁ = -[-aᵢⱼ - r]ᵢ xᵣ Kᵢ⁻¹` for `i ≠ j`. -/
theorem adStringE_succ_mul_f_sub {i j : ι} (hij : i ≠ j) (r : ℕ)
    (hr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0) :
    adStringE D q i j (r + 1) * f D q i - f D q i * adStringE D q i j (r + 1) =
      -quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r) •
        (adStringE D q i j r * simpleKInv D q i) := by
  induction r with
  | zero =>
    refine adStringE_lower_step 0 hr 0 ?_ ?_
    · rw [adStringE_zero, (commute_e_f D q hij.symm).eq, sub_self, zero_mul, smul_zero]
    · simp
  | succ r ih =>
    refine adStringE_lower_step (r + 1) hr (adStringE D q i j r) ?_ ?_
    · rw [ih (quantumFactorial_ne_zero_of_le (Nat.le_succ _) hr)]
      congr 3; push_cast; ring_nf
    · have h := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j)
        (quantumFactorial_ne_zero_of_le (Nat.le_succ _) hr)
      rw [← adStringE_def, ← adStringE_def] at h
      convert h using 3
      all_goals push_cast; ring_nf

/-- For `i ≠ j`, the string of length `1 - aᵢⱼ` is `±` the quantum Serre element, so it vanishes
when `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`. -/
theorem adStringE_serreLength_eq_zero {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    adStringE D q i j (D.serreLength i j) = 0 := by
  rw [adStringE_def, qCommString_serreLength D q (e D q) i j, serreE_eq_zero D q hij hfac,
    smul_zero]

theorem simpleKInv_mul_adStringF (i j : ι) (r : ℕ) :
    simpleKInv D q i * adStringF D q i j r =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) •
        (adStringF D q i j r * simpleKInv D q i) := by
  have h := congrArg (chevalleyInvolution D q) (simpleK_mul_adStringE (D := D) (q := q) i j r)
  simpa [simpleK_def, simpleKInv_def] using h

theorem simpleK_mul_adStringF (i j : ι) (r : ℕ) :
    simpleK D q i * adStringF D q i j r =
      (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * r)) •
        (adStringF D q i j r * simpleK D q i) := by
  have h := congrArg (chevalleyInvolution D q) (simpleKInv_mul_adStringE (D := D) (q := q) i j r)
  simpa [simpleK_def, simpleKInv_def] using h

/-! ### Consequences of the quantum Serre relation -/

/-- The top raising string `xₙ`, `n = -aᵢⱼ`, satisfies `Eᵢ xₙ = qᵢⁿ xₙ Eᵢ` when
`[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, by the quantum Serre relation. For `i = j` one has `n = 0` and `x₀ = Eᵢ`. -/
theorem e_mul_adStringE_top {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    e D q i * adStringE D q i j (-D.cartan i j).toNat =
      (q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat : ℤ) •
        (adStringE D q i j (-D.cartan i j).toNat * e D q i) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have h := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j)
    (D.serreLength_eq_toNat_add_one hij ▸ hfac)
  rw [← adStringE_def, ← adStringE_def, ← D.serreLength_eq_toNat_add_one hij,
    adStringE_serreLength_eq_zero hij hfac, smul_zero, sub_eq_zero] at h
  rw [h, D.natCast_toNat_neg_cartan hij]; congr 2; ring

/-- The top lowering string `yₙ`, `n = -aᵢⱼ`, satisfies `Fᵢ yₙ = qᵢⁿ yₙ Fᵢ` when
`[1 - aᵢⱼ]_(qᵢ)! ≠ 0`. -/
theorem f_mul_adStringF_top {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    f D q i * adStringF D q i j (-D.cartan i j).toNat =
      (q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat : ℤ) •
        (adStringF D q i j (-D.cartan i j).toNat * f D q i) := by
  simpa using congrArg (chevalleyInvolution D q) (e_mul_adStringE_top hfac)

/-- The top lowering string `yₙ`, `n = -aᵢⱼ`, commutes with `Fᵢ Kᵢ` for `i ≠ j` with
`[1 - aᵢⱼ]_(qᵢ)! ≠ 0`. -/
theorem commute_f_mul_simpleK_adStringF_top {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    Commute (f D q i * simpleK D q i) (adStringF D q i j (-D.cartan i j).toNat) := by
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac
  have hexp : (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * ((-D.cartan i j).toNat : ℤ))) *
      (q ^ D.symmetrizer i) ^ ((-D.cartan i j).toNat : ℤ) = 1 := by
    rw [← zpow_add₀ hq, D.natCast_toNat_neg_cartan hij]; ring_nf; simp
  have e1 := congrArg (f D q i * ·) (simpleK_mul_adStringF (D := D) (q := q) i j
    (-D.cartan i j).toNat)
  have e2 := congrArg (· * simpleK D q i) (f_mul_adStringF_top hfac)
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc] at e1 e2
  rw [Commute, SemiconjBy, mul_assoc]
  linear_combination (norm := module) e1 +
    (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * ((-D.cartan i j).toNat : ℤ))) • e2 +
    hexp • (adStringF D q i j (-D.cartan i j).toNat * (f D q i * simpleK D q i))

/-- The top raising string `xₙ`, `n = -aᵢⱼ`, commutes with `Kᵢ⁻¹ Eᵢ` for `i ≠ j` with
`[1 - aᵢⱼ]_(qᵢ)! ≠ 0`. -/
theorem commute_simpleKInv_mul_e_adStringE_top {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    Commute (simpleKInv D q i * e D q i) (adStringE D q i j (-D.cartan i j).toNat) := by
  have hK : simpleKInv D q i * e D q i = (q ^ D.symmetrizer i) ^ (-2 : ℤ) •
      (e D q i * simpleKInv D q i) := by rw [simpleKInv_mul_e, D.cartan_apply_self]
  have h := (commute_f_mul_simpleK_adStringF_top (D := D) (q := q) hij hfac).map
    (chevalleyInvolution D q)
  rw [hK]
  exact Commute.smul_left (by simpa [simpleK_def, simpleKInv_def] using h) _

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, then `Eᵢ^(1 - aᵢⱼ) Eⱼ` lies in the left ideal generated by `Eᵢ`, by
the quantum Serre relation. -/
theorem exists_e_pow_serreLength_mul_e_eq {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    ∃ y, e D q i ^ D.serreLength i j * e D q j = y * e D q i := by
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨1, by simp⟩
  have h := adStringE_serreLength_eq_zero (D := D) (q := q) hij hfac
  rw [adStringE_def, qCommString_def, sum_range_succ'] at h
  simp only [quantumDividedPower_def _ _ (_ + 1), pow_succ, mul_smul_comm, ← mul_assoc,
    ← smul_mul_assoc, ← sum_mul] at h
  simp only [Nat.sub_zero, pow_zero, Nat.cast_zero, zero_mul, zpow_zero, one_smul,
    quantumDividedPower_zero, mul_one] at h
  rw [quantumDividedPower_def, smul_mul_assoc, add_comm, ← eq_neg_iff_add_eq_zero,
    inv_smul_eq_iff₀ hfac, ← neg_mul, ← smul_mul_assoc] at h
  exact ⟨_, h⟩

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0`, then `Fᵢ^(1 - aᵢⱼ) Fⱼ` lies in the left ideal generated by `Fᵢ`, by
the quantum Serre relation. -/
theorem exists_f_pow_serreLength_mul_f_eq {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    ∃ y, f D q i ^ D.serreLength i j * f D q j = y * f D q i := by
  obtain ⟨y, hy⟩ := exists_e_pow_serreLength_mul_e_eq (D := D) (q := q) hfac
  exact ⟨chevalleyInvolution D q y, by simpa using congrArg (chevalleyInvolution D q) hy⟩

section Module

variable {M : Type*} [AddCommMonoid M] [Module (QuantizedEnvelopingAlgebra D q) M]

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` and `Eᵢ m = 0`, then `Eᵢ^(1 - aᵢⱼ) Eⱼ m = 0`, by the quantum Serre
relation. -/
theorem e_pow_serreLength_smul_e_smul_eq_zero {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) {m : M}
    (hm : e D q i • m = 0) : e D q i ^ D.serreLength i j • e D q j • m = 0 := by
  obtain ⟨y, hy⟩ := exists_e_pow_serreLength_mul_e_eq (D := D) (q := q) hfac
  rw [← mul_smul, hy, mul_smul, hm, smul_zero]

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` and `Fᵢ m = 0`, then `Fᵢ^(1 - aᵢⱼ) Fⱼ m = 0`, by the quantum Serre
relation. -/
theorem f_pow_serreLength_smul_f_smul_eq_zero {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) {m : M}
    (hm : f D q i • m = 0) : f D q i ^ D.serreLength i j • f D q j • m = 0 := by
  obtain ⟨y, hy⟩ := exists_f_pow_serreLength_mul_f_eq (D := D) (q := q) hfac
  rw [← mul_smul, hy, mul_smul, hm, smul_zero]

end Module

/-- `Eⱼ Eᵢ - qᵢ^(aᵢⱼ) Eᵢ Eⱼ` is both the raising string `x₁` of `j` over `i` and the reversed
raising string `σ(x₁)` of `i` over `j`, since `dᵢ aᵢⱼ = dⱼ aⱼᵢ`. -/
theorem adStringE_one_eq_reverse {i j : ι}
    (hi : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0)
    (hj : q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹ ≠ 0) :
    adStringE D q j i 1 = reverse D q (adStringE D q i j 1) := by
  simp only [adStringE_def, qCommString_def]
  simp [sum_range_succ, reverse_apply, hi, hj, zpow_symmetrizer_cartan_comm D q j i]

/-- `Fⱼ Fᵢ - qᵢ^(aᵢⱼ) Fᵢ Fⱼ` is both the lowering string `y₁` of `j` over `i` and the reversed
lowering string `σ(y₁)` of `i` over `j`. -/
theorem adStringF_one_eq_reverse {i j : ι}
    (hi : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0)
    (hj : q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹ ≠ 0) :
    adStringF D q j i 1 = reverse D q (adStringF D q i j 1) := by
  simp only [adStringF_def, qCommString_def]
  simp [sum_range_succ, reverse_apply, hi, hj, zpow_symmetrizer_cartan_comm D q j i]

/-- `yᵣ Kᵢ⁻¹ = qᵢ^(-(aᵢⱼ + 2r)) Kᵢ⁻¹ yᵣ`, with a free right factor. -/
theorem adStringF_mul_simpleKInv_mul {a : ℤ} (i j : ι) (r : ℕ)
    (x : QuantizedEnvelopingAlgebra D q) (hq : q ^ D.symmetrizer i ≠ 0)
    (ha : a + (D.cartan i j + 2 * r) = 0) :
    adStringF D q i j r * (simpleKInv D q i * x) =
      (q ^ D.symmetrizer i) ^ a • (simpleKInv D q i * (adStringF D q i j r * x)) := by
  rw [← mul_assoc (simpleKInv D q i), simpleKInv_mul_adStringF, smul_mul_assoc, smul_smul,
    ← zpow_add₀ hq, ha, zpow_zero, one_smul, mul_assoc]

/-- `Kᵢ⁻¹ yᵣ Kᵢ = qᵢ^(aᵢⱼ + 2r) yᵣ`. -/
theorem simpleKInv_mul_adStringF_mul_simpleK (i j : ι) (r : ℕ) :
    simpleKInv D q i * (adStringF D q i j r * simpleK D q i) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * (r : ℤ)) • adStringF D q i j r := by
  rw [← mul_assoc, simpleKInv_mul_adStringF, smul_mul_assoc, mul_assoc, simpleKInv_mul_simpleK,
    mul_one]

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

/-- The commutator recursion: raising the lowering string `yₛ` (index `l`) inside a commutator with
the raising string `xᵣ₊₁` (index `j`) lowers `xᵣ₊₁` to `xᵣ`. -/
theorem smul_adStringE_succ_mul_adStringF_succ_sub {i j : ι} (l : ι) (hij : i ≠ j) (r s : ℕ)
    (hr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0)
    (hs : quantumFactorial (q ^ D.symmetrizer i) (s + 1) ≠ 0) :
    quantumInteger (q ^ D.symmetrizer i) ((s : ℤ) + 1) •
        (adStringE D q i j (r + 1) * adStringF D q i l (s + 1) -
          adStringF D q i l (s + 1) * adStringE D q i j (r + 1)) =
      f D q i * (adStringE D q i j (r + 1) * adStringF D q i l s -
          adStringF D q i l s * adStringE D q i j (r + 1)) -
        (q ^ D.symmetrizer i) ^ (D.cartan i l + 2 * s) •
          ((adStringE D q i j (r + 1) * adStringF D q i l s -
            adStringF D q i l s * adStringE D q i j (r + 1)) * f D q i) -
        (quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r) *
          (q ^ D.symmetrizer i) ^ (D.cartan i l + 2 * s)) •
          ((adStringE D q i j r * adStringF D q i l s -
            adStringF D q i l s * adStringE D q i j r) * simpleKInv D q i) := by
  have hraise := mul_qCommString_sub (a := D.cartan i l) (f D q i) (f D q l) hs
  rw [← adStringF_def, ← adStringF_def] at hraise
  rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← hraise, commutator_twistedComm_right,
    adStringE_succ_mul_f_sub hij r hr]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, simpleKInv_mul_adStringF, sub_mul]
  module

/-- The commutator recursion for `x₀ = Eⱼ`, which commutes with `Fᵢ`. -/
theorem smul_e_mul_adStringF_succ_sub {i j : ι} (l : ι) (hij : i ≠ j) (s : ℕ)
    (hs : quantumFactorial (q ^ D.symmetrizer i) (s + 1) ≠ 0) :
    quantumInteger (q ^ D.symmetrizer i) ((s : ℤ) + 1) •
        (e D q j * adStringF D q i l (s + 1) - adStringF D q i l (s + 1) * e D q j) =
      f D q i * (e D q j * adStringF D q i l s - adStringF D q i l s * e D q j) -
        (q ^ D.symmetrizer i) ^ (D.cartan i l + 2 * s) •
          ((e D q j * adStringF D q i l s - adStringF D q i l s * e D q j) * f D q i) := by
  have hraise := mul_qCommString_sub (a := D.cartan i l) (f D q i) (f D q l) hs
  rw [← adStringF_def, ← adStringF_def] at hraise
  rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← hraise, commutator_twistedComm_right,
    (commute_e_f D q hij.symm).eq]
  simp

/-- `xᵣ` commutes with `Fₗ` when `l ∉ {i, j}`. -/
theorem commute_adStringE_f {i j l : ι} (hil : i ≠ l) (hjl : j ≠ l) (r : ℕ) :
    Commute (adStringE D q i j r) (f D q l) := by
  rw [adStringE_def, qCommString_def]
  refine Commute.sum_left _ _ _ fun t _ => Commute.smul_left ?_ _
  have hi := commute_e_f D q hil
  exact ((hi.quantumDividedPower_left _ _).mul_left (commute_e_f D q hjl)).mul_left
    (hi.quantumDividedPower_left _ _)

/-- For `j ≠ l`, both different from `i`, the strings `xᵣ` (index `j`) and `yₛ` (index `l`)
commute. -/
theorem commute_adStringE_adStringF {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (r s : ℕ) (hr : quantumFactorial (q ^ D.symmetrizer i) r ≠ 0)
    (hs : quantumFactorial (q ^ D.symmetrizer i) s ≠ 0) :
    Commute (adStringE D q i j r) (adStringF D q i l s) := by
  induction s generalizing r with
  | zero => simpa using commute_adStringE_f hil hjl r
  | succ s ih =>
    have hs' := quantumFactorial_ne_zero_of_le (Nat.le_succ s) hs
    have h1 : quantumInteger (q ^ D.symmetrizer i) ((s : ℤ) + 1) ≠ 0 := by
      exact quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hs
    rw [Commute, SemiconjBy, ← sub_eq_zero]
    refine (smul_eq_zero.mp ?_).resolve_left h1
    rcases r with _ | r
    · rw [adStringE_zero, smul_e_mul_adStringF_succ_sub l hij s hs]
      have := (ih 0 hr hs').eq
      rw [adStringE_zero] at this
      rw [this, sub_self, mul_zero, zero_mul, smul_zero, sub_zero]
    · rw [smul_adStringE_succ_mul_adStringF_succ_sub l hij r s hr hs, (ih (r + 1) hr hs').eq,
        (ih r (quantumFactorial_ne_zero_of_le (Nat.le_succ r) hr) hs').eq]
      simp

/-! ### The commutator of a raising and a lowering string with the same index -/

omit [DecidableEq ι] in
/-- `q^⟨αᵢ, dⱼhⱼ + s dᵢhᵢ⟩ = qᵢ^(aᵢⱼ + 2s)`. -/
private theorem zpow_pairing_toral (i j : ι) (s : ℤ) :
    q ^ D.pairing (D.root i) (D.simpleTorus j + s • D.simpleTorus i) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) := by
  rw [map_add, map_zsmul, D.pairing_root_simpleTorus, D.pairing_root_simpleTorus_self,
    ← zpow_natCast, ← zpow_mul]
  congr 1; simp only [smul_eq_mul]; ring

/-- The closed form of `[s]ᵢ! [xᵣ, yₛ] / ∏_{t<r} [-aᵢⱼ - t]ᵢ` for `s ≤ r`, up to the factor
`(qⱼ - qⱼ⁻¹)⁻¹`, namely
`(-1)^s qᵢ^e ((qᵢ - qᵢ⁻¹)^(r-s) K_(dⱼhⱼ + s dᵢhᵢ) Eᵢ^(r-s) - δᵣₛ K_(-(dⱼhⱼ + s dᵢhᵢ)))`
with `e = r(r-1)/2 + 3s(s-1)/2 + s(1 + aᵢⱼ - r)`. The exponent is the one compatible with the two
recursions: `e_mul_commValue_zero_sub` (raising `r` at `s = 0`, where `e` grows by `r`) and
`f_mul_commValue_sub` (raising `s`, where `e` grows by `3s + aᵢⱼ + 1 - r` and the sign flips). -/
private noncomputable def commValue (i j : ι) (r s : ℕ) : QuantizedEnvelopingAlgebra D q :=
  ((-1 : K) ^ s * (q ^ D.symmetrizer i) ^ ((r.choose 2 : ℤ) + 3 * (s.choose 2 : ℤ) +
      s * (1 + D.cartan i j - r))) •
    ((q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) ^ (r - s) •
        (k D q (D.simpleTorus j + (s : ℤ) • D.simpleTorus i) *
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (r - s)) -
      if r = s then k D q (-(D.simpleTorus j + (s : ℤ) • D.simpleTorus i)) else 0)

private theorem e_mul_k_toral (i j : ι) (s : ℤ) :
    e D q i * k D q (D.simpleTorus j + s • D.simpleTorus i) =
      (q ^ D.symmetrizer i) ^ (-(D.cartan i j + 2 * s)) •
        (k D q (D.simpleTorus j + s • D.simpleTorus i) * e D q i) := by
  rw [e_mul_k, zpow_neg, zpow_pairing_toral, zpow_neg]

private theorem e_mul_k_neg_toral (i j : ι) (s : ℤ) :
    e D q i * k D q (-(D.simpleTorus j + s • D.simpleTorus i)) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) •
        (k D q (-(D.simpleTorus j + s • D.simpleTorus i)) * e D q i) := by
  rw [e_mul_k, map_neg, neg_neg, zpow_pairing_toral]

/-- Raising the `s = 0` closed form by `Eᵢ`. -/
private theorem e_mul_commValue_zero_sub (i j : ι) (r : ℕ)
    (hr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0) :
    e D q i * commValue i j r 0 -
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * r) • (commValue i j r 0 * e D q i) =
      (quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) *
        quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r)) • commValue i j (r + 1) 0 := by
  set qi := q ^ D.symmetrizer i
  have hq1 : qi - qi⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero r) hr
  have hq : qi ≠ 0 := ne_zero_of_sub_inv_ne_zero hq1
  have hEK := e_mul_k_toral (D := D) (q := q) i j 0
  have hEK' := e_mul_k_neg_toral (D := D) (q := q) i j 0
  have hE := mul_quantumDividedPower_self (q := qi) (e D q i) hr
  have hE' := quantumDividedPower_mul_self (q := qi) (e D q i) hr
  have hscalar : qi ^ ((r.choose 2 : ℤ)) * (qi ^ (-D.cartan i j) - qi ^ (D.cartan i j + 2 * r)) =
      quantumInteger qi (-D.cartan i j - r) * qi ^ (((r + 1).choose 2 : ℤ)) * (qi - qi⁻¹) := by
    have hint : quantumInteger qi (-D.cartan i j - r) * (qi - qi⁻¹) =
        qi ^ (-D.cartan i j - r) - qi ^ (-(-D.cartan i j - r)) := by
      rw [quantumInteger_def, div_mul_cancel₀ _ hq1]
    have e1 : qi ^ ((r.choose 2 : ℤ)) * qi ^ (-D.cartan i j) =
        qi ^ (-D.cartan i j - r) * qi ^ (((r + 1).choose 2 : ℤ)) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq, Nat.succ_choose_two, Nat.cast_add]; congr 1; ring
    have e2 : qi ^ ((r.choose 2 : ℤ)) * qi ^ (D.cartan i j + 2 * r) =
        qi ^ (-(-D.cartan i j - r)) * qi ^ (((r + 1).choose 2 : ℤ)) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq, Nat.succ_choose_two, Nat.cast_add]; congr 1; ring
    linear_combination e1 - e2 - qi ^ (((r + 1).choose 2 : ℤ)) * hint
  simp only [commValue, Nat.sub_zero, Nat.choose_zero_succ, pow_zero, one_mul, zero_mul,
    add_zero, mul_zero, zero_smul, Nat.cast_zero, Nat.add_one_ne_zero, ite_false, sub_zero,
    show q ^ D.symmetrizer i = qi from rfl] at hEK hEK' ⊢
  have hif : e D q i * (if r = 0 then k D q (-D.simpleTorus j) else 0) -
      qi ^ (D.cartan i j + 2 * r) • ((if r = 0 then k D q (-D.simpleTorus j) else 0) * e D q i) =
      0 := by
    split_ifs with h0
    · subst h0; simp [hEK']
    · simp
  have key : e D q i * (k D q (D.simpleTorus j) * quantumDividedPower qi (e D q i) r) -
      qi ^ (D.cartan i j + 2 * r) •
        ((k D q (D.simpleTorus j) * quantumDividedPower qi (e D q i) r) * e D q i) =
      ((qi ^ (-D.cartan i j) - qi ^ (D.cartan i j + 2 * r)) * quantumInteger qi ((r : ℤ) + 1)) •
        (k D q (D.simpleTorus j) * quantumDividedPower qi (e D q i) (r + 1)) := by
    rw [← mul_assoc, hEK, smul_mul_assoc, mul_assoc, hE, mul_assoc, hE']
    simp only [mul_smul_comm]
    module
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub]
  linear_combination (norm := module) (qi ^ ((r.choose 2 : ℤ)) * (qi - qi⁻¹) ^ r) • key -
    qi ^ ((r.choose 2 : ℤ)) • hif +
    ((quantumInteger qi ((r : ℤ) + 1) * (qi - qi⁻¹) ^ r) * hscalar) •
      (k D q (D.simpleTorus j) * quantumDividedPower qi (e D q i) (r + 1))

private theorem f_mul_k_toral (i j : ι) (s : ℤ) :
    f D q i * k D q (D.simpleTorus j + s • D.simpleTorus i) =
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) •
        (k D q (D.simpleTorus j + s • D.simpleTorus i) * f D q i) := by
  rw [f_mul_k, zpow_pairing_toral]

private theorem k_toral_mul_simpleK (i j : ι) (s : ℤ) :
    k D q (D.simpleTorus j + s • D.simpleTorus i) * simpleK D q i =
      k D q (D.simpleTorus j + (s + 1) • D.simpleTorus i) := by
  rw [simpleK_def, k_mul_k, add_smul, one_smul, add_assoc]

private theorem k_toral_mul_simpleKInv (i j : ι) (s : ℤ) :
    k D q (D.simpleTorus j + s • D.simpleTorus i) * simpleKInv D q i =
      k D q (D.simpleTorus j + (s - 1) • D.simpleTorus i) := by
  rw [simpleKInv_def, k_mul_k, sub_smul, one_smul]; congr 1; abel

private theorem k_neg_toral_mul_simpleKInv (i j : ι) (s : ℤ) :
    k D q (-(D.simpleTorus j + s • D.simpleTorus i)) * simpleKInv D q i =
      k D q (-(D.simpleTorus j + (s + 1) • D.simpleTorus i)) := by
  rw [simpleKInv_def, k_mul_k, add_smul, one_smul]; congr 1; abel

/-- `Fᵢ` against `K_(dⱼhⱼ + s dᵢhᵢ) Eᵢ^(m+1)`, the core of the lowering step. -/
private theorem f_mul_k_toral_mul_sub (i j : ι) (s : ℤ) {m : ℕ}
    (hm : quantumFactorial (q ^ D.symmetrizer i) (m + 1) ≠ 0) :
    f D q i * (k D q (D.simpleTorus j + s • D.simpleTorus i) *
        quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m + 1)) -
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) •
        ((k D q (D.simpleTorus j + s • D.simpleTorus i) *
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m + 1)) * f D q i) =
      (-(q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) *
          (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ *
          ((q ^ D.symmetrizer i) ^ (m : ℤ) * ((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ m)) •
        (k D q (D.simpleTorus j + (s + 1) • D.simpleTorus i) *
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m) +
      ((q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) *
          (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ *
          ((q ^ D.symmetrizer i) ^ (-(m : ℤ)) * ((q ^ D.symmetrizer i) ^ (2 : ℤ)) ^ m)) •
        (k D q (D.simpleTorus j + (s - 1) • D.simpleTorus i) *
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m) := by
  rw [← mul_assoc, f_mul_k_toral, smul_mul_assoc, mul_assoc, mul_assoc, ← smul_sub, ← mul_sub,
    ← neg_sub, quantumDividedPower_e_succ_mul_f_sub i m hm]
  simp only [mul_neg, smul_neg, mul_sub, mul_smul_comm, quantumDividedPower_e_mul_simpleK,
    quantumDividedPower_e_mul_simpleKInv, ← mul_assoc,
    k_toral_mul_simpleK, k_toral_mul_simpleKInv]
  module

omit [DecidableEq ι] in
/-- The exponent bookkeeping of the lowering step. -/
private theorem commValue_exponents (i j : ι) {r s : ℕ} (hsr : s ≤ r)
    (hq : q ^ D.symmetrizer i ≠ 0) :
    (q ^ D.symmetrizer i) ^ ((((r + 1).choose 2 : ℕ) : ℤ) + 3 * ((s.choose 2 : ℕ) : ℤ) +
        (s : ℤ) * (1 + D.cartan i j - ((r + 1 : ℕ) : ℤ))) *
        (q ^ D.symmetrizer i) ^ (-((r - s : ℕ) : ℤ)) =
      (q ^ D.symmetrizer i) ^ (((r.choose 2 : ℕ) : ℤ) + 3 * ((s.choose 2 : ℕ) : ℤ) +
        (s : ℤ) * (1 + D.cartan i j - (r : ℤ))) ∧
    (q ^ D.symmetrizer i) ^ ((((r + 1).choose 2 : ℕ) : ℤ) + 3 * (((s + 1).choose 2 : ℕ) : ℤ) +
        ((s + 1 : ℕ) : ℤ) * (1 + D.cartan i j - ((r + 1 : ℕ) : ℤ))) =
      (q ^ D.symmetrizer i) ^ ((((r + 1).choose 2 : ℕ) : ℤ) + 3 * ((s.choose 2 : ℕ) : ℤ) +
        (s : ℤ) * (1 + D.cartan i j - ((r + 1 : ℕ) : ℤ))) *
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * (s : ℤ)) *
        ((q ^ D.symmetrizer i) ^ ((r - s : ℕ) : ℤ) *
          ((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ (r - s)) := by
  constructor
  · rw [← zpow_add₀ hq, Nat.succ_choose_two, Nat.cast_add]; congr 1; push_cast [hsr]; ring
  · rw [← zpow_natCast ((q ^ D.symmetrizer i) ^ (-2 : ℤ)), ← zpow_mul, ← zpow_add₀ hq,
      ← zpow_add₀ hq, ← zpow_add₀ hq, Nat.succ_choose_two, Nat.cast_add, Nat.succ_choose_two s,
      Nat.cast_add]
    congr 1; push_cast [hsr]; ring

/-- `K_(dⱼhⱼ + s dᵢhᵢ) Eᵢ^(m) Kᵢ⁻¹ = qᵢ^(2m) K_(dⱼhⱼ + (s-1) dᵢhᵢ) Eᵢ^(m)`. -/
private theorem k_toral_mul_dividedPower_mul_simpleKInv (i j : ι) (s : ℤ) (m : ℕ) :
    (k D q (D.simpleTorus j + s • D.simpleTorus i) *
      quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m) * simpleKInv D q i =
      ((q ^ D.symmetrizer i) ^ (2 : ℤ)) ^ m •
        (k D q (D.simpleTorus j + (s - 1) • D.simpleTorus i) *
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m) := by
  rw [mul_assoc, quantumDividedPower_e_mul_simpleKInv, mul_smul_comm, ← mul_assoc,
    k_toral_mul_simpleKInv]

/-- Lowering the closed form by `Fᵢ`: the step `s → s + 1`.

In the proof, `keyF` and `keyK` turn the left side into multiples of `K_(s+1) Eᵢ^(r-s)` and
`K_(s-1) Eᵢ^(r-s)`, and `hK3` moves the `δᵣₛ` term to `K_(-(s+1))`. The `K_(s+1)` coefficient
matches `commValue (r+1) (s+1)` by `hGA` and `hδ`, the `K_(s-1)` coefficients cancel by `hAB` and
`hδ`, and the `δᵣₛ` coefficients match by `hite`. -/
private theorem f_mul_commValue_sub (i j : ι) {r s : ℕ} (hsr : s ≤ r)
    (hr : quantumFactorial (q ^ D.symmetrizer i) (r - s + 1) ≠ 0) :
    f D q i * commValue i j (r + 1) s -
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) • (commValue i j (r + 1) s * f D q i) -
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) •
          (commValue i j r s * simpleKInv D q i) =
      commValue (D := D) (q := q) i j (r + 1) (s + 1) := by
  set qi := q ^ D.symmetrizer i
  have hq1 : qi - qi⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero _) hr
  have hq : qi ≠ 0 := ne_zero_of_sub_inv_ne_zero hq1
  obtain ⟨hAB, hGA⟩ := commValue_exponents (D := D) i j hsr hq
  have keyF := f_mul_k_toral_mul_sub (D := D) (q := q) i j s hr
  have keyK := k_toral_mul_dividedPower_mul_simpleKInv (D := D) (q := q) i j s (r - s)
  have hK3 : (if r = s then k D q (-(D.simpleTorus j + (s : ℤ) • D.simpleTorus i)) else 0) *
      simpleKInv D q i =
      if r = s then k D q (-(D.simpleTorus j + ((s : ℤ) + 1) • D.simpleTorus i)) else 0 := by
    split_ifs
    · exact k_neg_toral_mul_simpleKInv i j s
    · exact zero_mul _
  have hne : r + 1 ≠ s := by omega
  rw [commValue, commValue, commValue, show r + 1 - s = r - s + 1 by omega,
    show r + 1 - (s + 1) = r - s by omega]
  simp only [hne, ↓reduceIte, sub_zero, add_left_inj, show q ^ D.symmetrizer i = qi from rfl]
    at keyF hAB hGA ⊢
  rw [hGA, show ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 by push_cast; ring]
  set A := qi ^ ((((r + 1).choose 2 : ℕ) : ℤ) + 3 * ((s.choose 2 : ℕ) : ℤ) +
    (s : ℤ) * (1 + D.cartan i j - ((r + 1 : ℕ) : ℤ)))
  set B := qi ^ (((r.choose 2 : ℕ) : ℤ) + 3 * ((s.choose 2 : ℕ) : ℤ) +
    (s : ℤ) * (1 + D.cartan i j - (r : ℤ)))
  set c := qi ^ (D.cartan i j + 2 * (s : ℤ))
  have hite : (c * B - A * c * (qi ^ ((r - s : ℕ) : ℤ) * (qi ^ (-2 : ℤ)) ^ (r - s))) •
      (if r = s then k D q (-(D.simpleTorus j + ((s : ℤ) + 1) • D.simpleTorus i)) else 0) = 0 := by
    split_ifs with hrs
    · subst hrs; simp only [Nat.sub_self, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
        pow_zero] at hAB ⊢
      rw [← hAB, mul_comm, sub_self, zero_smul]
    · exact smul_zero _
  have hδ : (qi - qi⁻¹) * (qi - qi⁻¹)⁻¹ = 1 := mul_inv_cancel₀ hq1
  simp only [mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub]
  linear_combination (norm := module) ((-1) ^ s * A * (qi - qi⁻¹) ^ (r - s + 1)) • keyF -
    (c * (-1) ^ s * B * (qi - qi⁻¹) ^ (r - s)) • keyK + (c * (-1) ^ s * B) • hK3 +
    (-((-1) ^ s * (qi - qi⁻¹) ^ (r - s) * A * c *
      (qi ^ ((r - s : ℕ) : ℤ) * (qi ^ (-2 : ℤ)) ^ (r - s))) * hδ) •
      (k D q (D.simpleTorus j + ((s : ℤ) + 1) • D.simpleTorus i) *
        quantumDividedPower qi (e D q i) (r - s)) +
    ((-1) ^ s * c * (qi - qi⁻¹) ^ (r - s) * (qi ^ (2 : ℤ)) ^ (r - s) * hAB +
      (-1) ^ s * c * (qi - qi⁻¹) ^ (r - s) * (qi ^ (2 : ℤ)) ^ (r - s) * A *
        qi ^ (-((r - s : ℕ) : ℤ)) * hδ) •
      (k D q (D.simpleTorus j + ((s : ℤ) - 1) • D.simpleTorus i) *
        quantumDividedPower qi (e D q i) (r - s)) +
    (-1) ^ s • hite

/-- The `s = 0` case of the closed form: `[xᵣ, Fⱼ]`. -/
private theorem adStringE_comm_f_eq {i j : ι} (hij : i ≠ j) (r : ℕ)
    (hr : quantumFactorial (q ^ D.symmetrizer i) r ≠ 0) :
    adStringE D q i j r * f D q j - f D q j * adStringE D q i j r =
      ((∏ t ∈ range r, quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - t)) *
        (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹) • commValue i j r 0 := by
  induction r with
  | zero =>
    simp [commValue, e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def]
  | succ r ih =>
    have hr' := quantumFactorial_ne_zero_of_le (Nat.le_succ r) hr
    have h1 : quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) ≠ 0 := by
      exact quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hr
    have hraise := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j) hr
    rw [← adStringE_def, ← adStringE_def] at hraise
    have hEF := (commute_e_f D q hij).eq
    refine smul_right_injective _ h1 ?_
    simp only
    rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← hraise]
    have hcomm : ∀ (c : K) (x : QuantizedEnvelopingAlgebra D q),
        (e D q i * x - c • (x * e D q i)) * f D q j - f D q j * (e D q i * x - c • (x * e D q i)) =
          e D q i * (x * f D q j - f D q j * x) - c • ((x * f D q j - f D q j * x) * e D q i) :=
      fun c x => by
        simpa [sub_eq_zero.mpr hEF] using commutator_twistedComm_left c (e D q i) (f D q j) x
    rw [hcomm, ih hr', mul_smul_comm, smul_mul_assoc, prod_range_succ]
    linear_combination (norm := module)
      ((∏ t ∈ range r, quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - t)) *
        (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹) • e_mul_commValue_zero_sub i j r hr

/-- The closed form of `[s]! [xᵣ, yₛ]` for strings with the same index and `s ≤ r`. -/
private theorem quantumFactorial_smul_adString_comm {i j : ι} (hij : i ≠ j) {r s : ℕ}
    (hsr : s ≤ r) (hr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0) :
    quantumFactorial (q ^ D.symmetrizer i) s •
        (adStringE D q i j r * adStringF D q i j s - adStringF D q i j s * adStringE D q i j r) =
      ((∏ t ∈ range r, quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - t)) *
        (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹) • commValue i j r s := by
  induction s generalizing r with
  | zero =>
    simpa using adStringE_comm_f_eq hij r (quantumFactorial_ne_zero_of_le (Nat.le_succ r) hr)
  | succ s ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
    have hsr' : s ≤ r := by omega
    have hr' := quantumFactorial_ne_zero_of_le (Nat.le_succ _) hr
    have hrec := smul_adStringE_succ_mul_adStringF_succ_sub j hij r s hr'
      (quantumFactorial_ne_zero_of_le (by omega) hr)
    have ih1 := ih (by omega : s ≤ r + 1) hr
    have ih2 := ih hsr' hr'
    have hFl := congrArg (f D q i * ·) ih1
    have hFr := congrArg (· * f D q i) ih1
    have hK := congrArg (· * simpleKInv D q i) ih2
    have hB := f_mul_commValue_sub (D := D) (q := q) i j hsr'
      (quantumFactorial_ne_zero_of_le (by omega) hr)
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, prod_range_succ] at hFl hFr hK hrec
    rw [quantumFactorial_succ, prod_range_succ]
    simp only [smul_sub]
    linear_combination (norm := module) quantumFactorial (q ^ D.symmetrizer i) s • hrec + hFl -
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * (s : ℤ)) • hFr -
      (quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r) *
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * (s : ℤ))) • hK +
      ((∏ t ∈ range r, quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - t)) *
        quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - r) *
        (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹) • hB

/-- The commutator of the top raising and lowering strings with the same index, `n = -aᵢⱼ`:
`[xₙ, yₙ] = (-1)^n qᵢ^(-n) (K_(dⱼhⱼ + n dᵢhᵢ) - K_(-(dⱼhⱼ + n dᵢhᵢ))) / (qⱼ - qⱼ⁻¹)`. -/
theorem adStringE_mul_adStringF_sub {i j : ι} (hij : i ≠ j) {n : ℕ}
    (hn : (n : ℤ) = -D.cartan i j) (hfac : quantumFactorial (q ^ D.symmetrizer i) (n + 1) ≠ 0) :
    adStringE D q i j n * adStringF D q i j n - adStringF D q i j n * adStringE D q i j n =
      ((-1 : K) ^ n * (q ^ D.symmetrizer i) ^ (-(n : ℤ)) *
          (q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹)⁻¹) •
        (k D q (D.simpleTorus j + (n : ℤ) • D.simpleTorus i) -
          k D q (-(D.simpleTorus j + (n : ℤ) • D.simpleTorus i))) := by
  have h := quantumFactorial_smul_adString_comm hij le_rfl hfac
  have hn' := quantumFactorial_ne_zero_of_le (Nat.le_succ n) hfac
  have h2 : 2 * (n.choose 2 : ℤ) = n * (n - 1) := by
    have h := Nat.two_mul_choose_two n
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel] at h
      have h' : (2 * (n + 1).choose 2 : ℤ) = (n + 1) * n := by exact_mod_cast h
      push_cast; linear_combination h'
  have hP : ∏ t ∈ range n, quantumInteger (q ^ D.symmetrizer i) (-D.cartan i j - t) =
      quantumFactorial (q ^ D.symmetrizer i) n := by
    rw [quantumFactorial_def, ← prod_range_reflect]
    refine prod_congr rfl fun t ht => ?_
    have ht : t < n := mem_range.mp ht
    congr 1; omega
  rw [hP, commValue, Nat.sub_self, pow_zero, one_smul, quantumDividedPower_zero, mul_one,
    smul_smul] at h
  simp only [↓reduceIte] at h
  refine smul_right_injective _ hn' (h.trans ?_)
  simp only [smul_smul]
  congr 1
  rw [show ((n.choose 2 : ℕ) : ℤ) + 3 * (n.choose 2 : ℕ) + n * (1 + D.cartan i j - n) = -n by
    linear_combination 2 * h2 + (n : ℤ) * hn]
  ring

/-! ### The quantum Serre combination of `Fᵢ Kᵢ` with the top raising string -/

/-- Lowering `x_(k+1)` by the twisted commutator with `Fᵢ Kᵢ`, when `n = -aᵢⱼ`. -/
theorem adStringE_succ_mul_fK_sub {i j : ι} (hij : i ≠ j) {n k : ℕ}
    (hn : (n : ℤ) = -D.cartan i j) (hk : quantumFactorial (q ^ D.symmetrizer i) (k + 1) ≠ 0) :
    adStringE D q i j (k + 1) * (f D q i * simpleK D q i) -
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * ((n : ℤ) - k - 1)) •
          ((f D q i * simpleK D q i) * adStringE D q i j (k + 1)) =
      -quantumInteger (q ^ D.symmetrizer i) ((n : ℤ) - k) • adStringE D q i j k := by
  have hq : q ^ D.symmetrizer i ≠ 0 := ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero _) hk
  have hlow := congrArg (· * simpleK D q i) (adStringE_succ_mul_f_sub hij k hk)
  have hexp : (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * ((n : ℤ) - k - 1)) *
      (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * ((k + 1 : ℕ) : ℤ)) = 1 := by
    rw [← zpow_add₀ hq, ← zpow_zero (q ^ D.symmetrizer i)]; congr 1; push_cast; omega
  simp only [sub_mul, smul_mul_assoc, mul_assoc, simpleKInv_mul_simpleK, mul_one] at hlow
  rw [mul_assoc (f D q i), simpleK_mul_adStringE, mul_smul_comm, hn]
  rw [hn] at hexp
  simp only [← mul_assoc] at hlow ⊢
  linear_combination (norm := module) hlow +
    (-hexp) • (f D q i * adStringE D q i j (k + 1) * simpleK D q i)

/-- The quantum Serre combination of `Fᵢ Kᵢ` (in the role of `Eᵢ`) with the top raising string
`xₙ`, `n = -aᵢⱼ` (in the role of `Eⱼ`), vanishes. -/
theorem sum_fK_adStringE_eq_zero {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : (n : ℤ) = -D.cartan i j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (n + 1) ≠ 0) :
    ∑ r ∈ range (n + 2), (-1 : K) ^ r •
      (quantumDividedPower (q ^ D.symmetrizer i) (f D q i * simpleK D q i) r *
        adStringE D q i j n *
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i * simpleK D q i) (n + 1 - r)) = 0 := by
  set Z := f D q i * simpleK D q i
  set S : ℕ → QuantizedEnvelopingAlgebra D q := fun r => MulOpposite.unop
    (qCommString (q ^ D.symmetrizer i) (D.cartan i j) (MulOpposite.op Z)
      (MulOpposite.op (adStringE D q i j n)) r)
  have hraise : ∀ r, r ≤ n → S r * Z - (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * (r : ℤ)) •
      (Z * S r) = quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) • S (r + 1) := fun r hr => by
    have h := congrArg MulOpposite.unop (mul_qCommString_sub (a := D.cartan i j)
      (MulOpposite.op Z) (MulOpposite.op (adStringE D q i j n))
      (quantumFactorial_ne_zero_of_le (by omega : r + 1 ≤ n + 1) hfac))
    simpa only [MulOpposite.unop_sub, MulOpposite.unop_smul, MulOpposite.unop_mul,
      MulOpposite.unop_op] using h
  have hne : ∀ r, r ≤ n → quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) ≠ 0 := fun r hr => by
    have h := quantumFactorial_ne_zero_of_le (by omega : r + 1 ≤ n + 1) hfac
    exact quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero h
  have hS : ∀ r, r ≤ n → S r = (-1 : K) ^ r • adStringE D q i j (n - r) := by
    intro r
    induction r with
    | zero => intro _; simp [S]
    | succ r ih =>
      intro hr
      refine smul_right_injective _ (hne r (by omega)) ?_
      simp only
      obtain ⟨k, hk⟩ : ∃ k, n - r = k + 1 := ⟨n - r - 1, by omega⟩
      have hlow := adStringE_succ_mul_fK_sub hij hn
        (quantumFactorial_ne_zero_of_le (by omega : k + 1 ≤ n + 1) hfac)
      rw [show D.cartan i j + 2 * ((n : ℤ) - k - 1) = D.cartan i j + 2 * (r : ℤ) by omega,
        show (n : ℤ) - k = r + 1 by omega] at hlow
      rw [← hraise r (by omega), ih (by omega), hk, show n - (r + 1) = k by omega]
      simp only [smul_mul_assoc, mul_smul_comm] at hlow ⊢
      linear_combination (norm := module) (-1 : K) ^ r • hlow
  have hS1 : S (n + 1) = 0 := by
    refine (smul_eq_zero.mp ((hraise n le_rfl).symm.trans ?_)).resolve_left (hne n le_rfl)
    have hq : q ^ D.symmetrizer i ≠ 0 :=
      ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero _) hfac
    have hZ : Z * e D q j = (q ^ D.symmetrizer i) ^ D.cartan i j • (e D q j * Z) := by
      rw [mul_assoc, simpleK_mul_e, mul_smul_comm, ← mul_assoc, ← (commute_e_f D q hij.symm).eq,
        mul_assoc]
    have hc : (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * (n : ℤ)) *
        (q ^ D.symmetrizer i) ^ D.cartan i j = 1 := by
      rw [← zpow_add₀ hq, show D.cartan i j + 2 * (n : ℤ) + D.cartan i j = 0 by omega, zpow_zero]
    rw [hS n le_rfl, Nat.sub_self, adStringE_zero, smul_mul_assoc, mul_smul_comm, hZ]
    linear_combination (norm := module) (-(-1 : K) ^ n * hc) • (e D q j * Z)
  have hsum := hS1
  simp only [S, qCommString_def, Finset.unop_sum, MulOpposite.unop_smul, MulOpposite.unop_mul,
    unop_quantumDividedPower, MulOpposite.unop_op, show D.cartan i j + ((n + 1 : ℕ) : ℤ) - 1 = 0 by
      push_cast; omega, mul_zero, zpow_zero, mul_one] at hsum
  rw [← hsum]
  exact sum_congr rfl fun r _ => by rw [mul_assoc]

end AdString

end QuantizedEnvelopingAlgebra


end TauCeti
