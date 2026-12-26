/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Relation

/-!
# The braid relations of Lusztig's braid operators in rank two

Let `Tᵢ = braidOperator hgen i` be Lusztig's braid operators on `U = QuantizedEnvelopingAlgebra D q`
and `mᵢⱼ = D.coxeterMatrix i j`. This file proves that the two alternating words
`Tᵢ Tⱼ Tᵢ ⋯` and `Tⱼ Tᵢ Tⱼ ⋯` of length `mᵢⱼ` agree on `Eᵢ`, `Fᵢ`, `Eⱼ` and `Fⱼ`, with exact
scalars, in all four types `A₁ × A₁`, `A₂`, `B₂` and `G₂`. Together with the reduction to
generators in `TauCeti.QuantizedEnvelopingAlgebra.prod_map_braidWord_eq_iff`, this gives the braid
relation for `i, j` whenever every other `l` has `aᵢₗ = aⱼₗ = 0`, in particular for a Cartan datum
with two indices. The braid relation on `Eₗ` and `Fₗ` for a third index `l` linked to `i` or `j`
is not proved here.

Write `xₜ = adStringE D q i j t` for the `t`-th left `q`-adjoint string of `Eᵢ` on `Eⱼ`, so that
`Tᵢ(Eⱼ) = xₙ` with `n = -aᵢⱼ`, and `σ = reverse D q` for the anti-involution of `U` fixing every
`Eₗ` and `Fₗ` and inverting the torus. The argument is uniform:

* `Tᵢ(σ(xₜ)) = x_(n-t)` for `t ≤ n` (`braidOperator_reverse_adStringE`), and the analogous
  identity for the strings of `Fᵢ` on `Fⱼ` with an explicit scalar
  (`braidOperator_reverse_adStringF`); these are exact forms of Heckenberger's Lemma 6.7(b).
* If `aⱼᵢ = -1`, then `Tⱼ` sends `Eᵢ`, `x₁`, `x₂` to `σ(x₁)`, `Eᵢ`, `σ(x₂)`, and similarly on the
  `F` side.
* Chaining these, the alternating word of length `mᵢⱼ - 1` starting with `Tᵢ` (for `A₂`) or `Tⱼ`
  (for `B₂` and `G₂`) sends `Eᵢ, Fᵢ` exactly to `Eⱼ, Fⱼ` or to `Eᵢ, Fᵢ`; in type `G₂` the string
  `x₃` is handled through the raising identity `x₂ Eᵢ - q^(…) Eᵢ x₂ = [3] x₃`. The `F` scalars
  cancel to exactly `1`.
* If a word `P` sends `Eₓ, Fₓ, dₓhₓ` to `E_y, F_y, d_y h_y`, then `P Tₓ` and `T_y P` agree on `Eₓ`
  and `Fₓ`, since `Tₓ(Eₓ) = -FₓKₓ` and `Tₓ(Fₓ) = -Kₓ⁻¹Eₓ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.braidOperator_reverse_adStringE`,
  `TauCeti.QuantizedEnvelopingAlgebra.braidOperator_reverse_adStringF`: `Tᵢ` on the reversed
  adjoint strings.
* `TauCeti.QuantizedEnvelopingAlgebra.prod_map_alternatingWord_of_cartan_eq_neg_one` and its
  `B₂`, `G₂` analogues (`..._of_cartan_eq_neg_two_of_cartan_eq_neg_one`, etc.): the exact rank-two
  identities `TᵢTⱼ(Eᵢ) = Eⱼ`, `TᵢTⱼTᵢ(Eⱼ) = Eⱼ` and `TᵢTⱼTᵢTⱼTᵢ(Eⱼ) = Eⱼ`, with the same for `F`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_braidWord_eq_append_and_eq_cons`: the two words of
  length `mᵢⱼ` are `P Tᵢ` and `T_y P`, where `P` sends `Eᵢ, Fᵢ, dᵢhᵢ` to `E_y, F_y, d_y h_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.prod_map_braidWord_braidOperator_of_eq_or_eq`: the braid
  relation for `i, j` holds on `Eₗ` and `Fₗ` for `l ∈ {i, j}`.
* `TauCeti.QuantizedEnvelopingAlgebra.prod_map_braidWord_braidOperator_eq`: the braid relation for
  `i, j` when every other index is orthogonal to both.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols algebras
  of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, Lemma 6.7(b), Proposition 6.15,
  Corollary 6.16 and Theorem 6.19 (the rank-two words, and the braid relations, up to scalars on
  the generators).
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 39.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Finset MulOpposite
open CoxeterSystem (alternatingWord braidWord)

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- `Tᵢ` sends the reversed raising string `σ(xₜ)` to `x_(n-t)`, for `n = -aᵢⱼ` and `t ≤ n`. -/
theorem braidOperator_reverse_adStringE {i j : ι} {n t : ℕ}
    (hn : (n : ℤ) = -D.cartan i j) (ht : t ≤ n) :
    braidOperator hgen i (reverse D q (adStringE D q i j t)) = adStringE D q i j (n - t) := by
  have hij : i ≠ j := D.ne_of_cartan_ne_two (by omega)
  induction t with
  | zero =>
    rw [adStringE_zero, reverse_e, braidOperator_e_of_ne hgen hij, ← hn, Int.toNat_natCast,
      Nat.sub_zero]
  | succ t ih =>
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 + t := ⟨n - t - 1, by omega⟩
    have hfac : quantumFactorial (q ^ D.symmetrizer i) (t + 1) ≠ 0 :=
      quantumFactorial_ne_zero (hgen i) _
    -- the raising recursion, reversed and pushed through `Tᵢ`
    have hraise := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j) hfac
    rw [← adStringE_def, ← adStringE_def] at hraise
    have h := congrArg (fun x => braidOperator hgen i (reverse D q x)) hraise
    simp only [map_sub, map_smul, reverse_mul, reverse_e, map_mul, braidOperator_e_self,
      ih (by omega), show s + 1 + t - t = s + 1 by omega] at h
    -- the twisted commutator of `x_(s+1)` with `Fᵢ Kᵢ`
    have hlow := adStringE_succ_mul_fK_sub hij (k := s) hn (quantumFactorial_ne_zero (hgen i) _)
    rw [show D.cartan i j + 2 * (((s + 1 + t : ℕ) : ℤ) - s - 1) = D.cartan i j + 2 * (t : ℤ) by
      push_cast; ring, show ((s + 1 + t : ℕ) : ℤ) - s = t + 1 by push_cast; ring] at hlow
    rw [show s + 1 + t - (t + 1) = s by omega]
    refine smul_right_injective _
      (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfac) ?_
    simp only at h ⊢
    rw [← h]
    simp only [mul_neg, neg_mul, smul_neg]
    linear_combination (norm := module) -hlow

/-- `Tᵢ` sends the reversed lowering string `σ(yₜ)` to `(-qᵢ)ⁿ qᵢ^(-2t) y_(n-t)`, for `n = -aᵢⱼ` and
`t ≤ n`. -/
theorem braidOperator_reverse_adStringF {i j : ι} {n t : ℕ}
    (hn : (n : ℤ) = -D.cartan i j) (ht : t ≤ n) :
    braidOperator hgen i (reverse D q (adStringF D q i j t)) =
      ((-q ^ D.symmetrizer i) ^ n * (q ^ D.symmetrizer i) ^ (-2 * (t : ℤ))) •
        adStringF D q i j (n - t) := by
  have hij : i ≠ j := D.ne_of_cartan_ne_two (by omega)
  induction t with
  | zero =>
    rw [adStringF_zero, reverse_f, braidOperator_f_of_ne hgen hij, ← hn, Int.toNat_natCast]
    simp
  | succ t ih =>
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 + t := ⟨n - t - 1, by omega⟩
    have hfac : quantumFactorial (q ^ D.symmetrizer i) (t + 1) ≠ 0 :=
      quantumFactorial_ne_zero (hgen i) _
    have h1 : quantumInteger (q ^ D.symmetrizer i) ((t : ℤ) + 1) ≠ 0 :=
      quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfac
    have hq : q ^ D.symmetrizer i ≠ 0 := (hgen i).ne_zero
    have hraise := mul_qCommString_sub (a := D.cartan i j) (f D q i) (f D q j) hfac
    rw [← adStringF_def, ← adStringF_def] at hraise
    have h := congrArg (fun x => braidOperator hgen i (reverse D q x)) hraise
    simp only [reverse_mul, reverse_f, map_sub, map_smul, map_mul,
      braidOperator_f_self, ih (by omega), show s + 1 + t - t = s + 1 by omega] at h
    set c := (-q ^ D.symmetrizer i) ^ (s + 1 + t) * (q ^ D.symmetrizer i) ^ (-2 * (t : ℤ))
    set Q := (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * (t : ℤ))
    -- `y Kᵢ⁻¹ = Q Kᵢ⁻¹ y`
    have hA : adStringF D q i j (s + 1) * (simpleKInv D q i * e D q i) =
        Q • (simpleKInv D q i * (adStringF D q i j (s + 1) * e D q i)) :=
      adStringF_mul_simpleKInv_mul i j (s + 1) (e D q i) hq (by push_cast; omega)
    -- `y Eᵢ - Eᵢ y = -[t+1] y₀ Kᵢ`
    have hB : simpleKInv D q i * (adStringF D q i j (s + 1) * e D q i) -
        simpleKInv D q i * (e D q i * adStringF D q i j (s + 1)) =
        -quantumInteger (q ^ D.symmetrizer i) ((t : ℤ) + 1) •
          (simpleKInv D q i * (adStringF D q i j s * simpleK D q i)) := by
      have hlow := adStringF_succ_mul_e_sub hij s (quantumFactorial_ne_zero (hgen i) _)
      rw [show -D.cartan i j - s = (t : ℤ) + 1 by omega] at hlow
      rw [← mul_sub, hlow, mul_smul_comm]
    -- `Kᵢ⁻¹ y₀ Kᵢ = qᵢ^(aᵢⱼ + 2s) y₀`
    have hC := simpleKInv_mul_adStringF_mul_simpleK (D := D) (q := q) i j s
    have hscal : c * Q * (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * (s : ℤ)) =
        (-q ^ D.symmetrizer i) ^ (s + 1 + t) *
          (q ^ D.symmetrizer i) ^ (-2 * ((t + 1 : ℕ) : ℤ)) := by
      simp only [c, Q, mul_assoc, ← zpow_add₀ hq]
      congr 2; push_cast; omega
    rw [show s + 1 + t - (t + 1) = s by omega, ← hscal]
    refine smul_right_injective _ h1 ?_
    simp only at h ⊢
    rw [← h]
    simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, smul_neg, mul_assoc] at hA ⊢
    rw [hA]
    linear_combination (norm := module) (-(c * Q)) • hB + (c * Q * quantumInteger
      (q ^ D.symmetrizer i) ((t : ℤ) + 1)) • hC

/-! ### The operator `Tⱼ` on the strings of `i` over `j` when `aⱼᵢ = -1` -/

section CartanNegOne

variable {i j : ι}

/-- If `aⱼᵢ = -1`, then `Tⱼ(Eᵢ) = σ(x₁)` for the raising string `x₁` of `i` over `j`. -/
theorem braidOperator_e_eq_reverse_adStringE (h : D.cartan j i = -1) :
    braidOperator hgen j (e D q i) = reverse D q (adStringE D q i j 1) := by
  have hij : i ≠ j := (D.ne_of_cartan_ne_two (by omega)).symm
  rw [braidOperator_e_of_ne hgen hij.symm, h, show (- -1 : ℤ).toNat = 1 by norm_num,
    adStringE_one_eq_reverse (hgen _).sub_inv_ne_zero (hgen _).sub_inv_ne_zero]

/-- If `aⱼᵢ = -1`, then `Tⱼ(x₁) = Eᵢ` for the raising string `x₁` of `i` over `j`. -/
theorem braidOperator_adStringE_one (h : D.cartan j i = -1) :
    braidOperator hgen j (adStringE D q i j 1) = e D q i := by
  rw [← reverse_reverse D q (adStringE D q i j 1), 
    ← adStringE_one_eq_reverse (hgen _).sub_inv_ne_zero (hgen _).sub_inv_ne_zero,
    braidOperator_reverse_adStringE hgen (n := 1) (by omega) le_rfl,
    Nat.sub_self, adStringE_zero]

/-- If `aⱼᵢ = -1`, then `Tⱼ(x₂) = σ(x₂)` for the raising string `x₂` of `i` over `j`. -/
theorem braidOperator_adStringE_two (h : D.cartan j i = -1) :
    braidOperator hgen j (adStringE D q i j 2) = reverse D q (adStringE D q i j 2) := by
  have hfac : quantumFactorial (q ^ D.symmetrizer i) (1 + 1) ≠ 0 :=
    quantumFactorial_ne_zero (hgen i) _
  have hraise := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j) hfac
  rw [← adStringE_def, ← adStringE_def] at hraise
  have h2 := congrArg (braidOperator hgen j) hraise
  have h3 := congrArg (reverse D q) hraise
  simp only [map_sub, map_smul, map_mul, braidOperator_e_eq_reverse_adStringE hgen h,
    braidOperator_adStringE_one hgen h, reverse_mul, reverse_e] at h2 h3
  refine smul_right_injective _ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfac) ?_
  simp only [Nat.cast_one] at h2 h3 ⊢
  rw [← h2, ← h3]

/-- If `aⱼᵢ = -1`, then `Tⱼ(Fᵢ) = -qⱼ σ(y₁)` for the lowering string `y₁` of `i` over `j`. -/
theorem braidOperator_f_eq_reverse_adStringF (h : D.cartan j i = -1) :
    braidOperator hgen j (f D q i) =
      (-q ^ D.symmetrizer j) • reverse D q (adStringF D q i j 1) := by
  have hij : i ≠ j := (D.ne_of_cartan_ne_two (by omega)).symm
  rw [braidOperator_f_of_ne hgen hij.symm, h, show (- -1 : ℤ).toNat = 1 by norm_num, pow_one,
    adStringF_one_eq_reverse (hgen _).sub_inv_ne_zero (hgen _).sub_inv_ne_zero]

/-- If `aⱼᵢ = -1`, then `Tⱼ(y₁) = -qⱼ⁻¹ Fᵢ` for the lowering string `y₁` of `i` over `j`. -/
theorem braidOperator_adStringF_one (h : D.cartan j i = -1) :
    braidOperator hgen j (adStringF D q i j 1) = (-(q ^ D.symmetrizer j)⁻¹) • f D q i := by
  rw [← reverse_reverse D q (adStringF D q i j 1), 
    ← adStringF_one_eq_reverse (hgen _).sub_inv_ne_zero (hgen _).sub_inv_ne_zero,
    braidOperator_reverse_adStringF hgen (n := 1) (by omega) le_rfl,
    Nat.sub_self, adStringF_zero]
  congr 1
  have hq : q ^ D.symmetrizer j ≠ 0 := (hgen j).ne_zero
  push_cast [neg_mul, zpow_neg]
  field_simp

/-- If `aⱼᵢ = -1`, then `Tⱼ(y₂) = σ(y₂)` for the lowering string `y₂` of `i` over `j`. -/
theorem braidOperator_adStringF_two (h : D.cartan j i = -1) :
    braidOperator hgen j (adStringF D q i j 2) = reverse D q (adStringF D q i j 2) := by
  have hq : q ^ D.symmetrizer j ≠ 0 := (hgen j).ne_zero
  have hfac : quantumFactorial (q ^ D.symmetrizer i) (1 + 1) ≠ 0 :=
    quantumFactorial_ne_zero (hgen i) _
  have hraise := mul_qCommString_sub (a := D.cartan i j) (f D q i) (f D q j) hfac
  rw [← adStringF_def, ← adStringF_def] at hraise
  have h2 := congrArg (braidOperator hgen j) hraise
  have h3 := congrArg (reverse D q) hraise
  simp only [map_sub, map_smul, map_mul, braidOperator_f_eq_reverse_adStringF hgen h,
    braidOperator_adStringF_one hgen h, reverse_mul,
    reverse_f, smul_mul_smul_comm, mul_neg, neg_mul, neg_neg, mul_inv_cancel₀ hq,
    inv_mul_cancel₀ hq, one_smul] at h2 h3
  refine smul_right_injective _ (quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfac) ?_
  simp only [Nat.cast_one] at h2 h3 ⊢
  rw [← h2, ← h3]

end CartanNegOne

/-! ### The rank-two identities -/

section Chains

variable {i j : ι}

/-- `Tᵢ(σ(xₜ))` for a concrete `n = -aᵢⱼ`, with the subtraction evaluated. -/
private theorem rev_e {n : ℕ} (hn : (n : ℤ) = -D.cartan i j) (t u : ℕ)
    (htu : t + u = n) :
    braidOperator hgen i (reverse D q (adStringE D q i j t)) = adStringE D q i j u := by
  rw [braidOperator_reverse_adStringE hgen hn (by omega), show n - t = u by omega]

private theorem rev_f {n : ℕ} (hn : (n : ℤ) = -D.cartan i j) (t u : ℕ)
    (htu : t + u = n) :
    braidOperator hgen i (reverse D q (adStringF D q i j t)) =
      ((-q ^ D.symmetrizer i) ^ n * (q ^ D.symmetrizer i) ^ (-2 * (t : ℤ))) •
        adStringF D q i j u := by
  rw [braidOperator_reverse_adStringF hgen hn (by omega), show n - t = u by omega]

private theorem e_eq {n : ℕ} (hn : (n : ℤ) = -D.cartan i j) :
    braidOperator hgen i (e D q j) = adStringE D q i j n := by
  have hij : i ≠ j := D.ne_of_cartan_ne_two (by omega)
  rw [braidOperator_e_of_ne hgen hij, ← hn, Int.toNat_natCast]

private theorem f_eq {n : ℕ} (hn : (n : ℤ) = -D.cartan i j) :
    braidOperator hgen i (f D q j) = (-q ^ D.symmetrizer i) ^ n • adStringF D q i j n := by
  have hij : i ≠ j := D.ne_of_cartan_ne_two (by omega)
  rw [braidOperator_f_of_ne hgen hij, ← hn, Int.toNat_natCast]

/-- Type `A₂`: if `aᵢⱼ = aⱼᵢ = -1`, then `TᵢTⱼ(Eᵢ) = Eⱼ`. -/
private theorem chain_e_one (h1 : D.cartan i j = -1) (h2 : D.cartan j i = -1) :
    braidOperator hgen i (braidOperator hgen j (e D q i)) = e D q j := by
  rw [braidOperator_e_eq_reverse_adStringE hgen h2, rev_e hgen (n := 1) (by omega)
    1 0 rfl, adStringE_zero]

private theorem chain_f_one (h1 : D.cartan i j = -1) (h2 : D.cartan j i = -1) :
    braidOperator hgen i (braidOperator hgen j (f D q i)) = f D q j := by
  have hd : D.symmetrizer i = D.symmetrizer j := by
    have := D.symmetrizer_mul_cartan i j; rw [h1, h2] at this; omega
  have hn : ((1 : ℕ) : ℤ) = -D.cartan i j := by omega
  rw [braidOperator_f_eq_reverse_adStringF hgen h2]
  simp only [map_smul, rev_f hgen hn 1 0 rfl, adStringF_zero, smul_smul, ← hd]
  convert one_smul K (f D q j) using 2
  have hq := (hgen i).ne_zero
  push_cast [neg_mul, zpow_neg]
  field_simp

/-- Type `B₂`, short `i`: if `aᵢⱼ = -2` and `aⱼᵢ = -1`, then `TᵢTⱼTᵢ(Eⱼ) = Eⱼ`. -/
private theorem chain_e_two_short (h1 : D.cartan i j = -2)
    (h2 : D.cartan j i = -1) :
    braidOperator hgen i (braidOperator hgen j (braidOperator hgen i (e D q j))) = e D q j := by
  have hn : ((2 : ℕ) : ℤ) = -D.cartan i j := by omega
  rw [e_eq hgen hn, braidOperator_adStringE_two hgen h2, rev_e hgen hn 2 0 rfl,
    adStringE_zero]

private theorem chain_f_two_short (h1 : D.cartan i j = -2)
    (h2 : D.cartan j i = -1) :
    braidOperator hgen i (braidOperator hgen j (braidOperator hgen i (f D q j))) = f D q j := by
  have hn : ((2 : ℕ) : ℤ) = -D.cartan i j := by omega
  rw [f_eq hgen hn]
  simp only [map_smul, braidOperator_adStringF_two hgen h2, rev_f hgen hn 2 0 rfl,
    adStringF_zero, smul_smul]
  convert one_smul K (f D q j) using 2
  have hq := (hgen i).ne_zero
  push_cast [neg_mul, zpow_neg]
  field_simp

/-- Type `B₂`, long `i`: if `aᵢⱼ = -1` and `aⱼᵢ = -2`, then `TᵢTⱼTᵢ(Eⱼ) = Eⱼ`. -/
private theorem chain_e_two_long (h1 : D.cartan i j = -1)
    (h2 : D.cartan j i = -2) :
    braidOperator hgen i (braidOperator hgen j (braidOperator hgen i (e D q j))) = e D q j := by
  have hn : ((2 : ℕ) : ℤ) = -D.cartan j i := by omega
  rw [e_eq hgen (n := 1) (by omega),
    adStringE_one_eq_reverse (hgen j).sub_inv_ne_zero (hgen i).sub_inv_ne_zero,
    rev_e hgen hn 1 1 rfl, braidOperator_adStringE_one hgen h1]

private theorem chain_f_two_long (h1 : D.cartan i j = -1)
    (h2 : D.cartan j i = -2) :
    braidOperator hgen i (braidOperator hgen j (braidOperator hgen i (f D q j))) = f D q j := by
  have hn : ((2 : ℕ) : ℤ) = -D.cartan j i := by omega
  rw [f_eq hgen (n := 1) (by omega),
    adStringF_one_eq_reverse (hgen j).sub_inv_ne_zero (hgen i).sub_inv_ne_zero]
  simp only [map_smul, rev_f hgen hn 1 1 rfl, braidOperator_adStringF_one hgen h1, smul_smul]
  convert one_smul K (f D q j) using 2
  have hqi := (hgen i).ne_zero
  have hqj := (hgen j).ne_zero
  push_cast [neg_mul, zpow_neg]
  field_simp

/-- Type `G₂`, short `i`: if `aᵢⱼ = -3` and `aⱼᵢ = -1`, then `TᵢTⱼTᵢTⱼTᵢ(Eⱼ) = Eⱼ`. -/
private theorem chain_e_three_short (h1 : D.cartan i j = -3)
    (h2 : D.cartan j i = -1) :
    braidOperator hgen i (braidOperator hgen j (braidOperator hgen i (braidOperator hgen j
      (braidOperator hgen i (e D q j))))) = e D q j := by
  have hn : ((3 : ℕ) : ℤ) = -D.cartan i j := by omega
  have hfac : quantumFactorial (q ^ D.symmetrizer i) (2 + 1) ≠ 0 :=
    quantumFactorial_ne_zero (hgen i) _
  have h3 : quantumInteger (q ^ D.symmetrizer i) ((2 : ℕ) + 1) ≠ 0 :=
    quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfac
  have hraise := mul_qCommString_sub (a := D.cartan i j) (e D q i) (e D q j) hfac
  rw [← adStringE_def, ← adStringE_def] at hraise
  -- `[3] TⱼTᵢTⱼ(x₃) = σ([3] x₃)`
  have hA := congrArg (fun z => braidOperator hgen j (braidOperator hgen i
    (braidOperator hgen j z))) hraise
  have hB := congrArg (reverse D q) hraise
  simp only [map_sub, map_smul, map_mul, braidOperator_e_eq_reverse_adStringE hgen h2,
    braidOperator_adStringE_two hgen h2, rev_e hgen hn 1 2 rfl,
    rev_e hgen hn 2 1 rfl, braidOperator_adStringE_one hgen h2,
    reverse_mul, reverse_e] at hA hB
  have hC : braidOperator hgen j (braidOperator hgen i (braidOperator hgen j
      (adStringE D q i j 3))) = reverse D q (adStringE D q i j 3) := by
    exact smul_right_injective _ h3 (hA.symm.trans hB)
  rw [e_eq hgen hn, hC, rev_e hgen hn 3 0 rfl, adStringE_zero]

private theorem chain_f_three_short (h1 : D.cartan i j = -3)
    (h2 : D.cartan j i = -1) :
    braidOperator hgen i (braidOperator hgen j (braidOperator hgen i (braidOperator hgen j
      (braidOperator hgen i (f D q j))))) = f D q j := by
  have hn : ((3 : ℕ) : ℤ) = -D.cartan i j := by omega
  have hqi := (hgen i).ne_zero
  have hqj := (hgen j).ne_zero
  have hfac : quantumFactorial (q ^ D.symmetrizer i) (2 + 1) ≠ 0 :=
    quantumFactorial_ne_zero (hgen i) _
  have h3 : quantumInteger (q ^ D.symmetrizer i) ((2 : ℕ) + 1) ≠ 0 :=
    quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfac
  have hraise := mul_qCommString_sub (a := D.cartan i j) (f D q i) (f D q j) hfac
  rw [← adStringF_def, ← adStringF_def] at hraise
  have hA := congrArg (fun z => braidOperator hgen j (braidOperator hgen i
    (braidOperator hgen j z))) hraise
  have hB := congrArg (reverse D q) hraise
  simp only [map_sub, map_smul, map_mul, braidOperator_f_eq_reverse_adStringF hgen h2,
    braidOperator_adStringF_two hgen h2, rev_f hgen hn 1 2 rfl,
    rev_f hgen hn 2 1 rfl, braidOperator_adStringF_one hgen h2,
    reverse_mul, reverse_f, smul_mul_assoc, mul_smul_comm, smul_smul,
    Nat.reduceAdd] at hA hB
  set c₁ := (-q ^ D.symmetrizer i) ^ 3 * (q ^ D.symmetrizer i) ^ (-2 * ((1 : ℕ) : ℤ))
  set c₂ := (-q ^ D.symmetrizer i) ^ 3 * (q ^ D.symmetrizer i) ^ (-2 * ((2 : ℕ) : ℤ))
  have hC : braidOperator hgen j (braidOperator hgen i (braidOperator hgen j
      (adStringF D q i j 3))) = (c₁ * c₂) • reverse D q (adStringF D q i j 3) := by
    refine smul_right_injective _ h3 ?_
    simp only
    refine hA.symm.trans ?_
    rw [smul_comm, ← hB]
    match_scalars <;> field_simp
  rw [f_eq hgen hn]
  simp only [map_smul, hC, rev_f hgen hn 3 0 rfl, adStringF_zero, smul_smul]
  convert one_smul K (f D q j) using 2
  simp only [c₁, c₂]
  push_cast [neg_mul, zpow_neg]
  field_simp

/-- Type `G₂`, long `i`: if `aᵢⱼ = -1` and `aⱼᵢ = -3`, then `TᵢTⱼTᵢTⱼTᵢ(Eⱼ) = Eⱼ`. -/
private theorem chain_e_three_long (h1 : D.cartan i j = -1)
    (h2 : D.cartan j i = -3) :
    braidOperator hgen i (braidOperator hgen j (braidOperator hgen i (braidOperator hgen j
      (braidOperator hgen i (e D q j))))) = e D q j := by
  have hn : ((3 : ℕ) : ℤ) = -D.cartan j i := by omega
  rw [e_eq hgen (n := 1) (by omega),
    adStringE_one_eq_reverse (hgen j).sub_inv_ne_zero (hgen i).sub_inv_ne_zero,
    rev_e hgen hn 1 2 rfl, braidOperator_adStringE_two hgen h1,
    rev_e hgen hn 2 1 rfl, braidOperator_adStringE_one hgen h1]

private theorem chain_f_three_long (h1 : D.cartan i j = -1)
    (h2 : D.cartan j i = -3) :
    braidOperator hgen i (braidOperator hgen j (braidOperator hgen i (braidOperator hgen j
      (braidOperator hgen i (f D q j))))) = f D q j := by
  have hn : ((3 : ℕ) : ℤ) = -D.cartan j i := by omega
  rw [f_eq hgen (n := 1) (by omega),
    adStringF_one_eq_reverse (hgen j).sub_inv_ne_zero (hgen i).sub_inv_ne_zero]
  simp only [map_smul, rev_f hgen hn 1 2 rfl, braidOperator_adStringF_two hgen h1,
    rev_f hgen hn 2 1 rfl, braidOperator_adStringF_one hgen h1, smul_smul]
  convert one_smul K (f D q j) using 2
  have hqi := (hgen i).ne_zero
  have hqj := (hgen j).ne_zero
  push_cast [neg_mul, zpow_neg]
  field_simp

end Chains

/-! ### The rank-two identities as words -/

section Words

variable {i j : ι}

/-- Type `A₂`: if `aᵢⱼ = aⱼᵢ = -1`, then `TᵢTⱼ` sends `Eᵢ` to `Eⱼ` and `Fᵢ` to `Fⱼ`, exactly. -/
theorem prod_map_alternatingWord_of_cartan_eq_neg_one (h1 : D.cartan i j = -1)
    (h2 : D.cartan j i = -1) :
    ((alternatingWord i j 2).map (braidOperator hgen)).prod (e D q i) = e D q j ∧
      ((alternatingWord i j 2).map (braidOperator hgen)).prod (f D q i) = f D q j := by
  -- `alternatingWord` unfolds to the explicit list
  change ([i, j].map (braidOperator hgen)).prod (e D q i) = e D q j ∧
    ([i, j].map (braidOperator hgen)).prod (f D q i) = f D q j
  simpa [AlgEquiv.mul_apply] using ⟨chain_e_one hgen h1 h2, chain_f_one hgen h1 h2⟩

/-- Type `B₂` with `i` short: if `aᵢⱼ = -2` and `aⱼᵢ = -1`, then `TᵢTⱼTᵢ` fixes `Eⱼ` and `Fⱼ`,
exactly. -/
theorem prod_map_alternatingWord_of_cartan_eq_neg_two_of_cartan_eq_neg_one
    (h1 : D.cartan i j = -2) (h2 : D.cartan j i = -1) :
    ((alternatingWord j i 3).map (braidOperator hgen)).prod (e D q j) = e D q j ∧
      ((alternatingWord j i 3).map (braidOperator hgen)).prod (f D q j) = f D q j := by
  -- `alternatingWord` unfolds to the explicit list
  change ([i, j, i].map (braidOperator hgen)).prod (e D q j) = e D q j ∧
    ([i, j, i].map (braidOperator hgen)).prod (f D q j) = f D q j
  simpa [AlgEquiv.mul_apply] using ⟨chain_e_two_short hgen h1 h2, chain_f_two_short hgen h1 h2⟩

/-- Type `B₂` with `i` long: if `aᵢⱼ = -1` and `aⱼᵢ = -2`, then `TᵢTⱼTᵢ` fixes `Eⱼ` and `Fⱼ`,
exactly. -/
theorem prod_map_alternatingWord_of_cartan_eq_neg_one_of_cartan_eq_neg_two
    (h1 : D.cartan i j = -1) (h2 : D.cartan j i = -2) :
    ((alternatingWord j i 3).map (braidOperator hgen)).prod (e D q j) = e D q j ∧
      ((alternatingWord j i 3).map (braidOperator hgen)).prod (f D q j) = f D q j := by
  -- `alternatingWord` unfolds to the explicit list
  change ([i, j, i].map (braidOperator hgen)).prod (e D q j) = e D q j ∧
    ([i, j, i].map (braidOperator hgen)).prod (f D q j) = f D q j
  simpa [AlgEquiv.mul_apply] using ⟨chain_e_two_long hgen h1 h2, chain_f_two_long hgen h1 h2⟩

/-- Type `G₂` with `i` short: if `aᵢⱼ = -3` and `aⱼᵢ = -1`, then `TᵢTⱼTᵢTⱼTᵢ` fixes `Eⱼ` and `Fⱼ`,
exactly. -/
theorem prod_map_alternatingWord_of_cartan_eq_neg_three_of_cartan_eq_neg_one
    (h1 : D.cartan i j = -3) (h2 : D.cartan j i = -1) :
    ((alternatingWord j i 5).map (braidOperator hgen)).prod (e D q j) = e D q j ∧
      ((alternatingWord j i 5).map (braidOperator hgen)).prod (f D q j) = f D q j := by
  -- `alternatingWord` unfolds to the explicit list
  change ([i, j, i, j, i].map (braidOperator hgen)).prod (e D q j) = e D q j ∧
    ([i, j, i, j, i].map (braidOperator hgen)).prod (f D q j) = f D q j
  simpa [AlgEquiv.mul_apply] using
    ⟨chain_e_three_short hgen h1 h2, chain_f_three_short hgen h1 h2⟩

/-- Type `G₂` with `i` long: if `aᵢⱼ = -1` and `aⱼᵢ = -3`, then `TᵢTⱼTᵢTⱼTᵢ` fixes `Eⱼ` and `Fⱼ`,
exactly. -/
theorem prod_map_alternatingWord_of_cartan_eq_neg_one_of_cartan_eq_neg_three
    (h1 : D.cartan i j = -1) (h2 : D.cartan j i = -3) :
    ((alternatingWord j i 5).map (braidOperator hgen)).prod (e D q j) = e D q j ∧
      ((alternatingWord j i 5).map (braidOperator hgen)).prod (f D q j) = f D q j := by
  -- `alternatingWord` unfolds to the explicit list
  change ([i, j, i, j, i].map (braidOperator hgen)).prod (e D q j) = e D q j ∧
    ([i, j, i, j, i].map (braidOperator hgen)).prod (f D q j) = f D q j
  simpa [AlgEquiv.mul_apply] using
    ⟨chain_e_three_long hgen h1 h2, chain_f_three_long hgen h1 h2⟩

end Words

/-! ### The braid relations on `Eᵢ`, `Fᵢ`, `Eⱼ`, `Fⱼ` -/

section Braid

variable {i j : ι}

/-- If a word `P` in the braid operators sends `Eₓ` and `Fₓ` to `E_y` and `F_y`, and the same word
in the simple reflections sends `dₓhₓ` to `d_y h_y`, then `P Tₓ` and `T_y P` agree on `Eₓ` and
`Fₓ`. -/
private theorem shift (P : List ι) (x y : ι)
    (he : (P.map (braidOperator hgen)).prod (e D q x) = e D q y)
    (hf : (P.map (braidOperator hgen)).prod (f D q x) = f D q y)
    (hk : (P.map D.coreflection).prod (D.simpleTorus x) = D.simpleTorus y) :
    ((P ++ [x]).map (braidOperator hgen)).prod (e D q x) =
        ((y :: P).map (braidOperator hgen)).prod (e D q x) ∧
      ((P ++ [x]).map (braidOperator hgen)).prod (f D q x) =
        ((y :: P).map (braidOperator hgen)).prod (f D q x) := by
  have hk₁ := list_prod_map_k (braidOperator_generator hgen) P (D.simpleTorus x)
  have hk₂ := list_prod_map_k (braidOperator_generator hgen) P (-D.simpleTorus x)
  rw [hk] at hk₁
  rw [map_neg, hk] at hk₂
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one, AlgEquiv.mul_apply, braidOperator_e_self, braidOperator_f_self,
    map_neg, map_mul, he, hf, simpleK_def, simpleKInv_def, hk₁, hk₂]
  exact ⟨trivial, trivial⟩

/-- The case `i ≠ j`, `aᵢⱼ aⱼᵢ < 4` of `exists_braidWord_eq_append_and_eq_cons`, type by type. -/
private theorem exists_braidWord_of_lt_four (hij : i ≠ j)
    (h4 : D.cartan i j * D.cartan j i < 4) :
    ∃ (P : List ι) (y : ι), braidWord D.coxeterMatrix j i = P ++ [i] ∧
      braidWord D.coxeterMatrix i j = y :: P ∧
      (P.map (braidOperator hgen)).prod (e D q i) = e D q y ∧
      (P.map (braidOperator hgen)).prod (f D q i) = f D q y ∧
      (P.map D.coreflection).prod (D.simpleTorus i) = D.simpleTorus y ∧
      D.symmetrizer i = D.symmetrizer y := by
  have hM : D.coxeterMatrix i j = coxeterOrder (D.cartan i j * D.cartan j i) :=
    coxeterMatrixOfGeneralizedCartanMatrix_apply_of_lt_four _ hij h4
  have hM' : D.coxeterMatrix j i = coxeterOrder (D.cartan i j * D.cartan j i) := by
    rw [D.coxeterMatrix.symmetric, hM]
  simp only [braidWord, hM, hM']
  -- In each case `mᵢⱼ = coxeterOrder (aᵢⱼ aⱼᵢ)` is evaluated, and the words
  -- `alternatingWord j i m = P ++ [i]` and `alternatingWord i j m = y :: P` agree with the given
  -- lists by unfolding `alternatingWord`.
  rcases D.cartan_pair_cases_of_mul_lt_four h4 with
    ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · -- `A₁ × A₁`, `m = 2`: the words `[j, i]` and `[i, j]`
    rw [show D.cartan i j * D.cartan j i = 0 by rw [ha, hb]; norm_num, coxeterOrder_zero]
    refine ⟨[j], i, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · exact list_prod_map_e_of_cartan_eq_zero (braidOperator_generator hgen) (by simpa using hb)
    · exact list_prod_map_f_of_cartan_eq_zero (braidOperator_generator hgen) (by simpa using hb)
    · simp [D.coreflection_simpleTorus, hb]
  · -- `A₂`, `m = 3`: the words `[i, j, i]` and `[j, i, j]`
    rw [show D.cartan i j * D.cartan j i = 1 by rw [ha, hb]; norm_num, coxeterOrder_one]
    refine ⟨[i, j], j, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_one hgen ha hb).1
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_one hgen ha hb).2
    · simp [mul_apply_eq_comp, D.coreflection_simpleTorus, ha, hb]; module
    · have h := D.symmetrizer_mul_cartan i j
      rw [ha, hb] at h
      omega
  · -- `B₂` with `i` short, `m = 4`: the words `[j, i, j, i]` and `[i, j, i, j]`
    rw [show D.cartan i j * D.cartan j i = 2 by rw [ha, hb]; norm_num, coxeterOrder_two]
    refine ⟨[j, i, j], i, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_one_of_cartan_eq_neg_two hgen hb ha).1
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_one_of_cartan_eq_neg_two hgen hb ha).2
    · simp [mul_apply_eq_comp, D.coreflection_simpleTorus, ha, hb]; module
  · -- `B₂` with `i` long, `m = 4`
    rw [show D.cartan i j * D.cartan j i = 2 by rw [ha, hb]; norm_num, coxeterOrder_two]
    refine ⟨[j, i, j], i, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_two_of_cartan_eq_neg_one hgen hb ha).1
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_two_of_cartan_eq_neg_one hgen hb ha).2
    · simp [mul_apply_eq_comp, D.coreflection_simpleTorus, ha, hb]; module
  · -- `G₂` with `i` short, `m = 6`: the words `[j, i, j, i, j, i]` and `[i, j, i, j, i, j]`
    rw [show D.cartan i j * D.cartan j i = 3 by rw [ha, hb]; norm_num, coxeterOrder_three]
    refine ⟨[j, i, j, i, j], i, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_one_of_cartan_eq_neg_three hgen hb ha).1
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_one_of_cartan_eq_neg_three hgen hb ha).2
    · simp [mul_apply_eq_comp, D.coreflection_simpleTorus, ha, hb]; module
  · -- `G₂` with `i` long, `m = 6`
    rw [show D.cartan i j * D.cartan j i = 3 by rw [ha, hb]; norm_num, coxeterOrder_three]
    refine ⟨[j, i, j, i, j], i, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_three_of_cartan_eq_neg_one hgen hb ha).1
    · exact (prod_map_alternatingWord_of_cartan_eq_neg_three_of_cartan_eq_neg_one hgen hb ha).2
    · simp [mul_apply_eq_comp, D.coreflection_simpleTorus, ha, hb]; module

/-- **The rank-two braid words differ by a conjugation.** If `mᵢⱼ` is finite, the two alternating
words of length `mᵢⱼ` are `P Tᵢ` and `T_y P` for one word `P` of length `mᵢⱼ - 1` and an index
`y`, equal to `j` in type `A₂` and to `i` otherwise. The word `P` sends `Eᵢ` and `Fᵢ`
exactly to `E_y` and `F_y`, the same word in the simple reflections sends `dᵢhᵢ` to `d_y h_y`, and
`dᵢ = d_y`. -/
theorem exists_braidWord_eq_append_and_eq_cons (hm : D.coxeterMatrix i j ≠ 0) :
    ∃ (P : List ι) (y : ι), braidWord D.coxeterMatrix j i = P ++ [i] ∧
      braidWord D.coxeterMatrix i j = y :: P ∧
      (P.map (braidOperator hgen)).prod (e D q i) = e D q y ∧
      (P.map (braidOperator hgen)).prod (f D q i) = f D q y ∧
      (P.map D.coreflection).prod (D.simpleTorus i) = D.simpleTorus y ∧
      D.symmetrizer i = D.symmetrizer y := by
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨[], i, by simp [braidWord, alternatingWord], by simp [braidWord, alternatingWord],
      by simp, by simp, by simp, rfl⟩
  · refine exists_braidWord_of_lt_four hgen hij ?_
    by_contra! h
    exact hm (coxeterMatrixOfGeneralizedCartanMatrix_apply_of_four_le _ hij h)

/-- The braid relation for `i, j` with `mᵢⱼ` finite holds on `Eᵢ` and `Fᵢ`. -/
private theorem braidWord_left (hm : D.coxeterMatrix i j ≠ 0) :
    ((braidWord D.coxeterMatrix j i).map (braidOperator hgen)).prod (e D q i) =
        ((braidWord D.coxeterMatrix i j).map (braidOperator hgen)).prod (e D q i) ∧
      ((braidWord D.coxeterMatrix j i).map (braidOperator hgen)).prod (f D q i) =
        ((braidWord D.coxeterMatrix i j).map (braidOperator hgen)).prod (f D q i) := by
  obtain ⟨P, y, hP, hP', he, hf, hk, -⟩ := exists_braidWord_eq_append_and_eq_cons hgen hm
  rw [hP, hP']
  exact shift hgen P i y he hf hk

/-- **The braid relations on the rank-two generators.** For any `i` and `j`, the two alternating
words of length `mᵢⱼ` in the braid operators `Tᵢ` and `Tⱼ` agree on `Eₗ` and `Fₗ` for `l = i` and
`l = j`. -/
theorem prod_map_braidWord_braidOperator_of_eq_or_eq {i j l : ι} (hl : l = i ∨ l = j) :
    ((braidWord D.coxeterMatrix i j).map (braidOperator hgen)).prod (e D q l) =
        ((braidWord D.coxeterMatrix j i).map (braidOperator hgen)).prod (e D q l) ∧
      ((braidWord D.coxeterMatrix i j).map (braidOperator hgen)).prod (f D q l) =
        ((braidWord D.coxeterMatrix j i).map (braidOperator hgen)).prod (f D q l) := by
  by_cases hm : D.coxeterMatrix i j = 0
  · simp only [braidWord, hm, D.coxeterMatrix.symmetric j i]
    exact ⟨rfl, rfl⟩
  rcases hl with rfl | rfl
  · exact ⟨(braidWord_left hgen hm).1.symm, (braidWord_left hgen hm).2.symm⟩
  · exact braidWord_left hgen (by rwa [D.coxeterMatrix.symmetric])

/-- **The braid relation in rank two.** If every `l ∉ {i, j}` has `aᵢₗ = aⱼₗ = 0` (for example if
`i` and `j` are the only two indices), then the braid operators satisfy the braid relation
`Tᵢ Tⱼ Tᵢ ⋯ = Tⱼ Tᵢ Tⱼ ⋯` with `mᵢⱼ` factors on each side. -/
theorem prod_map_braidWord_braidOperator_eq {i j : ι}
    (h : ∀ l, l ≠ i → l ≠ j → D.cartan i l = 0 ∧ D.cartan j l = 0) :
    ((braidWord D.coxeterMatrix i j).map (braidOperator hgen)).prod =
      ((braidWord D.coxeterMatrix j i).map (braidOperator hgen)).prod := by
  refine (prod_map_braidWord_eq_iff (braidOperator_generator hgen) i j).mpr fun l => ?_
  by_cases hl : l = i ∨ l = j
  · exact prod_map_braidWord_braidOperator_of_eq_or_eq hgen hl
  obtain ⟨hi, hj⟩ := h l (not_or.mp hl).1 (not_or.mp hl).2
  have h₁ := prod_map_alternatingWord_of_cartan_eq_zero (braidOperator_generator hgen) hi hj
    (D.coxeterMatrix i j)
  have h₂ := prod_map_alternatingWord_of_cartan_eq_zero (braidOperator_generator hgen) hj hi
    (D.coxeterMatrix j i)
  exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

end Braid

end QuantizedEnvelopingAlgebra

end TauCeti
