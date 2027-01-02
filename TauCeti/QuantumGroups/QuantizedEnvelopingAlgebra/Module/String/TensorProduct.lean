/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct
public import TauCeti.QuantumGroups.QuantumInteger.TensorString.Ladder

/-!
# Kashiwara's generators on the products of two strings

Let `M` and `N` be modules over `U = QuantizedEnvelopingAlgebra D q`, let `i` be a simple root, and
let `qᵢ = q^(dᵢ)` be generic. Let `x ∈ M` be a vector of a weight `λ` such that `⟨λ, hᵢ⟩` is a
natural number `m`, and let `y ∈ N`. This file shows that Kashiwara's generator `fᵢ = Fᵢ Kᵢ` acts on
the products `fᵢ^(b) x ⊗ fᵢ^(a) y` in `M ⊗ N` by the formula for a tensor product of two strings,
`TauCeti.IsTensorStringF`, with the parameter `qᵢ⁻¹`. If `Eᵢ x = 0`, `Eᵢ y = 0` and `y` has a weight
`μ` such that `⟨μ, hᵢ⟩` is a natural number `l`, then `eᵢ = Kᵢ⁻¹ Eᵢ` acts by the formula
`TauCeti.IsTensorStringE` for the lengths `l` and `m`. The modules need not be integrable, and the
products can be linearly dependent.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isTensorStringF_normalizedF`: the action of `fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.isTensorStringE_normalizedE`: the action of `eᵢ`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.3.
-/

public section

open TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "qᵢ" => q ^ D.symmetrizer i
local notation "f^(" n ")" => quantumDividedPower qᵢ (normalizedF D q i) n

variable {lam mu : X} {x : M} {y : N} {l m : ℕ}

/-- `fᵢ` acts on the products `fᵢ^(b) x ⊗ fᵢ^(a) y` by the formula in `IsTensorStringF` with
parameter `qᵢ⁻¹`, for `qᵢ` generic, `x` of a weight `λ` with `⟨λ, hᵢ⟩ = m ≥ 0`, and every `y`. -/
theorem isTensorStringF_normalizedF (hq : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hx : x ∈ weightSpace D q M lam) (hm : D.pairing lam (D.coroot i) = m) (y : N) :
    IsTensorStringF qᵢ⁻¹ m (fun a b => tmul K U (f^(b) • x) (f^(a) • y))
      (Algebra.lsmul K K (Tensor K U M N) (normalizedF D q i)) := by
  refine isTensorStringF_iff.2 fun a b => ?_
  have hf (n : ℕ) := mul_quantumDividedPower_self (normalizedF D q i)
    (quantumFactorial_ne_zero hq (n + 1))
  -- The actions on the two factors.
  have hfx : normalizedF D q i • f^(b) • x =
      quantumInteger qᵢ ((b : ℤ) + 1) • f^(b + 1) • x := by rw [← mul_smul, hf, smul_assoc]
  have hfy : normalizedF D q i • f^(a) • y =
      quantumInteger qᵢ ((a : ℤ) + 1) • f^(a + 1) • y := by rw [← mul_smul, hf, smul_assoc]
  have hK := simpleK_smul_quantumDividedPower_normalizedF_smul i hx b
  rw [Algebra.lsmul_coe]
  dsimp only
  rw [normalizedF_smul_tmul, add_comm (tmul K U (normalizedF D q i • _) _), hfx, hfy, hK, hm]
  simp only [← smul_tmul', tmul_smul, smul_smul, inv_zpow', neg_neg, quantumInteger_inv, mul_comm]

/-- `eᵢ` acts on the products `fᵢ^(b) x ⊗ fᵢ^(a) y` by the formula in `IsTensorStringE` with
parameter `qᵢ⁻¹`, for `qᵢ` generic and weight vectors `x` and `y` killed by `Eᵢ` whose weights have
the pairings `m ≥ 0` and `l ≥ 0` with `hᵢ`. -/
theorem isTensorStringE_normalizedE (hq : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hx : x ∈ weightSpace D q M lam) (hm : D.pairing lam (D.coroot i) = m) (hex : e D q i • x = 0)
    (hy : y ∈ weightSpace D q N mu) (hl : D.pairing mu (D.coroot i) = l) (hey : e D q i • y = 0) :
    IsTensorStringE qᵢ⁻¹ l m (fun a b => tmul K U (f^(b) • x) (f^(a) • y))
      (Algebra.lsmul K K (Tensor K U M N) (normalizedE D q i)) := by
  refine isTensorStringE_iff.2 fun a b => ?_
  have hn (n : ℕ) : quantumInteger qᵢ ((n : ℤ) + 1) ≠ 0 := quantumInteger_ne_zero hq (by omega)
  rw [Algebra.lsmul_coe]
  dsimp only
  rw [normalizedE_smul_tmul, add_comm (tmul K U (normalizedE D q i • _) _),
    simpleKInv_smul_quantumDividedPower_normalizedF_smul i hy, hl]
  congr 1
  · cases a with
    | zero => simp [normalizedE_def, mul_smul, hey]
    | succ a =>
      rw [normalizedE_smul_quantumDividedPower_normalizedF_succ_smul i hy hey (hn a), hl]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        tmul_smul, quantumInteger_inv]
      congr 2
      push_cast
      ring
  · cases b with
    | zero => simp [normalizedE_def, mul_smul, hex]
    | succ b =>
      rw [normalizedE_smul_quantumDividedPower_normalizedF_succ_smul i hx hex (hn b), hm]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        tmul_smul, ← smul_tmul', smul_smul, quantumInteger_inv, inv_zpow']
      congr 3
      push_cast
      ring

end TauCeti.QuantizedEnvelopingAlgebra
