/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# Strings in the Chevalley twist of a module

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` and let `^ωM` be its twist by the
Chevalley involution, which exchanges `Eᵢ` with `Fᵢ` and `K_y` with `K_(-y)`. Let `u ∈ M_λ` with
`Eᵢ u = 0` and `⟨λ, hᵢ⟩ = p ≥ 0`, and suppose that `Fᵢ` is nilpotent on `u` and `qᵢ` is generic. The
string of `u` is `u, Fᵢ^(1) u, …, Fᵢ^(p) u`. In `^ωM` it is the string of its lowest vector
`w = Fᵢ^(p) u`, read backwards: `w` has weight `-sᵢλ`, with `⟨-sᵢλ, hᵢ⟩ = p`, it is killed by `Eᵢ`,
and `Fᵢ^(m) w` is `Fᵢ^(p-m) u` for `m ≤ p`.

## Main results

* `chevalleyTwist_quantumDividedPower_f_smul_mem_weightSpace`: the weight of `w` in `^ωM`.
* `e_smul_chevalleyTwist_quantumDividedPower_f_smul`: `Eᵢ w = 0` in `^ωM`.
* `quantumDividedPower_f_smul_chevalleyTwist_quantumDividedPower_f_smul`: `Fᵢ^(m) w` in `^ωM`.

They are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  3.1.3 and Chapter 5.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  (i : ι) {lam : X} {u : M} (hu : u ∈ weightSpace D q M lam)
include hu

/-- If `u` has weight `λ` and `⟨λ, hᵢ⟩ = p`, then `Fᵢ^(p) u` has weight `-sᵢλ` in the Chevalley
twist, for every parameter `c` of the divided power. -/
theorem chevalleyTwist_quantumDividedPower_f_smul_mem_weightSpace {p : ℕ}
    (hp : D.pairing lam (D.coroot i) = p) (c : K) :
    chevalleyTwist D q M (quantumDividedPower c (f D q i) p • u) ∈
      weightSpace D q (ChevalleyTwist D q M) (-D.reflection i lam) := by
  rw [chevalleyTwist_mem_weightSpace_iff, neg_neg, D.reflection_apply, hp, natCast_zsmul]
  exact quantumDividedPower_f_smul_mem_weightSpace hu i p c

variable (he : e D q i • u = 0)
include he

/-- For generic `qᵢ`, let `u` have weight `λ` and be killed by `Eᵢ` and by some power of `Fᵢ`. If
`⟨λ, hᵢ⟩ ≤ p`, then `Eᵢ` kills `Fᵢ^(p) u` in the Chevalley twist, for every parameter `c` of the
divided power. -/
theorem e_smul_chevalleyTwist_quantumDividedPower_f_smul
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (hF : ∃ N : ℕ, f D q i ^ N • u = 0)
    {p : ℕ} (hp : D.pairing lam (D.coroot i) ≤ p) (c : K) :
    e D q i • chevalleyTwist D q M (quantumDividedPower c (f D q i) p • u) = 0 := by
  have h := f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hu he hF
  have h' : f D q i ^ (p + 1) • u = 0 := by
    rw [← Nat.sub_add_cancel (show (D.pairing lam (D.coroot i) + 1).toNat ≤ p + 1 by omega),
      pow_add, mul_smul, h, smul_zero]
  rw [smul_chevalleyTwist, chevalleyInvolution_e, quantumDividedPower_def, smul_assoc, smul_comm,
    ← mul_smul, ← pow_succ', h', smul_zero, map_zero]

/-- Let `u` have weight `λ` and be killed by `Eᵢ`, let `⟨λ, hᵢ⟩ = p` and `[p]_(qᵢ)! ≠ 0`. In the
Chevalley twist, `Fᵢ^(m)` sends `Fᵢ^(p) u` to `Fᵢ^(n) u` for `n + m = p`. Here `Fᵢ^(p) u` and
`Fᵢ^(n) u` are formed in `M`. -/
theorem quantumDividedPower_f_smul_chevalleyTwist_quantumDividedPower_f_smul {p : ℕ}
    (hp : D.pairing lam (D.coroot i) = p) (h0 : quantumFactorial (q ^ D.symmetrizer i) p ≠ 0)
    {n m : ℕ} (hnm : n + m = p) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m •
        chevalleyTwist D q M (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) p • u) =
      chevalleyTwist D q M (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) := by
  obtain rfl : m = p - n := by omega
  rw [smul_chevalleyTwist, map_quantumDividedPower, chevalleyInvolution_f,
    quantumDividedPower_e_sub_smul_quantumDividedPower_f_smul i hu he hp h0 (by omega)]

end TauCeti.QuantizedEnvelopingAlgebra
