/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# The modules `V(λ)` in rank one

Let `D` be a Cartan datum with one simple root `i`, let `q` be generic (nonzero and not a root of
unity) in a field `K` of any characteristic, and let `U = QuantizedEnvelopingAlgebra D q` and
`qᵢ = q^(dᵢ)`. For a weight `λ` with `⟨λ, hᵢ⟩ = l ≥ 0`, the module `V(λ)` has the basis
`u_k = Fᵢ^(k) u_λ`, `0 ≤ k ≤ l`, and

`Kᵢ u_k = qᵢ^(l - 2k) u_k`, `Eᵢ u_k = [l - k + 1]ᵢ u_(k-1)`, `Fᵢ u_k = [k + 1]ᵢ u_(k+1)`,

where `u_(-1) = u_(l+1) = 0` (`simpleK_smul_quantumDividedPower_f_smul`,
`e_smul_quantumDividedPower_f_succ_smul_highestVector`, `f_smul_quantumDividedPower_f_smul`, which
hold for every Cartan datum). This is the module `Vᵢ(l)` of the rank-one theory.

An integrable `U`-module is a type-1 weight module on which `Eᵢ` and `Fᵢ` act locally nilpotently.
It lies in `O_int` (`IsIntegrable.inOint_of_subsingleton`), so it is a direct sum of modules `V(λ)`
with `λ` dominant by `InOint.isSemisimpleModule` and `InOint.exists_linearEquiv_directSum` in
`Module/CompleteReducibility.lean`. There is no finiteness condition on the module. For a datum with
more simple roots, this applies to the restriction of an integrable module to the algebra of one
simple root (`IsIntegrable.restrict`), which contains the whole torus.

The statements assume that there is at most one simple root. If there is none, `U` is the group
algebra of `Y`, the modules `V(λ)` are the lines on which `K_y` acts by `q^⟨λ, y⟩`, and an
integrable module is a type-1 weight module.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.dividedPowerBasisOfSubsingleton`: the
  basis `Fᵢ^(k) u_λ`, `0 ≤ k ≤ ⟨λ, hᵢ⟩`, of `V(λ)`.
* `IrreducibleIntegrable.normalizedDividedPowerBasisOfSubsingleton`: the basis `fᵢ^(k) u_λ`,
  `0 ≤ k ≤ ⟨λ, hᵢ⟩`, of `V(λ)`, where `fᵢ = Fᵢ Kᵢ`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapters 2 and 5.
-/

public section

open _root_.Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam : X}

variable [Subsingleton ι]

namespace IrreducibleIntegrable

/-- In rank one, for generic `q` and `⟨λ, hᵢ⟩ = n ≥ 0`, the divided powers `Fᵢ^(k) u_λ`,
`0 ≤ k ≤ n`, form a basis of `V(λ)`. -/
noncomputable def dividedPowerBasisOfSubsingleton (hq : IsGenericQuantumParameter q) (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) : Basis (Fin (n + 1)) K (IrreducibleIntegrable D q lam) :=
  (basisOfSubsingleton hq i hn).isUnitSMul fun k =>
    (inv_ne_zero (quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i)) k)).isUnit

@[simp]
theorem dividedPowerBasisOfSubsingleton_apply (hq : IsGenericQuantumParameter q) (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) (k : Fin (n + 1)) :
    dividedPowerBasisOfSubsingleton hq i hn k =
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) k • highestVector D q lam := by
  simp [dividedPowerBasisOfSubsingleton, Basis.isUnitSMul_apply, quantumDividedPower_def]

/-- In rank one, for generic `q` and `⟨λ, hᵢ⟩ = n ≥ 0`, the divided powers `fᵢ^(k) u_λ`,
`0 ≤ k ≤ n`, of `fᵢ = Fᵢ Kᵢ` form a basis of `V(λ)`. They are nonzero multiples of the
`Fᵢ^(k) u_λ`. -/
noncomputable def normalizedDividedPowerBasisOfSubsingleton (hq : IsGenericQuantumParameter q)
    (i : ι) {n : ℕ} (hn : D.coweight lam i = n) :
    Basis (Fin (n + 1)) K (IrreducibleIntegrable D q lam) :=
  (dividedPowerBasisOfSubsingleton hq i hn).isUnitSMul fun k =>
    (stringScalar_ne_zero (lam := lam - (k : ℕ) • D.root i) i
      (hq.pow (D.symmetrizer_pos i)).ne_zero k).isUnit

@[simp]
theorem normalizedDividedPowerBasisOfSubsingleton_apply (hq : IsGenericQuantumParameter q) (i : ι)
    {n : ℕ} (hn : D.coweight lam i = n) (k : Fin (n + 1)) :
    normalizedDividedPowerBasisOfSubsingleton hq i hn k =
      quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) k • highestVector D q lam := by
  rw [normalizedDividedPowerBasisOfSubsingleton, Basis.isUnitSMul_apply,
    dividedPowerBasisOfSubsingleton_apply,
    quantumDividedPower_normalizedF_smul_eq_stringScalar i
      (by rw [sub_add_cancel]; exact highestVector_mem_weightSpace)]

end IrreducibleIntegrable

end TauCeti.QuantizedEnvelopingAlgebra
