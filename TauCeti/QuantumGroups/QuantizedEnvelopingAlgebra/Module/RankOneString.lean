/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.OperatorString
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.Data.Finsupp.Pointwise
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Antipode
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.LocallyNilpotent

/-!
# The rank-one string decomposition

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q`, fix an index `i`, write
`qᵢ = q^(dᵢ)` and assume `qᵢ` is generic (nonzero and not a root of unity). If `Eᵢ` and `Fᵢ` act
nilpotently on a vector `u` of a type-1 weight space `M_λ` (for instance if `M` is integrable),
then `u` has a unique **string decomposition** `u = Σₙ x^(n) uₙ`, `uₙ ∈ M_(λ+nαᵢ)`, `Eᵢuₙ = 0`,
`uₙ = 0` unless `n ≤ ⟨λ + nαᵢ, hᵢ⟩`, both for `x = Fᵢ` and for Kashiwara's lowering generator
`x = fᵢ = FᵢKᵢ` (`normalizedF`), with divided powers `x^(n) = xⁿ / [n]ᵢ!` (Kashiwara 1993). The
two decompositions differ by the nonzero scalars `stringScalar`. Only the rank-one subalgebra at
`i` is used, and `K` is an arbitrary field.

The string decomposition is the input to Kashiwara's modified root operators, which shift the index
`n` of each `uₙ`, and through them to crystal bases; it is also the rank-one analysis of
integrable modules behind Lusztig's braid operators on them.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsStringDecomposition`: `us` is a string decomposition of
  `u ∈ M_λ` along `i` for the lowering element `x`.
* `TauCeti.QuantizedEnvelopingAlgebra.stringScalar`: the scalar relating `fᵢ^(n)` and `Fᵢ^(n)` on
  `M_(λ+nαᵢ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsKashiwaraString`: the sequences `fᵢ^(k) u`, for the
  weight vectors `u` with `Eᵢ u = 0` whose weight `λ` has `⟨λ, hᵢ⟩ = n ≥ 0`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isStringDecomposition_iff` and the projections
  `IsStringDecomposition.mem_weightSpace`, `.e_smul_eq_zero`, `.le_pairing`, `.eq_sum`; string
  decompositions are closed under `add`, `neg`, `sub`, `smul` and `map` along `U`-linear maps,
  and `isStringDecomposition_single` decomposes a single term.
* `TauCeti.QuantizedEnvelopingAlgebra.e_pow_smul_f_pow_add_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.e_pow_smul_f_pow_smul_eq_zero`: `Eᵢᵃ Fᵢᵇ` on a vector with
  `Eᵢm = 0`; `quantumDividedPower_e_smul_quantumDividedPower_f_smul_eq_zero`: `Eᵢ^(a) Fᵢ^(b) m = 0`
  for such a vector and `b < a`; and
  `quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq`:
  `Eᵢ^(a) Fᵢ^(b + a)` in terms of quantum binomial coefficients, and
  `quantumDividedPower_e_smul_quantumDividedPower_f_smul_quantumDividedPower_f_smul` for
  `Eᵢ^(a) Fᵢ^(b) Fᵢ^(c)`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_e_smul_quantumDividedPower_f_add_smul`:
  `Eᵢ^(r) Fᵢ^(j+r) m = [⟨λ, hᵢ⟩ - j choose r]_(qᵢ) Fᵢ^(j) m` for `m ∈ M_λ` with `Eᵢm = 0`, when
  `[j+r]_(qᵢ)! ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.e_smul_quantumDividedPower_f_succ_smul`,
  `normalizedE_smul_quantumDividedPower_normalizedF_succ_smul`: the case `r = 1`, for `Eᵢ`, `Fᵢ` and
  for Kashiwara's generators `eᵢ = Kᵢ⁻¹Eᵢ`, `fᵢ = FᵢKᵢ`, when `[j+1]_(qᵢ) ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_e_sub_smul_quantumDividedPower_f_smul`:
  `Eᵢ^(p-n) Fᵢ^(p) m = Fᵢ^(n) m` for such a vector and `n ≤ p`, if `p = ⟨λ, hᵢ⟩` and `[p]! ≠ 0`.
* `quantumDividedPower_f_smul_quantumDividedPower_e_smul_quantumDividedPower_f_add_smul`:
  the vectors `Fᵢ^(n) m`, `n ≤ ⟨λ, hᵢ⟩`, for the same `m`, are eigenvectors of `Fᵢ^(a) Eᵢ^(a)` for
  `a ≤ n`, with eigenvalues products of Gaussian binomials.
* `TauCeti.QuantizedEnvelopingAlgebra.f_pow_smul_ne_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_f_pow_smul`: for generic parameters, the
  `Fᵢʲ m` with `j ≤ ⟨λ, hᵢ⟩` are nonzero and linearly independent, for a nonzero
  `m ∈ M_λ` with `Eᵢm = 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.f_pow_smul_eq_zero_of_e_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.eq_zero_of_e_smul_eq_zero_of_pairing_neg`: highest-weight
  vectors for the rank-one subalgebra.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_normalizedF_toNat_pairing_smul`:
  `fᵢ^(p) x = qᵢ^p Fᵢ^(p) x` for `x ∈ M_λ`, if `p = ⟨λ, hᵢ⟩ ≥ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_list_prod_quantumDividedPower_normalizedF_smul`: on a
  weight vector, words in the `fᵢ^(n)` and in the `Fᵢ^(n)` differ by a power of `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.isStringDecomposition_normalizedF_iff`: rescaling turns a
  decomposition for `Fᵢ` into one for `fᵢ` and back.
* `TauCeti.QuantizedEnvelopingAlgebra.weightSpace_reflection_ne_bot`: for generic `qᵢ`, if `M_λ`
  contains a nonzero vector on which `Eᵢ` and `Fᵢ` act nilpotently, then `sᵢλ` is a weight.
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.weightSpace_reflection_ne_bot` is the version
  for integrable modules.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.bijOn_quantumDividedPower_f_smul`: for
  generic `qᵢ` and `M` integrable, if `p = ⟨λ, hᵢ⟩ ≥ 0`, then `Fᵢ^(p)` maps `M_λ` bijectively onto
  `M_(sᵢλ)`. The two halves are statements on one vector:
  `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_f_smul_ne_zero`, if `Eᵢ` acts nilpotently
  on it, and `TauCeti.QuantizedEnvelopingAlgebra.exists_quantumDividedPower_f_smul_eq`, if `Eᵢ` and
  `Fᵢ` do.
* `TauCeti.QuantizedEnvelopingAlgebra.weightSpace_sub_root_ne_bot` and
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.weightSpace_sub_root_ne_bot`: if
  `⟨λ, hᵢ⟩ > 0` and `M_λ` contains a nonzero vector on which `Eᵢ` acts nilpotently, then `λ - αᵢ`
  is a weight, and the version for integrable modules.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_isStringDecomposition_f`,
  `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_isStringDecomposition_normalizedF` and their
  `IsIntegrable` versions, from `exists_isStringDecomposition_f`,
  `exists_isStringDecomposition_normalizedF`, `IsStringDecomposition.unique_f` and
  `IsStringDecomposition.unique_normalizedF`: existence and uniqueness.
* `TauCeti.QuantizedEnvelopingAlgebra.IsStringDecomposition.eq_zero_of_e_pow_smul_eq_zero`: only
  the terms with `n < N` occur when `Eᵢᴺ u = 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsStringDecomposition.isStringSum`: a string decomposition
  writes a vector as a sum of members of strings in the sense of `TauCeti.IsStringSum`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.isStringSum_isKashiwaraString`: for generic
  `qᵢ`, every weight vector of a module integrable along `i` is a sum of members of strings
  `fᵢ^(k) u` (`IsKashiwaraString`).

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

section

variable (i : ι) {lam : X} {m : M}

/-! ### Highest-weight vectors for the rank-one subalgebra -/

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0`, `Eᵢ Fᵢⁿ⁺¹ m = [n + 1][p - n] Fᵢⁿ m`, `p = ⟨λ, hᵢ⟩`. -/
theorem e_smul_f_pow_succ_smul_of_e_smul_eq_zero (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) (n : ℕ) :
    e D q i • f D q i ^ (n + 1) • m =
      (quantumInteger (q ^ D.symmetrizer i) (n + 1) *
        quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - n)) •
        f D q i ^ n • m := by
  rw [e_smul_f_pow_succ_smul hm i, he, smul_zero, zero_add]

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0`,
`Eᵢᵃ Fᵢᵇ⁺ᵃ m = (∏_(j < a) [b + j + 1][p - b - j]) Fᵢᵇ m`, `p = ⟨λ, hᵢ⟩`. -/
theorem e_pow_smul_f_pow_add_smul (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0)
    (a b : ℕ) :
    e D q i ^ a • f D q i ^ (b + a) • m =
      (∏ j ∈ Finset.range a, quantumInteger (q ^ D.symmetrizer i) (b + j + 1) *
        quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - (b + j))) •
        f D q i ^ b • m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_smul, ← add_assoc, e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hm he,
      smul_comm, ih, smul_smul, Finset.prod_range_succ]
    push_cast
    ring_nf

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0`, `Eᵢᵃ Fᵢᵃ m = (∏_(j < a) [j + 1][p - j]) m`,
`p = ⟨λ, hᵢ⟩`. -/
theorem e_pow_smul_f_pow_smul_self (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0)
    (a : ℕ) :
    e D q i ^ a • f D q i ^ a • m =
      (∏ j ∈ Finset.range a, quantumInteger (q ^ D.symmetrizer i) (j + 1) *
        quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - j)) • m := by
  simpa using e_pow_smul_f_pow_add_smul i hm he a 0

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0`,
`Eᵢ^(r) Fᵢ^(j+r) m = [p - j choose r]_(qᵢ) Fᵢ^(j) m`, `p = ⟨λ, hᵢ⟩`, for the divided powers in
`qᵢ = q^(dᵢ)`, when `[j+r]_(qᵢ)! ≠ 0`. The Gaussian is the value at `qᵢ` of a Laurent polynomial, so
`q` is given as a unit `u`. -/
theorem quantumDividedPower_e_smul_quantumDividedPower_f_add_smul {u : Kˣ} (hu : (u : K) = q)
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0) {r j : ℕ}
    (hq : quantumFactorial (q ^ D.symmetrizer i) (j + r) ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) r •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (j + r) • m =
      laurentEval (R := ℤ) (u ^ D.symmetrizer i)
          (signedLaurentQuantumBinomial (D.pairing lam (D.coroot i) - j) r) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) j • m := by
  -- Only the summand with no divided power of `Eᵢ` on the right survives on `m`.
  have hlow (t : ℕ) (ht : t ∈ Finset.range r) :
      quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (r - t) • m = 0 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_one_of_ne_zero
      (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp ht))
    rw [hs, quantumDividedPower_e_succ_smul_eq_zero he]
  have hc : 2 * (r : ℤ) - r - ((j + r : ℕ) : ℤ) = -j := by push_cast; ring
  rw [← mul_smul, quantumDividedPower_e_mul_quantumDividedPower_f i r (j + r)
      (by rwa [Nat.max_eq_right (Nat.le_add_left r j)]),
    Nat.min_eq_left (Nat.le_add_left r j), Finset.sum_range_succ, add_smul, Finset.sum_smul,
    Finset.sum_eq_zero fun t ht => by rw [mul_smul, hlow t ht, smul_zero]]
  simp only [zero_add, Nat.sub_self, quantumDividedPower_zero, mul_one, Nat.add_sub_cancel,
    mul_smul, hc]
  rw [D.simpleTorus_def, toralBinomial_nsmul_smul_of_mem_weightSpace hu hm _ _ _
    (quantumFactorial_ne_zero_of_le (Nat.le_add_left r j) hq), ← sub_eq_add_neg, smul_comm]

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0`, `Eᵢ Fᵢ^(j+1) m = [⟨λ, hᵢ⟩ - j]_(qᵢ) Fᵢ^(j) m` for the
divided powers in `qᵢ = q^(dᵢ)`, when `[j+1]_(qᵢ) ≠ 0`. -/
theorem e_smul_quantumDividedPower_f_succ_smul (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) {j : ℕ} (hj : quantumInteger (q ^ D.symmetrizer i) ((j : ℤ) + 1) ≠ 0) :
    e D q i • quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (j + 1) • m =
      quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - j) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) j • m := by
  simp only [quantumDividedPower_def, smul_assoc]
  rw [smul_comm (e D q i), e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hm he]
  simp only [smul_smul]
  -- Both sides are multiples of `Fᵢʲ m`, and `[j+1]! = [j]! [j+1]`.
  congr 1
  rw [quantumFactorial_succ, mul_inv, mul_assoc, inv_mul_cancel_left₀ hj, mul_comm]

/-- If `m` has weight `λ`, `Eᵢ m = 0`, `p = ⟨λ, hᵢ⟩` and `[p]_(qᵢ)! ≠ 0`, then
`Eᵢ^(p-n) Fᵢ^(p) m = Fᵢ^(n) m` for `n ≤ p`. In particular `Eᵢ^(p) Fᵢ^(p) m = m`. -/
theorem quantumDividedPower_e_sub_smul_quantumDividedPower_f_smul (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) {p : ℕ} (hp : D.pairing lam (D.coroot i) = p)
    (h0 : quantumFactorial (q ^ D.symmetrizer i) p ≠ 0) {n : ℕ} (hn : n ≤ p) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (p - n) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) p • m =
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • m := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [Nat.le_zero.1 hn]
  have hq : q ≠ 0 :=
    ne_zero_pow (D.symmetrizer_pos i).ne' (ne_zero_of_quantumFactorial_ne_zero hp0 h0)
  have h := quantumDividedPower_e_smul_quantumDividedPower_f_add_smul i (q := q)
    (Units.val_mk0 hq) hm he (r := p - n) (j := n) (by rwa [Nat.add_sub_cancel' hn])
  rw [Nat.add_sub_cancel' hn, hp, ← Nat.cast_sub hn] at h
  simpa using h

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0` and `⟨λ, hᵢ⟩ = b + a + c`, the vector `Fᵢ^(b + a) m` is an
eigenvector of `Fᵢ^(a) Eᵢ^(a)`, with eigenvalue `[c + a choose a]ᵢ [b + a choose a]ᵢ`. There is no
assumption on `qᵢ`, but `quantumDividedPower` is `0` when `[n]ᵢ! = 0`, so at a root of unity this
says nothing about Lusztig's divided powers of such orders. -/
theorem quantumDividedPower_f_smul_quantumDividedPower_e_smul_quantumDividedPower_f_add_smul
    (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) {a b c : ℕ} (hp : D.pairing lam (D.coroot i) = b + a + c) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) a •
        quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (b + a) • m =
      (quantumBinomial (q ^ D.symmetrizer i) (c + a) a *
        quantumBinomial (q ^ D.symmetrizer i) (b + a) a) •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (b + a) • m := by
  rcases eq_or_ne (quantumFactorial (q ^ D.symmetrizer i) (b + a)) 0 with h0 | h0
  · -- Here the divided power `Fᵢ^(b + a)` is zero.
    simp [quantumDividedPower_def _ _ (b + a), h0]
  rcases Nat.eq_zero_or_pos (b + a) with hab | hab
  · obtain ⟨rfl, rfl⟩ : b = 0 ∧ a = 0 := by omega
    simp
  have hq : q ≠ 0 := ne_zero_pow (D.symmetrizer_pos i).ne'
    (ne_zero_of_quantumFactorial_ne_zero hab.ne' h0)
  have hc : D.pairing lam (D.coroot i) - b = ((c + a : ℕ) : ℤ) := by rw [hp]; push_cast; ring
  rw [quantumDividedPower_e_smul_quantumDividedPower_f_add_smul i (Units.val_mk0 hq) hm he h0, hc,
    signedLaurentQuantumBinomial_natCast, laurentEval_laurentQuantumBinomial,
    Units.val_pow_eq_pow_val, Units.val_mk0, smul_comm, ← mul_smul,
    quantumDividedPower_mul_quantumDividedPower _ (by rwa [add_comm]), add_comm a b, smul_assoc,
    smul_smul]

/-- For generic `qᵢ`, `Eᵢᵃ Fᵢᵃ m ≠ 0` for a nonzero `m ∈ M_λ` with `Eᵢm = 0` and
`a ≤ ⟨λ, hᵢ⟩`. -/
theorem e_pow_smul_f_pow_smul_ne_zero (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0) (hm0 : m ≠ 0) {a : ℕ}
    (ha : (a : ℤ) ≤ D.pairing lam (D.coroot i)) : e D q i ^ a • f D q i ^ a • m ≠ 0 := by
  rw [e_pow_smul_f_pow_smul_self i hm he]
  refine smul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => ?_) hm0
  have := Finset.mem_range.mp hj
  exact mul_ne_zero (quantumInteger_ne_zero hgen (by omega))
    (quantumInteger_ne_zero hgen (by omega))

/-- For generic `qᵢ`, `Fᵢᵃ m ≠ 0` for a nonzero `m ∈ M_λ` with `Eᵢm = 0` and `a ≤ ⟨λ, hᵢ⟩`. -/
theorem f_pow_smul_ne_zero (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0) (hm0 : m ≠ 0) {a : ℕ}
    (ha : (a : ℤ) ≤ D.pairing lam (D.coroot i)) : f D q i ^ a • m ≠ 0 := fun h =>
  e_pow_smul_f_pow_smul_ne_zero i hgen hm he hm0 ha (by rw [h, smul_zero])

/-- For generic `q`, the vectors `Fᵢʲ m`, `0 ≤ j ≤ n`, are linearly independent, for a nonzero
`m ∈ M_λ` with `Eᵢm = 0` and `n ≤ ⟨λ, hᵢ⟩`: they are nonzero, of the distinct weights
`λ - jαᵢ`. -/
theorem linearIndependent_f_pow_smul (hq : IsGenericQuantumParameter q)
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0) (hm0 : m ≠ 0) {n : ℕ}
    (hn : (n : ℤ) ≤ D.pairing lam (D.coroot i)) :
    LinearIndependent K fun j : Fin (n + 1) => f D q i ^ (j : ℕ) • m := by
  have hinj : Function.Injective fun j : Fin (n + 1) => lam - (j : ℕ) • D.root i := by
    intro a b hab
    have h : (a : ℕ) • D.root i = (b : ℕ) • D.root i := sub_right_inj.mp hab
    exact Fin.ext ((D.linearIndependent_root.restrict_scalars' ℕ).smul_left_injective i h)
  exact iSupIndep.linearIndependent _ ((iSupIndep_weightSpace (D := D) (M := M) hq).comp hinj)
    (fun j => f_pow_smul_mem_weightSpace hm i j)
    fun j => f_pow_smul_ne_zero i (hq.pow (D.symmetrizer_pos i)) hm he hm0 (by omega)

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- A combination of `Kᵢ` and `Kᵢ⁻¹` preserves the vectors killed by `Eᵢ`. -/
private theorem e_smul_simpleK_sub_simpleKInv_smul (α β : K) (he : e D q i • m = 0) :
    e D q i • (α • simpleK D q i - β • simpleKInv D q i) • m = 0 := by
  have h : e D q i * (α • simpleK D q i - β • simpleKInv D q i) =
      ((α * (q ^ D.symmetrizer i) ^ (-D.cartan i i)) • simpleK D q i -
        (β * (q ^ D.symmetrizer i) ^ D.cartan i i) • simpleKInv D q i) * e D q i := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e_mul_simpleK, e_mul_simpleKInv,
      smul_smul, mul_comm α, mul_comm β]
  rw [← mul_smul, h, mul_smul, he, smul_zero]

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- On a vector `m` with `Eᵢm = 0`, `Eᵢᵃ Fᵢᵇ m = 0` for `b < a`. -/
theorem e_pow_smul_f_pow_smul_eq_zero (he : e D q i • m = 0) {a b : ℕ} (hab : b < a) :
    e D q i ^ a • f D q i ^ b • m = 0 := by
  induction b generalizing a m with
  | zero => rw [pow_zero, one_smul, pow_smul_eq_zero_of_le hab (by rwa [pow_one])]
  | succ b ih =>
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    set c := quantumInteger (q ^ D.symmetrizer i) ((b : ℤ) + 1) *
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹
    have h : e D q i * f D q i ^ (b + 1) = f D q i ^ (b + 1) * e D q i +
        f D q i ^ b * ((c * (q ^ D.symmetrizer i) ^ (-(b : ℤ))) • simpleK D q i -
          (c * (q ^ D.symmetrizer i) ^ (b : ℤ)) • simpleKInv D q i) := by
      rw [sub_eq_iff_eq_add'.mp (e_mul_f_pow_succ_sub (D := D) (q := q) i b), ← mul_smul_comm,
        smul_sub, smul_smul, smul_smul]
    rw [pow_succ, mul_smul, ← mul_smul (e D q i), h, add_smul, mul_smul (f D q i ^ (b + 1)), he,
      smul_zero, zero_add, mul_smul]
    exact ih (e_smul_simpleK_sub_simpleKInv_smul i _ _ he) (by omega)

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- On a vector `m` with `Eᵢm = 0`, `Eᵢ^(a) Fᵢ^(b) m = 0` for `b < a`, for all parameters `c` and
`d` of the divided powers. -/
theorem quantumDividedPower_e_smul_quantumDividedPower_f_smul_eq_zero (he : e D q i • m = 0)
    {a b : ℕ} (hab : b < a) (c d : K) :
    quantumDividedPower c (e D q i) a • quantumDividedPower d (f D q i) b • m = 0 := by
  -- Collect the scalars in `U`, since `K` need not act on `M`.
  have h : quantumDividedPower c (e D q i) a * quantumDividedPower d (f D q i) b =
      algebraMap K _ ((quantumFactorial c a)⁻¹ * (quantumFactorial d b)⁻¹) *
        (e D q i ^ a * f D q i ^ b) := by
    rw [quantumDividedPower_def, quantumDividedPower_def, smul_mul_smul_comm, Algebra.smul_def]
  rw [← mul_smul, h]
  simp only [mul_smul, e_pow_smul_f_pow_smul_eq_zero i he hab, smul_zero]

/-- For generic `qᵢ`, a vector `m ∈ M_λ` with `Eᵢm = 0` on which `Fᵢ` is nilpotent is killed by
`Fᵢ ^ (p + 1).toNat`, `p = ⟨λ, hᵢ⟩` (so `m = 0` when `p < 0`). -/
theorem f_pow_smul_eq_zero_of_e_smul_eq_zero
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • m = 0) :
    f D q i ^ (D.pairing lam (D.coroot i) + 1).toNat • m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  obtain ⟨N, hFN, hN⟩ := exists_pow_smul_ne_zero_and_smul_eq_zero hm0 hF
  rw [← mul_smul, ← pow_succ'] at hN
  have h := e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hm he N
  rw [hN, smul_zero, eq_comm, smul_eq_zero] at h
  rcases h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (quantumInteger_ne_zero hgen (by omega))
    · have hp : D.pairing lam (D.coroot i) = N := by
        by_contra hp
        exact quantumInteger_ne_zero hgen (sub_ne_zero.mpr hp) h
      rwa [hp, show ((N : ℤ) + 1).toNat = N + 1 by omega]
  · exact absurd h hFN

/-- For generic `qᵢ`, a vector `m ∈ M_λ` with `Eᵢm = 0` on which `Fᵢ` is nilpotent is killed by the
divided powers `Fᵢ^(n)` with `n > ⟨λ, hᵢ⟩`, for every parameter `c` of the divided power. -/
theorem quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • m = 0) {n : ℕ} (hn : D.pairing lam (D.coroot i) < n) (c : K) :
    quantumDividedPower c (f D q i) n • m = 0 := by
  exact quantumDividedPower_smul_eq_zero_of_le
    (f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hm he hF) (by omega) c

/-- For generic `qᵢ`, a vector `m ∈ M_λ` with `⟨λ, hᵢ⟩ < 0` and `Eᵢm = 0`, on which `Fᵢ` is
nilpotent, is zero. -/
theorem eq_zero_of_e_smul_eq_zero_of_pairing_neg
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (hm : m ∈ weightSpace D q M lam)
    (he : e D q i • m = 0) (hF : ∃ N : ℕ, f D q i ^ N • m = 0)
    (hp : D.pairing lam (D.coroot i) < 0) : m = 0 := by
  have h := f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hm he hF
  rwa [show (D.pairing lam (D.coroot i) + 1).toNat = 0 by omega, pow_zero, one_smul] at h

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0` and `⟨λ, hᵢ⟩ = b + k`,
`Eᵢ^(a) Fᵢ^(b + a) m = [k choose a] Fᵢ^(b) m`, if `[b + a]ᵢ! ≠ 0`. For `k < a` both sides are zero.
-/
theorem quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq
    {a b k : ℕ} (hfac : quantumFactorial (q ^ D.symmetrizer i) (b + a) ≠ 0)
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0)
    (hp : D.pairing lam (D.coroot i) = b + k) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (b + a) • m =
      quantumBinomial (q ^ D.symmetrizer i) k a •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) b • m := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hq0 : q ≠ 0 := ne_zero_pow (D.symmetrizer_pos i).ne'
    (ne_zero_of_quantumFactorial_ne_zero (by omega) hfac)
  rw [quantumDividedPower_e_smul_quantumDividedPower_f_add_smul i (Units.val_mk0 hq0) hm he hfac,
    hp, add_sub_cancel_left, signedLaurentQuantumBinomial_natCast,
    laurentEval_laurentQuantumBinomial, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- On a vector `m ∈ M_λ` with `Eᵢm = 0` and `⟨λ, hᵢ⟩ = n + k`, if `b + c = n + a` and
`[b + c]ᵢ! ≠ 0`, then `Eᵢ^(a) Fᵢ^(b) Fᵢ^(c) m = [b + c choose b] [k choose a] Fᵢ^(n) m`. For `k < a`
both sides are zero. -/
theorem quantumDividedPower_e_smul_quantumDividedPower_f_smul_quantumDividedPower_f_smul
    {a b c n k : ℕ} (hfac : quantumFactorial (q ^ D.symmetrizer i) (b + c) ≠ 0)
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0)
    (hp : D.pairing lam (D.coroot i) = n + k) (hbc : b + c = n + a) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) b •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) c • m =
      (quantumBinomial (q ^ D.symmetrizer i) (b + c) b *
          quantumBinomial (q ^ D.symmetrizer i) k a) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • m := by
  have hF : quantumDividedPower (q ^ D.symmetrizer i) (f D q i) b •
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) c • m =
        quantumBinomial (q ^ D.symmetrizer i) (b + c) b •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (b + c) • m := by
    rw [← mul_smul, quantumDividedPower_mul_quantumDividedPower _ hfac, smul_assoc]
  rw [hbc] at hfac hF ⊢
  rw [hF, smul_comm (quantumDividedPower _ (e D q i) a) (_ : K),
    quantumDividedPower_e_smul_quantumDividedPower_f_add_smul_of_pairing_eq i hfac hm he hp,
    smul_smul (M := K)]

/-- For generic `qᵢ`, a nonzero vector of weight `λ` killed by `Eᵢ` on which `Fᵢ` is nilpotent
has nonnegative coweight `⟨λ, hᵢ⟩`. -/
theorem coweight_nonneg_of_e_smul_eq_zero
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hm : m ∈ weightSpace D q M lam) (hm0 : m ≠ 0) (he : e D q i • m = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • m = 0) : 0 ≤ D.coweight lam i := by
  by_contra! h
  exact hm0 (eq_zero_of_e_smul_eq_zero_of_pairing_neg i hgen hm he hF
    (D.coweight_def lam i ▸ h))

/-- For generic `qᵢ`, a vector of weight `λ` killed by `Eᵢ` on which `Fᵢ` is nilpotent
is killed by `Fᵢ ^ (⟨λ, hᵢ⟩.toNat + 1)`. -/
theorem f_pow_toNat_succ_smul_eq_zero_of_e_smul_eq_zero
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • m = 0) :
    f D q i ^ ((D.coweight lam i).toNat + 1) • m = 0 := by
  refine pow_smul_eq_zero_of_le ?_ (f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hm he hF)
  rw [D.coweight_def]
  omega

/-! ### Existence of a decomposition into powers of `Fᵢ` -/

variable (D q) in
/-- The vectors on which `Fᵢ` acts nilpotently: the generalized `0`-eigenspace of `Fᵢ`. -/
private noncomputable abbrev fNil : Submodule K M :=
  (Algebra.lsmul K K M (f D q i)).maxGenEigenspace 0

private theorem mem_fNil {x : M} : x ∈ fNil D q i ↔ ∃ N : ℕ, f D q i ^ N • x = 0 := by
  simp [Module.End.mem_maxGenEigenspace, ← map_pow]

private theorem f_pow_smul_mem_fNil {x : M} (hx : x ∈ fNil D q i) (k : ℕ) :
    f D q i ^ k • x ∈ fNil D q i :=
  Module.End.mapsTo_maxGenEigenspace_of_comm
    ((Commute.self_pow (f D q i) k).map (Algebra.lsmul K K M)) 0 hx

variable (D q) in
/-- The span `Wⱼ` of the vectors `Fᵢ ^ (k + j) yₖ`. -/
private noncomputable def stringSpan (y : ℕ → M) (j : ℕ) : Submodule K M :=
  Submodule.span K (Set.range fun k => f D q i ^ (k + j) • y k)

omit [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
private theorem stringSpan_def (y : ℕ → M) (j : ℕ) :
    stringSpan D q i y j = Submodule.span K (Set.range fun k => f D q i ^ (k + j) • y k) := (rfl)

omit [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
private theorem pow_smul_mem_stringSpan (y : ℕ → M) (j k : ℕ) :
    f D q i ^ (k + j) • y k ∈ stringSpan D q i y j := by
  rw [stringSpan_def]
  exact Submodule.subset_span ⟨k, rfl⟩

private theorem e_smul_mem_stringSpan {y : ℕ → M}
    (hy : ∀ k, ∃ μ, y k ∈ weightSpace D q M μ) (hey : ∀ k, e D q i • y k = 0) {j : ℕ} {x : M}
    (hx : x ∈ stringSpan D q i y (j + 1)) : e D q i • x ∈ stringSpan D q i y j := by
  rw [stringSpan_def] at hx
  refine (Submodule.image_span_subset (Algebra.lsmul K K M (e D q i)) _ _).mpr ?_ ⟨x, hx, rfl⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨μ, hμ⟩ := hy k
  simp only [Algebra.lsmul_coe]
  rw [← add_assoc, e_smul_f_pow_succ_smul_of_e_smul_eq_zero i hμ (hey k)]
  exact Submodule.smul_mem _ _ (pow_smul_mem_stringSpan i y j k)

private theorem f_pow_smul_mem_stringSpan {y : ℕ → M} {x : M} (hx : x ∈ stringSpan D q i y 0)
    (j : ℕ) : f D q i ^ j • x ∈ stringSpan D q i y j := by
  rw [stringSpan_def] at hx
  refine (Submodule.image_span_subset (Algebra.lsmul K K M (f D q i ^ j)) _ _).mpr ?_
    ⟨x, hx, rfl⟩
  rintro _ ⟨k, rfl⟩
  simp only [Algebra.lsmul_coe]
  rw [← mul_smul, ← pow_add, add_zero, add_comm]
  exact pow_smul_mem_stringSpan i y j k

/-- If `⟨λ, hᵢ⟩ < 0` and `Eᵢu` lies in the span of the `Fᵢᵏ yₖ`, then `u` lies in the span of the
`Fᵢᵏ⁺¹ yₖ`. -/
private theorem mem_stringSpan_one (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hF : u ∈ fNil D q i) (hu : u ∈ weightSpace D q M lam)
    (hl : D.pairing lam (D.coroot i) < 0) {y : ℕ → M}
    (hy : ∀ k, ∃ μ, y k ∈ weightSpace D q M μ) (hey : ∀ k, e D q i • y k = 0)
    (hx : e D q i • u ∈ stringSpan D q i y 0) : u ∈ stringSpan D q i y 1 := by
  obtain ⟨N, hN⟩ := (mem_fNil i).mp hF
  suffices h : f D q i ^ 0 • u ∈ stringSpan D q i y (0 + 1) by simpa using h
  refine Nat.decreasingInduction
    (motive := fun j _ => f D q i ^ j • u ∈ stringSpan D q i y (j + 1))
    (fun j _ ih => ?_) (by simp [hN]) (Nat.zero_le N)
  have h1 := e_smul_mem_stringSpan i hy hey ih
  rw [e_smul_f_pow_succ_smul hu i] at h1
  have h3 := sub_mem h1 (f_pow_smul_mem_stringSpan i hx (j + 1))
  rw [add_sub_cancel_left] at h3
  refine (Submodule.smul_mem_iff _ ?_).mp h3
  exact mul_ne_zero (quantumInteger_ne_zero hgen (by omega))
    (quantumInteger_ne_zero hgen (by omega))

/-- Assemble `u = u₀ + Σₖ Fᵢᵏ⁺¹ (cₖ yₖ)` into a decomposition `u = Σₙ Fᵢⁿ uₙ` with `u₀` first. -/
private theorem exists_pow_string_of_eq_add {u u₀ : M} {B : ℕ} {y : ℕ → M} {c : ℕ → K}
    (hu₀ : u₀ ∈ weightSpace D q M lam) (he₀ : e D q i • u₀ = 0) (hF₀ : u₀ ∈ fNil D q i)
    (hy : ∀ k, y k ∈ weightSpace D q M (lam + (k + 1) • D.root i))
    (hey : ∀ k, e D q i • y k = 0) (hFy : ∀ k, y k ∈ fNil D q i)
    (hu : u = u₀ + ∑ k ∈ Finset.range B, f D q i ^ (k + 1) • c k • y k) :
    ∃ (B : ℕ) (us : ℕ → M), (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧
        (∀ n, e D q i • us n = 0) ∧ (∀ n, us n ∈ fNil D q i) ∧
        u = ∑ n ∈ Finset.range B, f D q i ^ n • us n := by
  refine ⟨B + 1, fun | 0 => u₀ | k + 1 => c k • y k, fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · cases n with
    | zero => simpa using hu₀
    | succ k => exact Submodule.smul_mem _ _ (hy k)
  · cases n with
    | zero => exact he₀
    | succ k => exact (smul_comm _ _ _).trans (by rw [hey, smul_zero])
  · cases n with
    | zero => exact hF₀
    | succ k => exact Submodule.smul_mem _ _ (hFy k)
  · simp only [Finset.sum_range_succ', pow_zero, one_smul]
    rw [hu, add_comm]

/-- The inductive step of `exists_pow_string` when `⟨λ, hᵢ⟩ ≥ 0`: lift each term of `Eᵢu`. -/
private theorem exists_pow_string_of_nonneg
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) (hFu : u ∈ fNil D q i) {B : ℕ} {y : ℕ → M}
    (hy : ∀ k, y k ∈ weightSpace D q M (lam + (k + 1) • D.root i))
    (hey : ∀ k, e D q i • y k = 0) (hFy : ∀ k, y k ∈ fNil D q i)
    (hx : e D q i • u = ∑ k ∈ Finset.range B, f D q i ^ k • y k)
    (hl : 0 ≤ D.pairing lam (D.coroot i)) :
    ∃ (B : ℕ) (us : ℕ → M), (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧
        (∀ n, e D q i • us n = 0) ∧ (∀ n, us n ∈ fNil D q i) ∧
        u = ∑ n ∈ Finset.range B, f D q i ^ n • us n := by
  let c : ℕ → K := fun k : ℕ => (quantumInteger (q ^ D.symmetrizer i) (k + 1) *
    quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) + k + 2))⁻¹
  have hc : ∀ k : ℕ, (quantumInteger (q ^ D.symmetrizer i) (k + 1) *
      quantumInteger (q ^ D.symmetrizer i)
        (D.pairing (lam + (k + 1) • D.root i) (D.coroot i) - k)) * c k = 1 := by
    intro k
    rw [D.pairing_add_nsmul_root_coroot_self, show D.pairing lam (D.coroot i) +
      2 * ((k + 1 : ℕ) : ℤ) - k = D.pairing lam (D.coroot i) + k + 2 by push_cast; ring]
    exact mul_inv_cancel₀ (mul_ne_zero (quantumInteger_ne_zero hgen (by omega))
      (quantumInteger_ne_zero hgen (by omega)))
  refine exists_pow_string_of_eq_add i (u₀ := u - ∑ k ∈ Finset.range B,
    f D q i ^ (k + 1) • c k • y k) (sub_mem hu (sum_mem fun k _ => ?_)) ?_
    (sub_mem hFu (sum_mem fun k _ => f_pow_smul_mem_fNil i (Submodule.smul_mem _ _ (hFy k)) _))
    hy hey hFy (sub_add_cancel _ _).symm
  · simpa using f_pow_smul_mem_weightSpace (Submodule.smul_mem _ (c k) (hy k)) i (k + 1)
  · rw [smul_sub, Finset.smul_sum, sub_eq_zero, hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm (f D q i ^ (k + 1)) (c k), smul_comm (e D q i) (c k),
      e_smul_f_pow_succ_smul_of_e_smul_eq_zero i (hy k) (hey k), smul_smul, mul_comm, hc,
      one_smul]

/-- The inductive step of `exists_pow_string` when `⟨λ, hᵢ⟩ < 0`. -/
private theorem exists_pow_string_of_neg
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) (hFu : u ∈ fNil D q i) {B : ℕ} {y : ℕ → M}
    (hy : ∀ k, y k ∈ weightSpace D q M (lam + (k + 1) • D.root i))
    (hey : ∀ k, e D q i • y k = 0) (hFy : ∀ k, y k ∈ fNil D q i)
    (hx : e D q i • u = ∑ k ∈ Finset.range B, f D q i ^ k • y k)
    (hl : D.pairing lam (D.coroot i) < 0) :
    ∃ (B : ℕ) (us : ℕ → M), (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧
        (∀ n, e D q i • us n = 0) ∧ (∀ n, us n ∈ fNil D q i) ∧
        u = ∑ n ∈ Finset.range B, f D q i ^ n • us n := by
  have hmem := mem_stringSpan_one i hgen hFu hu hl (fun k => ⟨_, hy k⟩) hey
    (hx ▸ sum_mem fun k _ => by simpa using pow_smul_mem_stringSpan i y 0 k)
  rw [stringSpan_def] at hmem
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  refine exists_pow_string_of_eq_add i (B := c.support.sup id + 1) (c := c) (zero_mem _)
    (smul_zero _) (zero_mem _) hy hey hFy ?_
  rw [zero_add, ← hc, Finsupp.sum_of_support_subset _ (Finset.subset_range_sup_succ c.support) _
    (fun _ _ => by simp)]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_comm]

omit [DecidableEq ι] in
private theorem weight_add_root_add (lam : X) (k : ℕ) :
    lam + D.root i + k • D.root i = lam + (k + 1) • D.root i := by
  rw [add_smul, one_smul, add_assoc, add_comm (D.root i)]

/-- The decomposition with ordinary powers and no bound on the lengths: if `Eᵢᴺu = 0` and `Fᵢ` is
nilpotent on `u`, then `u = Σₙ Fᵢⁿuₙ` with `uₙ ∈ M_(λ+nαᵢ)`, `Eᵢuₙ = 0` and `Fᵢ` nilpotent on
every `uₙ`. -/
private theorem exists_pow_string (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (N : ℕ) :
    ∀ (lam : X) (u : M), u ∈ weightSpace D q M lam → e D q i ^ N • u = 0 → u ∈ fNil D q i →
      ∃ (B : ℕ) (us : ℕ → M), (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧
        (∀ n, e D q i • us n = 0) ∧ (∀ n, us n ∈ fNil D q i) ∧
        u = ∑ n ∈ Finset.range B, f D q i ^ n • us n := by
  induction N with
  | zero =>
    intro lam u _ hu _
    exact ⟨0, fun _ => 0, fun _ => zero_mem _, fun _ => smul_zero _, fun _ => zero_mem _,
      by simpa using hu⟩
  | succ N ih =>
    intro lam u hu hN hFu
    obtain ⟨B, y, hy, hey, hFy, hx⟩ := ih (lam + D.root i) (e D q i • u)
      (e_smul_mem_weightSpace hu i) (by rwa [← mul_smul, ← pow_succ])
      ((mem_fNil i).mpr (exists_f_pow_smul_e_smul_eq_zero i ((mem_fNil i).mp hFu)))
    have hy' : ∀ k, y k ∈ weightSpace D q M (lam + (k + 1) • D.root i) := fun k => by
      simpa [weight_add_root_add] using hy k
    rcases le_or_gt 0 (D.pairing lam (D.coroot i)) with hl | hl
    · exact exists_pow_string_of_nonneg i hgen hu hFu hy' hey hFy hx hl
    · exact exists_pow_string_of_neg i hgen hu hFu hy' hey hFy hx hl

/-! ### String decompositions -/

variable (D q) in
/-- A **string decomposition** `u = Σₙ x^(n) uₙ` of `u ∈ M_λ` along `i`, for a lowering element
`x` (`Fᵢ`, or Kashiwara's `fᵢ = FᵢKᵢ`) with divided powers `x^(n) = xⁿ / [n]ᵢ!`:
`uₙ ∈ M_(λ+nαᵢ)`, `Eᵢuₙ = 0`, and `uₙ = 0` unless `n ≤ ⟨λ + nαᵢ, hᵢ⟩`. -/
def IsStringDecomposition (i : ι) (x : QuantizedEnvelopingAlgebra D q) (lam : X) (u : M)
    (us : ℕ →₀ M) : Prop :=
  (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧ (∀ n, e D q i • us n = 0) ∧
    (∀ n, us n ≠ 0 → (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i)) ∧
    u = us.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) x n • w

section API

variable {i} {x : QuantizedEnvelopingAlgebra D q} {u v : M} {us vs : ℕ →₀ M}

/-- The defining property of a string decomposition. -/
theorem isStringDecomposition_iff : IsStringDecomposition D q i x lam u us ↔
    (∀ n, us n ∈ weightSpace D q M (lam + n • D.root i)) ∧ (∀ n, e D q i • us n = 0) ∧
      (∀ n, us n ≠ 0 → (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i)) ∧
      u = us.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) x n • w :=
  Iff.rfl

theorem IsStringDecomposition.mk (hw : ∀ n, us n ∈ weightSpace D q M (lam + n • D.root i))
    (he : ∀ n, e D q i • us n = 0)
    (hb : ∀ n, us n ≠ 0 → (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i))
    (hu : u = us.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) x n • w) :
    IsStringDecomposition D q i x lam u us :=
  isStringDecomposition_iff.mpr ⟨hw, he, hb, hu⟩

theorem IsStringDecomposition.mem_weightSpace (h : IsStringDecomposition D q i x lam u us)
    (n : ℕ) : us n ∈ weightSpace D q M (lam + n • D.root i) :=
  (isStringDecomposition_iff.mp h).1 n

theorem IsStringDecomposition.e_smul_eq_zero (h : IsStringDecomposition D q i x lam u us)
    (n : ℕ) : e D q i • us n = 0 :=
  (isStringDecomposition_iff.mp h).2.1 n

theorem IsStringDecomposition.le_pairing (h : IsStringDecomposition D q i x lam u us) {n : ℕ}
    (hn : us n ≠ 0) : (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i) :=
  (isStringDecomposition_iff.mp h).2.2.1 n hn

theorem IsStringDecomposition.eq_sum (h : IsStringDecomposition D q i x lam u us) :
    u = us.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) x n • w :=
  (isStringDecomposition_iff.mp h).2.2.2

@[simp] theorem isStringDecomposition_zero : IsStringDecomposition D q i x lam (0 : M) 0 :=
  .mk (fun _ => zero_mem _) (fun _ => smul_zero _) (fun _ h => absurd rfl h) (by simp)

theorem IsStringDecomposition.add (h : IsStringDecomposition D q i x lam u us)
    (h' : IsStringDecomposition D q i x lam v vs) :
    IsStringDecomposition D q i x lam (u + v) (us + vs) := by
  refine .mk (fun n => add_mem (h.mem_weightSpace n) (h'.mem_weightSpace n)) (fun n => ?_)
    (fun n hn => ?_) ?_
  · rw [add_apply, smul_add, h.e_smul_eq_zero, h'.e_smul_eq_zero, add_zero]
  · by_cases hu : us n = 0
    · exact h'.le_pairing fun hv => hn (by rw [add_apply, hu, hv, add_zero])
    · exact h.le_pairing hu
  · rw [Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _, ← h.eq_sum,
      ← h'.eq_sum]

theorem IsStringDecomposition.smul (h : IsStringDecomposition D q i x lam u us) (c : K) :
    IsStringDecomposition D q i x lam (c • u) (c • us) := by
  refine .mk (fun n => Submodule.smul_mem _ c (h.mem_weightSpace n)) (fun n => ?_)
    (fun n hn => ?_) ?_
  · rw [smul_apply, smul_comm, h.e_smul_eq_zero, smul_zero]
  · exact h.le_pairing fun hu => hn (by rw [smul_apply, hu, smul_zero])
  · rw [Finsupp.sum_smul_index' fun _ => smul_zero _, h.eq_sum, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ => smul_comm _ _ _

theorem IsStringDecomposition.neg (h : IsStringDecomposition D q i x lam u us) :
    IsStringDecomposition D q i x lam (-u) (-us) := by
  simpa using h.smul (-1 : K)

theorem IsStringDecomposition.sub (h : IsStringDecomposition D q i x lam u us)
    (h' : IsStringDecomposition D q i x lam v vs) :
    IsStringDecomposition D q i x lam (u - v) (us - vs) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- A single term `x^(n) w` is its own string decomposition. -/
theorem isStringDecomposition_single {n : ℕ} {w : M}
    (hw : w ∈ weightSpace D q M (lam + n • D.root i)) (he : e D q i • w = 0)
    (hb : w ≠ 0 → (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i)) :
    IsStringDecomposition D q i x lam (quantumDividedPower (q ^ D.symmetrizer i) x n • w)
      (Finsupp.single n w) := by
  classical
  refine .mk (fun k => ?_) (fun k => ?_) (fun k hk => ?_) (by simp)
  · rw [Finsupp.single_apply]
    split_ifs with h
    exacts [h ▸ hw, zero_mem _]
  · rw [Finsupp.single_apply]
    split_ifs
    exacts [he, smul_zero _]
  · rw [Finsupp.single_apply] at hk
    split_ifs at hk with h
    exacts [h ▸ hb hk, absurd rfl hk]

/-- A `U`-linear map carries string decompositions to string decompositions. -/
theorem IsStringDecomposition.map {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (h : IsStringDecomposition D q i x lam u us) (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) :
    IsStringDecomposition D q i x lam (g u) (us.mapRange g g.map_zero) := by
  refine .mk (fun n => map_mem_weightSpace g (h.mem_weightSpace n)) (fun n => ?_)
    (fun n hn => ?_) ?_
  · rw [Finsupp.mapRange_apply, ← g.map_smul, h.e_smul_eq_zero, map_zero]
  · exact h.le_pairing fun hu => hn (by rw [Finsupp.mapRange_apply, hu, map_zero])
  · rw [Finsupp.sum_mapRange_index fun _ => smul_zero _, h.eq_sum, map_finsuppSum]
    exact Finsupp.sum_congr fun _ _ => g.map_smul _ _

/-- A vector with a string decomposition `Σ x^(n) uₙ` is a sum of members of strings in the class
`C`, if for each `uₙ ≠ 0` the sequence `k ↦ x^(k) uₙ` is in `C` with a length `N ≥ n`. -/
theorem IsStringDecomposition.isStringSum
    (h : IsStringDecomposition D q i x lam u us) {C : (ℕ → M) → ℕ → Prop}
    (hC : ∀ n, us n ≠ 0 →
      ∃ N, C (fun k => quantumDividedPower (q ^ D.symmetrizer i) x k • us n) N ∧ n ≤ N) :
    IsStringSum C u := by
  choose! N hN using hC
  refine isStringSum_iff.mpr ⟨us.support.sup id + 1,
    fun n k => quantumDividedPower (q ^ D.symmetrizer i) x k • us n, N, fun n => ?_, ?_⟩
  · by_cases h0 : us n = 0
    · exact .inl (funext fun k => by simp [h0])
    · exact .inr (hN n h0)
  · rw [h.eq_sum]
    exact Finsupp.sum_of_support_subset _ us.support.subset_range_sup_succ _ (by simp)

end API

/-! ### Existence and uniqueness for `Fᵢ` -/

/-- **Existence of the string decomposition for `Fᵢ`**: for generic `qᵢ`, if `Eᵢ` and `Fᵢ` act
nilpotently on `u ∈ M_λ`, then `u = Σₙ Fᵢ^(n) uₙ` with `uₙ ∈ M_(λ+nαᵢ)`, `Eᵢuₙ = 0` and `uₙ = 0`
unless `n ≤ ⟨λ + nαᵢ, hᵢ⟩`. -/
theorem exists_isStringDecomposition_f (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) (hE : ∃ N : ℕ, e D q i ^ N • u = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • u = 0) :
    ∃ us : ℕ →₀ M, IsStringDecomposition D q i (f D q i) lam u us := by
  classical
  obtain ⟨N, hN⟩ := hE
  obtain ⟨B, us, hw, he, hFus, rfl⟩ := exists_pow_string i hgen N lam u hu hN ((mem_fNil i).mpr hF)
  let g : ℕ → M := fun n => if (n : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i) then
    quantumFactorial (q ^ D.symmetrizer i) n • us n else 0
  refine ⟨Finsupp.indicator (Finset.range B) fun n _ => g n,
    .mk (fun n => ?_) (fun n => ?_) (fun n hn => ?_) ?_⟩
  · simp only [Finsupp.indicator_apply, g]
    split_ifs
    exacts [Submodule.smul_mem _ _ (hw n), zero_mem _, zero_mem _]
  · simp only [Finsupp.indicator_apply, g]
    split_ifs
    exacts [by rw [smul_comm, he, smul_zero], smul_zero _, smul_zero _]
  · simp only [Finsupp.indicator_apply, g] at hn
    split_ifs at hn with h1 h2
    exacts [h2, absurd rfl hn, absurd rfl hn]
  · rw [Finsupp.sum_indicator_index _ fun _ _ => smul_zero _]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [g]
    split_ifs with h
    · rw [smul_comm, ← smul_assoc,
        quantumFactorial_smul_quantumDividedPower (quantumFactorial_ne_zero hgen n)]
    · rw [smul_zero]
      exact pow_smul_eq_zero_of_le (by omega)
        (f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen (hw n) (he n) ((mem_fNil i).mp (hFus n)))

/-- Let `qᵢ` be generic and let `u = Σₙ Fᵢ^(n) uₙ` be a string decomposition of `u ∈ M_λ` with
`j + n ≤ ⟨λ + nαᵢ, hᵢ⟩` whenever `uₙ ≠ 0`. If `Eᵢʲ⁺ᴺ Fᵢʲ u = 0`, then `uₙ = 0` for `n ≥ N`. -/
private theorem IsStringDecomposition.eq_zero_of_e_pow_smul_f_pow_smul_eq_zero {i : ι}
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M} {us : ℕ →₀ M}
    (h : IsStringDecomposition D q i (f D q i) lam u us) {j N : ℕ}
    (hj : ∀ n, us n ≠ 0 → ((j + n : ℕ) : ℤ) ≤ D.pairing (lam + n • D.root i) (D.coroot i))
    (hN : e D q i ^ (j + N) • f D q i ^ j • u = 0) {n : ℕ} (hn : N ≤ n) : us n = 0 := by
  classical
  by_contra hne
  have hS : us.support.Nonempty := ⟨n, Finsupp.mem_support_iff.mpr hne⟩
  -- For the largest `a` with `uₐ ≠ 0`, `Eᵢʲ⁺ᵃ` kills every other term of `Fᵢʲ u`.
  set a := us.support.max' hS
  have ha : a ∈ us.support := us.support.max'_mem hS
  have hNa : N ≤ a := hn.trans (us.support.le_max' n (Finsupp.mem_support_iff.mpr hne))
  have hterm (k : ℕ) : e D q i ^ (j + a) • f D q i ^ j •
      quantumDividedPower (q ^ D.symmetrizer i) (f D q i) k • us k =
        (quantumFactorial (q ^ D.symmetrizer i) k)⁻¹ •
          e D q i ^ (j + a) • f D q i ^ (j + k) • us k := by
    rw [quantumDividedPower_def, smul_assoc, smul_comm _ (_⁻¹ : K), smul_comm _ (_⁻¹ : K),
      pow_add (f D q i), mul_smul]
  have key := pow_smul_eq_zero_of_le (Nat.add_le_add_left hNa j) hN
  rw [h.eq_sum, Finsupp.sum, Finset.smul_sum, Finset.smul_sum,
    Finset.sum_eq_single a (fun k hk hka => ?_) (fun h => absurd ha h), hterm] at key
  · have ha0 := Finsupp.mem_support_iff.mp ha
    exact smul_ne_zero (inv_ne_zero (quantumFactorial_ne_zero hgen a))
      (e_pow_smul_f_pow_smul_ne_zero i hgen (h.mem_weightSpace a) (h.e_smul_eq_zero a) ha0
        (hj a ha0)) key
  · have hlt : k < a := lt_of_le_of_ne (us.support.le_max' k hk) hka
    rw [hterm, e_pow_smul_f_pow_smul_eq_zero i (h.e_smul_eq_zero k) (by omega), smul_zero]

/-- For generic `qᵢ`, if `Eᵢᴺ u = 0`, then only the terms with `n < N` occur in a string
decomposition of `u` for `Fᵢ`. -/
theorem IsStringDecomposition.eq_zero_of_e_pow_smul_eq_zero {i : ι}
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M} {us : ℕ →₀ M}
    (h : IsStringDecomposition D q i (f D q i) lam u us) {N : ℕ} (hN : e D q i ^ N • u = 0)
    {n : ℕ} (hn : N ≤ n) : us n = 0 :=
  h.eq_zero_of_e_pow_smul_f_pow_smul_eq_zero hgen (j := 0)
    (fun n hn => by simpa only [zero_add] using h.le_pairing hn)
    (by simpa only [zero_add, pow_zero, one_smul] using hN) hn

/-- For generic `qᵢ`, the only string decomposition of `0` for `Fᵢ` is the zero one. -/
theorem IsStringDecomposition.eq_zero_of_f {i : ι}
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {us : ℕ →₀ M}
    (h : IsStringDecomposition D q i (f D q i) lam 0 us) : us = 0 :=
  Finsupp.ext fun n => h.eq_zero_of_e_pow_smul_eq_zero hgen (N := 0) (smul_zero _) n.zero_le

/-- **Uniqueness of the string decomposition for `Fᵢ`**, for generic `qᵢ`. -/
theorem IsStringDecomposition.unique_f {i : ι}
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M} {us vs : ℕ →₀ M}
    (hus : IsStringDecomposition D q i (f D q i) lam u us)
    (hvs : IsStringDecomposition D q i (f D q i) lam u vs) : us = vs := by
  have h := hus.sub hvs
  rw [sub_self] at h
  exact sub_eq_zero.mp (h.eq_zero_of_f hgen)

/-! ### The weight spaces of weights `λ`, `sᵢλ` and `λ - αᵢ` -/

/-- For generic `qᵢ`, if `M_λ` contains a nonzero vector on which `Eᵢ` and `Fᵢ` act nilpotently,
then `M_(sᵢλ) ≠ 0`. -/
theorem weightSpace_reflection_ne_bot (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) (hu0 : u ≠ 0) (hE : ∃ N : ℕ, e D q i ^ N • u = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • u = 0) : weightSpace D q M (D.reflection i lam) ≠ ⊥ := by
  obtain ⟨us, hus⟩ := exists_isStringDecomposition_f i hgen hu hE hF
  -- One of the highest vectors `uₙ` in `u = ∑ Fᵢ^(n) uₙ` is nonzero; go down its string.
  rw [hus.eq_sum] at hu0
  obtain ⟨n, hn, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0
  rw [Finsupp.mem_support_iff] at hn
  have hle := hus.le_pairing hn
  have hp := D.pairing_add_nsmul_root_coroot_self lam i n
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (a := D.pairing lam (D.coroot i) + n) (by omega)
  have hmem := f_pow_smul_mem_weightSpace (hus.mem_weightSpace n) i a
  have hwt : lam + n • D.root i - a • D.root i = D.reflection i lam := by
    rw [D.reflection_apply, ← natCast_zsmul (D.root i) a, ← ha, add_smul, natCast_zsmul]
    abel
  rw [hwt] at hmem
  exact (Submodule.ne_bot_iff _).mpr ⟨_, hmem, f_pow_smul_ne_zero i hgen (hus.mem_weightSpace n)
    (hus.e_smul_eq_zero n) hn (by omega)⟩

/-- For generic `qᵢ`, if `n ≤ ⟨μ, hᵢ⟩` and `x ∈ M_μ` is a nonzero vector on which `Eᵢ` acts
nilpotently, then `Fᵢ^(n) x ≠ 0`. The action of `Fᵢ` need not be nilpotent, so this applies to Verma
modules. -/
theorem quantumDividedPower_f_smul_ne_zero
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {mu : X} {x : M}
    (hx : x ∈ weightSpace D q M mu) (hx0 : x ≠ 0) (hE : ∃ N : ℕ, e D q i ^ N • x = 0)
    {n : ℕ} (hn : (n : ℤ) ≤ D.pairing mu (D.coroot i)) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • x ≠ 0 := by
  rw [quantumDividedPower_def, smul_assoc]
  refine smul_ne_zero (inv_ne_zero (quantumFactorial_ne_zero hgen n)) fun h => ?_
  obtain ⟨us, hus⟩ := exists_isStringDecomposition_f i hgen hx hE ⟨n, h⟩
  have h0 : us = 0 := Finsupp.ext fun k =>
    hus.eq_zero_of_e_pow_smul_f_pow_smul_eq_zero hgen (j := n) (N := 0)
      (fun k _ => by have := D.pairing_add_nsmul_root_coroot_self mu i k; push_cast; omega)
      (by rw [h, smul_zero]) k.zero_le
  exact hx0 (by simpa [h0] using hus.eq_sum)

/-- For generic `qᵢ`, if `p = ⟨μ, hᵢ⟩ ≥ 0` and `y` is a vector of weight `sᵢμ` on which `Eᵢ` and
`Fᵢ` act nilpotently, then `y = Fᵢ^(p) x` for some `x ∈ M_μ`. -/
theorem exists_quantumDividedPower_f_smul_eq
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {mu : X}
    (h : 0 ≤ D.pairing mu (D.coroot i)) {y : M}
    (hy : y ∈ weightSpace D q M (D.reflection i mu)) (hE : ∃ N : ℕ, e D q i ^ N • y = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • y = 0) :
    ∃ x ∈ weightSpace D q M mu, quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing mu (D.coroot i)).toNat • x = y := by
  obtain ⟨us, hus⟩ := exists_isStringDecomposition_f i hgen hy hE hF
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le h
  have hwt (n : ℕ) : D.reflection i mu + n • D.root i = mu + ((n : ℤ) - p) • D.root i := by
    rw [D.reflection_apply, hp, sub_smul, natCast_zsmul, natCast_zsmul]
    abel
  -- Only the components of index at least `p` are nonzero.
  have hle {n : ℕ} (hn : n ∈ us.support) : p ≤ n := by
    have h1 := hus.le_pairing (Finsupp.mem_support_iff.mp hn)
    simp [hwt, hp] at h1
    omega
  rw [hp, Int.toNat_natCast]
  let c (n : ℕ) : K := (quantumFactorial (q ^ D.symmetrizer i) n)⁻¹ *
    quantumFactorial (q ^ D.symmetrizer i) p
  refine ⟨us.sum fun n u => c n • f D q i ^ (n - p) • u, sum_mem fun n hn => ?_, ?_⟩
  · have h2 := f_pow_smul_mem_weightSpace (hus.mem_weightSpace n) i (n - p)
    rw [hwt, ← natCast_zsmul, Nat.cast_sub (hle hn), add_sub_cancel_right] at h2
    exact Submodule.smul_mem _ _ h2
  · rw [hus.eq_sum, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun n hn => ?_
    have hpow : f D q i ^ p • f D q i ^ (n - p) • us n = f D q i ^ n • us n := by
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' (hle hn)]
    rw [smul_comm, quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc, hpow,
      smul_smul]
    simp [c, hgen]

/-- For generic `qᵢ`, if `λ` is a weight of an integrable module, then so is `sᵢλ`. -/
theorem IsIntegrable.weightSpace_reflection_ne_bot (hM : IsIntegrable D q M)
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) (h : weightSpace D q M lam ≠ ⊥) :
    weightSpace D q M (D.reflection i lam) ≠ ⊥ :=
  let ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  QuantizedEnvelopingAlgebra.weightSpace_reflection_ne_bot i hgen hu hu0
    (hM.exists_pow_e_smul_eq_zero i u) (hM.exists_pow_f_smul_eq_zero i u)

/-- For generic `qᵢ`, if `p = ⟨μ, hᵢ⟩ ≥ 0`, then `Fᵢ^(p)` maps the weight space `M_μ` of an
integrable module bijectively onto the weight space of weight `sᵢμ`. -/
theorem IsIntegrable.bijOn_quantumDividedPower_f_smul (hM : IsIntegrable D q M)
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {mu : X}
    (h : 0 ≤ D.pairing mu (D.coroot i)) :
    Set.BijOn (quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing mu (D.coroot i)).toNat • · : M → M)
      (weightSpace D q M mu) (weightSpace D q M (D.reflection i mu)) := by
  refine ⟨fun x hx => quantumDividedPower_f_smul_mem_weightSpace_reflection i h hx,
    fun x hx y hy hxy => ?_, fun y hy => exists_quantumDividedPower_f_smul_eq i hgen h hy
      (hM.exists_pow_e_smul_eq_zero i y) (hM.exists_pow_f_smul_eq_zero i y)⟩
  by_contra hne
  refine quantumDividedPower_f_smul_ne_zero i hgen (sub_mem hx hy) (sub_ne_zero.mpr hne)
    (hM.exists_pow_e_smul_eq_zero i _) (Int.toNat_of_nonneg h).le ?_
  rw [smul_sub]
  exact sub_eq_zero.mpr hxy

/-- For generic `qᵢ` and `⟨λ, hᵢ⟩ > 0`, if `M_λ` contains a nonzero vector on which `Eᵢ` acts
nilpotently, then `M_(λ-αᵢ) ≠ 0`. -/
theorem weightSpace_sub_root_ne_bot (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hlam : 0 < D.pairing lam (D.coroot i)) {u : M} (hu : u ∈ weightSpace D q M lam) (hu0 : u ≠ 0)
    (hE : ∃ N : ℕ, e D q i ^ N • u = 0) :
    weightSpace D q M (lam - D.root i) ≠ ⊥ := by
  -- Let `v = Eᵢᵏ u` be the last nonzero vector. It is a highest vector, and `Fᵢᵏ⁺¹ v ≠ 0`.
  obtain ⟨k, hv0, hev⟩ := exists_pow_smul_ne_zero_and_smul_eq_zero hu0 hE
  have hv := e_pow_smul_mem_weightSpace hu i k
  have hp := D.pairing_add_nsmul_root_coroot_self lam i k
  have hmem := f_pow_smul_mem_weightSpace hv i (k + 1)
  rw [succ_nsmul, ← sub_sub, add_sub_cancel_right] at hmem
  exact (Submodule.ne_bot_iff _).mpr
    ⟨_, hmem, f_pow_smul_ne_zero i hgen hv hev hv0 (by omega)⟩

/-- For generic `qᵢ`, if `λ` is a weight of an integrable module and `⟨λ, hᵢ⟩ > 0`, then `λ - αᵢ` is
a weight. -/
theorem IsIntegrable.weightSpace_sub_root_ne_bot (hM : IsIntegrable D q M)
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hlam : 0 < D.pairing lam (D.coroot i)) (h : weightSpace D q M lam ≠ ⊥) :
    weightSpace D q M (lam - D.root i) ≠ ⊥ :=
  let ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  QuantizedEnvelopingAlgebra.weightSpace_sub_root_ne_bot i hgen hlam hu hu0
    (hM.exists_pow_e_smul_eq_zero i u)

/-! ### Passing between `Fᵢ` and `fᵢ = FᵢKᵢ` -/

variable (D q) in
/-- The scalar `qᵢ^(-n(n-1)) qᵢ^(n⟨λ + nαᵢ, hᵢ⟩)` by which `fᵢ^(n)` and `Fᵢ^(n)` differ on
`M_(λ+nαᵢ)`: `fᵢ^(n) w = c Fᵢ^(n) w` (`quantumDividedPower_normalizedF_smul_eq_stringScalar`). -/
noncomputable def stringScalar (i : ι) (lam : X) (n : ℕ) : K :=
  (q ^ D.symmetrizer i)⁻¹ ^ (n * (n - 1)) *
    ((q ^ D.symmetrizer i) ^ D.pairing (lam + n • D.root i) (D.coroot i)) ^ n

omit [DecidableEq ι] in
theorem stringScalar_def (n : ℕ) : stringScalar D q i lam n =
    (q ^ D.symmetrizer i)⁻¹ ^ (n * (n - 1)) *
      ((q ^ D.symmetrizer i) ^ D.pairing (lam + n • D.root i) (D.coroot i)) ^ n :=
  (rfl)

omit [DecidableEq ι] in
@[simp] theorem stringScalar_zero : stringScalar D q i lam 0 = 1 := by
  simp [stringScalar_def]

omit [DecidableEq ι] in
theorem stringScalar_ne_zero (hq : q ^ D.symmetrizer i ≠ 0) (n : ℕ) :
    stringScalar D q i lam n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero hq)) (pow_ne_zero _ (zpow_ne_zero _ hq))

/-- On `M_λ`, `fᵢ^(n) w = qᵢ^(-n(n-1)) qᵢ^(n⟨λ, hᵢ⟩) Fᵢ^(n) w`. -/
theorem quantumDividedPower_normalizedF_smul {n : ℕ} {w : M} (hw : w ∈ weightSpace D q M lam) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • w =
      ((q ^ D.symmetrizer i)⁻¹ ^ (n * (n - 1)) *
          ((q ^ D.symmetrizer i) ^ D.pairing lam (D.coroot i)) ^ n) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w := by
  rw [quantumDividedPower_normalizedF, smul_assoc, mul_smul,
    pow_smul_eq_of_smul_eq (simpleK_smul_of_mem_weightSpace hw i) n, smul_comm _ (_ ^ n), smul_smul]

/-- For generic `qᵢ`, the normalized divided powers on a nonzero weight vector killed by
`Eᵢ` and some power of `Fᵢ` are nonzero precisely through degree `⟨λ, hᵢ⟩`. -/
theorem quantumDividedPower_normalizedF_smul_ne_zero_iff
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    (hm : m ∈ weightSpace D q M lam) (he : e D q i • m = 0) (hm0 : m ≠ 0)
    (hF : ∃ N : ℕ, f D q i ^ N • m = 0) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • m ≠ 0 ↔
      (n : ℤ) ≤ D.coweight lam i := by
  rw [quantumDividedPower_normalizedF_smul i hm, D.coweight_def,
    smul_ne_zero_iff_right (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hgen.ne_zero))
      (pow_ne_zero _ (zpow_ne_zero _ hgen.ne_zero)))]
  constructor
  · contrapose!
    exact fun hn => quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hm he hF hn _
  · exact quantumDividedPower_f_smul_ne_zero i hgen hm hm0 ⟨1, by rwa [pow_one]⟩

/-- On `M_μ` with `p = ⟨μ, hᵢ⟩ ≥ 0`, the divided powers `fᵢ^(p)` and `Fᵢ^(p)`, which map to the
reflected weight space, differ by the factor `qᵢ^p`. For `p < 0` the exponent is replaced by `0`. -/
theorem quantumDividedPower_normalizedF_toNat_pairing_smul {mu : X} {x : M}
    (hx : x ∈ weightSpace D q M mu) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i)
        (D.pairing mu (D.coroot i)).toNat • x =
      (q ^ D.symmetrizer i) ^ (D.pairing mu (D.coroot i)).toNat •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
          (D.pairing mu (D.coroot i)).toNat • x := by
  rcases le_total (D.pairing mu (D.coroot i)) 0 with h | h
  · simp [Int.toNat_of_nonpos h]
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le h
  rw [quantumDividedPower_normalizedF_smul i hx, hp, Int.toNat_natCast, zpow_natCast]
  congr 1
  rcases eq_or_ne (q ^ D.symmetrizer i) 0 with h0 | h0
  · rcases p with _ | _ | p <;> simp [h0]
  · rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h0), ← pow_mul, ← pow_add]
    congr 1
    cases p <;> simp; ring

/-- `fᵢ^(n)` maps `M_λ` into `M_(λ - nαᵢ)`. -/
theorem quantumDividedPower_normalizedF_smul_mem_weightSpace {w : M}
    (hw : w ∈ weightSpace D q M lam) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • w ∈
      weightSpace D q M (lam - n • D.root i) := by
  rw [quantumDividedPower_normalizedF_smul i hw]
  exact Submodule.smul_mem _ _ (quantumDividedPower_f_smul_mem_weightSpace hw i n _)

/-- `Kᵢ` acts on `fᵢ^(n) w`, for `w ∈ M_λ`, by `qᵢ^(⟨λ, hᵢ⟩ - 2n)`. -/
theorem simpleK_smul_quantumDividedPower_normalizedF_smul {w : M}
    (hw : w ∈ weightSpace D q M lam) (n : ℕ) :
    simpleK D q i • quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • w =
      (q ^ D.symmetrizer i) ^ (D.pairing lam (D.coroot i) - 2 * n) •
        quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • w := by
  rw [simpleK_smul_of_mem_weightSpace
    (quantumDividedPower_normalizedF_smul_mem_weightSpace i hw n) i,
    D.pairing_sub_nsmul_root_coroot_self]

/-- `Kᵢ⁻¹` acts on `fᵢ^(n) w`, for `w ∈ M_λ`, by `qᵢ^(-(⟨λ, hᵢ⟩ - 2n))`. -/
theorem simpleKInv_smul_quantumDividedPower_normalizedF_smul {w : M}
    (hw : w ∈ weightSpace D q M lam) (n : ℕ) :
    simpleKInv D q i • quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • w =
      (q ^ D.symmetrizer i) ^ (-(D.pairing lam (D.coroot i) - 2 * n)) •
        quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • w := by
  rw [simpleKInv_smul_of_mem_weightSpace
    (quantumDividedPower_normalizedF_smul_mem_weightSpace i hw n) i,
    D.pairing_sub_nsmul_root_coroot_self]

/-- On a vector `w ∈ M_λ` with `Eᵢw = 0`, `eᵢ fᵢ^(j+1) w = [⟨λ, hᵢ⟩ - j]_(qᵢ) fᵢ^(j) w` for
Kashiwara's generators `eᵢ = Kᵢ⁻¹Eᵢ` and `fᵢ = FᵢKᵢ`, when `[j+1]_(qᵢ) ≠ 0`. -/
theorem normalizedE_smul_quantumDividedPower_normalizedF_succ_smul {w : M}
    (hw : w ∈ weightSpace D q M lam) (he : e D q i • w = 0) {j : ℕ}
    (hj : quantumInteger (q ^ D.symmetrizer i) ((j : ℤ) + 1) ≠ 0) :
    normalizedE D q i • quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) (j + 1) • w =
      quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - j) •
        quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) j • w := by
  have hq : q ^ D.symmetrizer i ≠ 0 := ne_zero_of_sub_inv_ne_zero fun h => hj (by
    rw [quantumInteger_def, h, div_zero])
  -- The action of `eᵢ` on the string of `Fᵢ`.
  have hE : normalizedE D q i • quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (j + 1) • w =
      (quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - j) *
        ((q ^ D.symmetrizer i) ^ (D.pairing lam (D.coroot i) - 2 * j))⁻¹) •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) j • w := by
    rw [normalizedE_def, mul_smul, e_smul_quantumDividedPower_f_succ_smul i hw he hj]
    rw [smul_comm (simpleKInv D q i),
      simpleKInv_smul_of_mem_weightSpace (quantumDividedPower_f_smul_mem_weightSpace hw i j _) i,
      D.pairing_sub_nsmul_root_coroot_self, smul_smul, zpow_neg]
  rw [quantumDividedPower_normalizedF_smul i hw, quantumDividedPower_normalizedF_smul i hw,
    smul_comm (normalizedE D q i), hE]
  simp only [smul_smul]
  -- The scalars between `fᵢ^(n) w` and `Fᵢ^(n) w` for `n = j + 1` and `n = j` differ by the
  -- factor that `Kᵢ⁻¹` cancels.
  congr 1
  rw [Nat.add_sub_cancel, inv_pow_mul_zpow_pow_succ]
  have hz := zpow_ne_zero (D.pairing lam (D.coroot i) - 2 * j) hq
  field_simp

/-- On a weight vector, a word in the divided powers of the `fᵢ` agrees with the same word in the
divided powers of the `Fᵢ` up to a power of `q`. -/
theorem exists_list_prod_quantumDividedPower_normalizedF_smul
    (hm : m ∈ weightSpace D q M lam) (l : List (ι × ℕ)) :
    ∃ N : ℤ, (l.map fun p =>
        quantumDividedPower (q ^ D.symmetrizer p.1) (normalizedF D q p.1) p.2).prod • m =
      q ^ N • (l.map fun p =>
        quantumDividedPower (q ^ D.symmetrizer p.1) (f D q p.1) p.2).prod • m := by
  rcases eq_or_ne q 0 with rfl | hq
  · -- For `q = 0` the divided powers with positive exponents are zero, because `[1]! = 0`.
    refine ⟨0, ?_⟩
    rw [zpow_zero, one_smul]
    congr 3
    funext p
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · simp [h]
    · rw [zero_pow (D.symmetrizer_pos p.1).ne', quantumDividedPower_zero_left_of_ne_zero _ h.ne',
        quantumDividedPower_zero_left_of_ne_zero _ h.ne']
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons p l ih =>
    obtain ⟨N, hN⟩ := ih
    have hw := list_prod_quantumDividedPower_f_smul_mem_weightSpace hm
      (fun i => q ^ D.symmetrizer i) l
    simp only [List.map_cons, List.prod_cons, mul_smul]
    rw [hN, smul_comm, quantumDividedPower_normalizedF_smul p.1 hw, smul_smul]
    refine ⟨N + (D.symmetrizer p.1 * -(p.2 * (p.2 - 1) : ℕ) + D.symmetrizer p.1 *
      (D.pairing (lam - (l.map fun p => p.2 • D.root p.1).sum) (D.coroot p.1) * p.2)), ?_⟩
    congr 1
    simp only [zpow_add₀ hq, zpow_mul, zpow_natCast, zpow_neg, inv_pow]

/-- On `M_(λ+nαᵢ)`, `fᵢ^(n) w = c Fᵢ^(n) w` with `c = stringScalar D q i λ n`. -/
theorem quantumDividedPower_normalizedF_smul_eq_stringScalar {n : ℕ} {w : M}
    (hw : w ∈ weightSpace D q M (lam + n • D.root i)) :
    quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • w =
      stringScalar D q i lam n • quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w := by
  rw [quantumDividedPower_normalizedF_smul i hw, stringScalar_def]

/-- **Rescaling a string decomposition**: for `qᵢ ≠ 0`, if `uₙ = cₙ vₙ` with
`cₙ = stringScalar D q i λ n`, then `(vₙ)` is a string decomposition for `fᵢ` exactly when `(uₙ)`
is one for `Fᵢ`. -/
theorem isStringDecomposition_normalizedF_iff (hq : q ^ D.symmetrizer i ≠ 0) {u : M}
    {us vs : ℕ →₀ M} (h : ∀ n, us n = stringScalar D q i lam n • vs n) :
    IsStringDecomposition D q i (normalizedF D q i) lam u vs ↔
      IsStringDecomposition D q i (f D q i) lam u us := by
  have hc := stringScalar_ne_zero (lam := lam) i hq
  have hw : ∀ n, vs n ∈ weightSpace D q M (lam + n • D.root i) ↔
      us n ∈ weightSpace D q M (lam + n • D.root i) := fun n => by
    rw [h, Submodule.smul_mem_iff _ (hc n)]
  have he : ∀ n, e D q i • vs n = 0 ↔ e D q i • us n = 0 := fun n => by
    rw [h, smul_comm, smul_eq_zero_iff_right (hc n)]
  have hz : ∀ n, vs n ≠ 0 ↔ us n ≠ 0 := fun n => by
    rw [h, Ne, Ne, smul_eq_zero_iff_right (hc n)]
  have hsupp : vs.support = us.support := by
    ext n
    simp only [Finsupp.mem_support_iff, hz]
  have hsum : (∀ n, vs n ∈ weightSpace D q M (lam + n • D.root i)) →
      (vs.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n • w) =
        us.sum fun n w => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • w := by
    intro hvw
    rw [Finsupp.sum, Finsupp.sum, hsupp]
    exact Finset.sum_congr rfl fun n _ => by
      rw [quantumDividedPower_normalizedF_smul_eq_stringScalar i (hvw n), h, smul_comm]
  refine ⟨fun H => .mk (fun n => (hw n).mp (H.mem_weightSpace n))
    (fun n => (he n).mp (H.e_smul_eq_zero n)) (fun n hn => H.le_pairing ((hz n).mpr hn))
    (H.eq_sum.trans (hsum H.mem_weightSpace)), fun H => ?_⟩
  have hvw : ∀ n, vs n ∈ weightSpace D q M (lam + n • D.root i) := fun n =>
    (hw n).mpr (H.mem_weightSpace n)
  exact .mk hvw (fun n => (he n).mpr (H.e_smul_eq_zero n))
    (fun n hn => H.le_pairing ((hz n).mp hn)) (H.eq_sum.trans (hsum hvw).symm)

/-! ### Existence and uniqueness for `fᵢ = FᵢKᵢ` -/

/-- **Existence of the string decomposition** (Kashiwara 1993): for generic `qᵢ`, if `Eᵢ` and `Fᵢ`
act nilpotently on `u ∈ M_λ`, then `u = Σₙ fᵢ^(n) uₙ` for Kashiwara's `fᵢ = FᵢKᵢ`, with
`uₙ ∈ M_(λ+nαᵢ)`, `Eᵢuₙ = 0` and `uₙ = 0` unless `n ≤ ⟨λ + nαᵢ, hᵢ⟩`. -/
theorem exists_isStringDecomposition_normalizedF
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M}
    (hu : u ∈ weightSpace D q M lam) (hE : ∃ N : ℕ, e D q i ^ N • u = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • u = 0) :
    ∃ us : ℕ →₀ M, IsStringDecomposition D q i (normalizedF D q i) lam u us := by
  let : SMul (ℕ → K) (ℕ →₀ M) := Finsupp.pointwiseScalar
  obtain ⟨us, hus⟩ := exists_isStringDecomposition_f i hgen hu hE hF
  refine ⟨(fun n => (stringScalar D q i lam n)⁻¹) • us,
    (isStringDecomposition_normalizedF_iff i hgen.ne_zero fun n => ?_).mpr hus⟩
  rw [Finsupp.pointwiseScalar_smul_apply]
  exact (smul_inv_smul₀ (stringScalar_ne_zero i hgen.ne_zero n) (us n)).symm

/-- **Uniqueness of the string decomposition** for `fᵢ = FᵢKᵢ`, for generic `qᵢ`. -/
theorem IsStringDecomposition.unique_normalizedF {i : ι}
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M} {us vs : ℕ →₀ M}
    (hus : IsStringDecomposition D q i (normalizedF D q i) lam u us)
    (hvs : IsStringDecomposition D q i (normalizedF D q i) lam u vs) : us = vs := by
  let : SMul (ℕ → K) (ℕ →₀ M) := Finsupp.pointwiseScalar
  let g := stringScalar D q i lam
  have h := ((isStringDecomposition_normalizedF_iff i hgen.ne_zero (us := g • us)
      (Finsupp.pointwiseScalar_smul_apply g us)).mp hus).unique_f hgen
    ((isStringDecomposition_normalizedF_iff i hgen.ne_zero (us := g • vs)
      (Finsupp.pointwiseScalar_smul_apply g vs)).mp hvs)
  ext n
  have hn := DFunLike.congr_fun h n
  rw [Finsupp.pointwiseScalar_smul_apply, Finsupp.pointwiseScalar_smul_apply] at hn
  exact smul_right_injective M (stringScalar_ne_zero i hgen.ne_zero n) hn

/-- For generic `qᵢ`, the only string decomposition of `0` for `fᵢ = FᵢKᵢ` is the zero one. -/
theorem IsStringDecomposition.eq_zero_of_normalizedF {i : ι}
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {us : ℕ →₀ M}
    (h : IsStringDecomposition D q i (normalizedF D q i) lam 0 us) : us = 0 :=
  h.unique_normalizedF hgen isStringDecomposition_zero

/-- **The string decomposition for `Fᵢ` exists and is unique**, for generic `qᵢ`, for every vector
of a weight space on which `Eᵢ` and `Fᵢ` act nilpotently. -/
theorem existsUnique_isStringDecomposition_f
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) (hE : ∃ N : ℕ, e D q i ^ N • u = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • u = 0) :
    ∃! us : ℕ →₀ M, IsStringDecomposition D q i (f D q i) lam u us :=
  let ⟨us, hus⟩ := exists_isStringDecomposition_f i hgen hu hE hF
  ⟨us, hus, fun _ hvs => hvs.unique_f hgen hus⟩

/-- **The string decomposition for `fᵢ = FᵢKᵢ` exists and is unique**, for generic `qᵢ`, for every
vector of a weight space on which `Eᵢ` and `Fᵢ` act nilpotently. -/
theorem existsUnique_isStringDecomposition_normalizedF
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) (hE : ∃ N : ℕ, e D q i ^ N • u = 0)
    (hF : ∃ N : ℕ, f D q i ^ N • u = 0) :
    ∃! us : ℕ →₀ M, IsStringDecomposition D q i (normalizedF D q i) lam u us :=
  let ⟨us, hus⟩ := exists_isStringDecomposition_normalizedF i hgen hu hE hF
  ⟨us, hus, fun _ hvs => hvs.unique_normalizedF hgen hus⟩

end

/-- In a module integrable along `S ∋ i`, for generic `qᵢ`, every vector of a weight space has a
unique string decomposition for `Fᵢ`. -/
theorem IsIntegrableAlong.existsUnique_isStringDecomposition_f {S : Set ι} {lam : X}
    (hM : IsIntegrableAlong D q M S) {i : ι} (hi : i ∈ S)
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M}
    (hu : u ∈ weightSpace D q M lam) :
    ∃! us : ℕ →₀ M, IsStringDecomposition D q i (f D q i) lam u us :=
  QuantizedEnvelopingAlgebra.existsUnique_isStringDecomposition_f i hgen hu
    (hM.exists_pow_e_smul_eq_zero hi u) (hM.exists_pow_f_smul_eq_zero hi u)

/-- In an integrable module, for generic `qᵢ`, every vector of a weight space has a unique string
decomposition for `Fᵢ`. -/
theorem IsIntegrable.existsUnique_isStringDecomposition_f {lam : X}
    (hM : IsIntegrable D q M) (i : ι) (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) :
    ∃! us : ℕ →₀ M, IsStringDecomposition D q i (f D q i) lam u us :=
  (hM.isIntegrableAlong {i}).existsUnique_isStringDecomposition_f rfl hgen hu

/-- In a module integrable along `S ∋ i`, for generic `qᵢ`, every vector of a weight space has a
unique string decomposition for `fᵢ = FᵢKᵢ`. -/
theorem IsIntegrableAlong.existsUnique_isStringDecomposition_normalizedF {S : Set ι} {lam : X}
    (hM : IsIntegrableAlong D q M S) {i : ι} (hi : i ∈ S)
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M}
    (hu : u ∈ weightSpace D q M lam) :
    ∃! us : ℕ →₀ M, IsStringDecomposition D q i (normalizedF D q i) lam u us :=
  QuantizedEnvelopingAlgebra.existsUnique_isStringDecomposition_normalizedF i hgen hu
    (hM.exists_pow_e_smul_eq_zero hi u) (hM.exists_pow_f_smul_eq_zero hi u)

/-- In an integrable module, for generic `qᵢ`, every vector of a weight space has a unique string
decomposition for `fᵢ = FᵢKᵢ`. -/
theorem IsIntegrable.existsUnique_isStringDecomposition_normalizedF {lam : X}
    (hM : IsIntegrable D q M) (i : ι) (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {u : M} (hu : u ∈ weightSpace D q M lam) :
    ∃! us : ℕ →₀ M, IsStringDecomposition D q i (normalizedF D q i) lam u us :=
  (hM.isIntegrableAlong {i}).existsUnique_isStringDecomposition_normalizedF rfl hgen hu

/-! ### The strings `fᵢ^(k) u` -/

variable (D q M) in
/-- The sequences `fᵢ^(k) u` for Kashiwara's lowering generator `fᵢ = FᵢKᵢ`, where `u` is a weight
vector with `Eᵢ u = 0` and a weight `λ` such that `⟨λ, hᵢ⟩` is a natural number `n`. If `M` is
integrable along `i` and `qᵢ` is generic, then this is a string of length `n`: `fᵢ^(k) u = 0` for
`k > n`. -/
inductive IsKashiwaraString (i : ι) : (ℕ → M) → ℕ → Prop
  | intro {lam : X} {u : M} {n : ℕ} (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
      (hn : D.pairing lam (D.coroot i) = n) :
      IsKashiwaraString i
        (fun k => quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) k • u) n

/-- In a module integrable along `S ∋ i`, for generic `qᵢ`, every weight vector is a sum of members
of strings `fᵢ^(k) u` as in `IsKashiwaraString`. -/
theorem IsIntegrableAlong.isStringSum_isKashiwaraString {S : Set ι} {lam : X}
    (hM : IsIntegrableAlong D q M S) {i : ι} (hi : i ∈ S)
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {u : M}
    (hu : u ∈ weightSpace D q M lam) : IsStringSum (IsKashiwaraString D q M i) u := by
  obtain ⟨us, h, -⟩ := hM.existsUnique_isStringDecomposition_normalizedF hi hgen hu
  refine h.isStringSum fun n hn => ?_
  obtain ⟨m, hm⟩ := Int.le.dest (h.le_pairing hn)
  exact ⟨n + m, .intro (h.mem_weightSpace n) (h.e_smul_eq_zero n) (by rw [← hm, Nat.cast_add]),
    n.le_add_right m⟩

end TauCeti.QuantizedEnvelopingAlgebra
