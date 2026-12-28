/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Multiplicity

/-!
# Kostant's formula for the Weyl character

Let `P` be a root datum with a base, weight lattice `M` and finite Weyl group `W`. The Weyl
character `χ(λ) ∈ ℤ[M]` (`RootPairing.weylCharacter`) is the element with
`Δ · χ(λ) = ∑_{w ∈ W} sgn(w) e^{w ⬝ λ}`, where `Δ` is the Weyl denominator and `w ⬝ λ` is the dot
action, written without `ρ` as `w λ - ∑ β`, the sum over the positive roots `β` with `w⁻¹ β < 0`.
This file proves **Kostant's formula**: the coefficient of `χ(λ)` at `μ` is
`∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)`, with `p` the Kostant partition function.

For `λ = 0`, where `χ(0) = 1`, the formula says that `∑_{w ∈ W} sgn(w) p(w ⬝ 0 + ξ)` is `1` for
`ξ = 0` and `0` for `ξ ≠ 0`. This is the condition on `p` in the criterion
`RootPairing.eq_weylCharacter_of_coeff_eq_sum`, which recognizes `χ(λ)` from its coefficients.

## Main results

* `RootPairing.coeff_weylCharacter`: **Kostant's formula** for the coefficients of `χ(λ)`.
* `RootPairing.sum_weylSign_mul_kostantPartition`: the Kostant partition function satisfies the
  condition on `p` in that criterion.

## References

* B. Kostant, *A formula for the multiplicity of a weight*, Trans. Amer. Math. Soc. **93** (1959).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §24.2.
-/

public section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base) [P.IsReduced] [Fintype P.weylGroup]

/-- **Kostant's formula for the Weyl character**: the coefficient of `χ(λ)` at `μ` is
`∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)`, with `p` the Kostant partition function. -/
theorem coeff_weylCharacter (lam mu : M) : (weylCharacter P b lam).coeff mu =
    ∑ w : P.weylGroup, (weylSign P b w : ℤ) * (kostantPartition P b
      (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i - mu) : ℤ) := by
  rw [← sum_coeff_mul_weylDenominator_mul_kostantPartition P b, ← kostantPairing_apply, mul_comm,
    weylDenominator_mul_weylCharacter, dotAlternatization_single, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_zsmul, kostantPairing_single, one_mul, smul_eq_mul]

open Classical in
/-- The Kostant partition function `p` satisfies `∑_{w ∈ W} sgn(w) p(w ⬝ 0 + ξ) = 0` for `ξ ≠ 0`,
and the sum is `1` for `ξ = 0`. -/
theorem sum_weylSign_mul_kostantPartition (ξ : M) :
    ∑ w : P.weylGroup, (weylSign P b w : ℤ) * (kostantPartition P b
      (ξ - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) : ℤ) = if ξ = 0 then 1 else 0 := by
  have h := coeff_weylCharacter P b 0 (-ξ)
  simp only [smul_zero, zero_sub, sub_neg_eq_add, neg_add_eq_sub, weylCharacter_zero] at h
  rw [← h, one_def, coeff_single, Finsupp.single_apply]
  simp

end RootPairing
