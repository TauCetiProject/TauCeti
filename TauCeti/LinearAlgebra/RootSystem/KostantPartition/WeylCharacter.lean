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
This file relates it to formulas for single coefficients.

* Its coefficients are `∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)`, with `p` the Kostant partition function.
* Conversely, let `p : M → ℤ` be any function with `∑_{w ∈ W} sgn(w) p(w ⬝ 0 + ξ) = 0` for `ξ ≠ 0`,
  and `= 1` for `ξ = 0`. If the coefficients of `f ∈ ℤ[M]` are `∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)`, then
  `f = χ(λ)`. So a module whose weight multiplicities are given by such a formula has character
  `χ(λ)`, and the function `p` need not be computed. For a category of highest-weight
  modules, `p (ν - μ)` is the multiplicity of `μ` in the Verma module `M(ν)`, and the condition on
  `p` is the formula for the trivial module.

## Main results

* `RootPairing.coeff_weylCharacter`: **Kostant's formula** for the coefficients of `χ(λ)`.
* `RootPairing.eq_weylCharacter_of_coeff_eq_sum`: the criterion for `f = χ(λ)`.
* `RootPairing.sum_weylSign_mul_kostantPartition`: the Kostant partition function satisfies the
  condition on `p`.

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
  let φ : AddMonoidAlgebra ℤ M →+ ℤ :=
    (Finsupp.linearCombination ℤ fun x ↦ (kostantPartition P b (x - mu) : ℤ)).toAddMonoidHom.comp
      coeffAddEquiv.toAddMonoidHom
  have hφ (g : AddMonoidAlgebra ℤ M) :
      φ g = g.coeff.sum fun x c ↦ c * (kostantPartition P b (x - mu) : ℤ) := by
    simp [φ, Finsupp.linearCombination_apply]
  rw [← sum_coeff_mul_weylDenominator_mul_kostantPartition P b, ← hφ, mul_comm,
    weylDenominator_mul_weylCharacter, dotAlternatization_single, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_zsmul, hφ, coeff_single, Finsupp.sum_single_index (zero_mul _), one_mul, smul_eq_mul]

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

variable {P b} in
open Classical in
/-- **A criterion for the Weyl character.** Let `p : M → ℤ` satisfy
`∑_{w ∈ W} sgn(w) p(w ⬝ 0 + ξ) = 0` for `ξ ≠ 0`, and `= 1` for `ξ = 0`. If the coefficient of
`f ∈ ℤ[M]` at every `μ` is `∑_{w ∈ W} sgn(w) p(w ⬝ λ - μ)`, then `f` is the Weyl character
`χ(λ)`. -/
theorem eq_weylCharacter_of_coeff_eq_sum {p : M → ℤ}
    (hp : ∀ ξ, ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
      p (ξ - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) = if ξ = 0 then 1 else 0)
    {f : AddMonoidAlgebra ℤ M} {lam : M}
    (hf : ∀ mu, f.coeff mu = ∑ w : P.weylGroup, (weylSign P b w : ℤ) *
      p (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i - mu)) :
    f = weylCharacter P b lam := by
  -- The coefficient of `Δ f = J(1) f` at `μ` is a double sum over `W`; sum first over the factor
  -- `J(1)`.
  refine (eq_weylCharacter_iff P b).mpr (AddMonoidAlgebra.ext (Finsupp.ext fun mu ↦ ?_))
  rw [← dotAlternatization_one, one_def, dotAlternatization_single, dotAlternatization_single,
    Finset.sum_mul]
  simp only [smul_zero, zero_sub, smul_mul_assoc, coeff_sum, coeff_smul, sum_apply,
    smul_apply, coeff_single_mul_apply, one_mul, neg_neg, hf, coeff_single,
    Finsupp.single_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ite_congr (propext (eq_comm.trans sub_eq_zero.symm)) (fun _ ↦ rfl) (fun _ ↦ rfl) |>.trans
    (hp (w • lam - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i - mu)).symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_left_comm]
  congr 3
  abel

end RootPairing
