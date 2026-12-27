/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Dominance
import TauCeti.LinearAlgebra.RootSystem.KostantPartition.WeylCharacter

/-!
# Invariant forms on the weights of a Weyl character

Let `P` be a finite reduced root datum over `ℤ` with a base, weight lattice `M` and Weyl group `W`,
and let `(·, ·)` be a positive semidefinite invariant form on `M` with integer values. The form may
be degenerate: it can vanish on weights that are orthogonal to all coroots. The weights of the
Weyl character `χ(λ) ∈ ℤ[M]` are the `μ` at which its coefficient is not zero. This file proves that
`(μ, μ) ≤ (λ, λ)` for every weight `μ` of `χ(λ)`, with equality exactly when `μ` is conjugate to `λ`
under `W`.

The weight `λ` need not be dominant. If it is, all its conjugates are weights of `χ(λ)`, with
coefficient `1` (`RootPairing.coeff_weylCharacter_smul_self`). An invariant form with rational
values on a finitely generated `M` has a positive multiple with integer values, so the statements
apply to it.

For the proof, the coefficients of `χ(λ)` are constant on the orbits of `W`, so `μ` can be taken
dominant. Then `μ ≤ w λ` for some `w ∈ W`, and this gives `(μ, μ) ≤ (w λ, w λ) = (λ, λ)`.

## Main results

* `RootPairing.InvariantForm.form_self_le_of_coeff_weylCharacter_ne_zero`: the inequality.
* `RootPairing.InvariantForm.form_self_eq_iff_of_coeff_weylCharacter_ne_zero`: the case of equality.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §13.4 and §21.3.
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Finite ι]
  {b : P.Base} [P.IsReduced] {lam mu : M}

/-- Every weight of `χ(λ)` has a dominant conjugate, which lies below a conjugate of `λ`. -/
private theorem exists_mem_dominantChamber_and_rootConeLE
    (h : (weylCharacter P b lam).coeff mu ≠ 0) :
    ∃ v w : P.weylGroup, v • mu ∈ dominantChamber P b ∧ P.rootConeLE b (v • mu) (w • lam) := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨v, hv⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b mu
  rw [← (isWeylInvariant_weylCharacter P b lam).coeff_smul v] at h
  obtain ⟨w, hw⟩ := exists_rootLE_smul_of_coeff_weylCharacter_ne_zero h
  exact ⟨v, w, hv, P.rootConeLE_of_rootLE b hw⟩

/-- **Every weight `μ` of the Weyl character `χ(λ)` satisfies `(μ, μ) ≤ (λ, λ)`**, for a positive
semidefinite invariant form, which may be degenerate. The weight `λ` need not be dominant. -/
theorem InvariantForm.form_self_le_of_coeff_weylCharacter_ne_zero (B : P.InvariantForm)
    (hB : ∀ v, 0 ≤ B.form v v) (h : (weylCharacter P b lam).coeff mu ≠ 0) :
    B.form mu mu ≤ B.form lam lam := by
  obtain ⟨v, w, hv, hle⟩ := exists_mem_dominantChamber_and_rootConeLE h
  simpa only [InvariantForm.apply_weylGroup_smul] using B.form_self_le_of_rootConeLE hB hv hle

/-- **A weight `μ` of the Weyl character `χ(λ)` satisfies `(μ, μ) = (λ, λ)` exactly when it is a
Weyl conjugate of `λ`**, for a positive semidefinite invariant form, which may be degenerate. The
weight `λ` need not be dominant. For dominant `λ` every conjugate is a weight of `χ(λ)`,
with coefficient `1` (`RootPairing.coeff_weylCharacter_smul_self`). -/
theorem InvariantForm.form_self_eq_iff_of_coeff_weylCharacter_ne_zero (B : P.InvariantForm)
    (hB : ∀ v, 0 ≤ B.form v v) (h : (weylCharacter P b lam).coeff mu ≠ 0) :
    B.form mu mu = B.form lam lam ↔ ∃ w : P.weylGroup, w • lam = mu := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨v, w, hv, hle⟩ := exists_mem_dominantChamber_and_rootConeLE h
    have hvw := B.eq_of_rootConeLE_of_form_self_eq hB hv hle
      (by simpa only [InvariantForm.apply_weylGroup_smul] using heq)
    exact ⟨v⁻¹ * w, by rw [mul_smul, ← hvw, inv_smul_smul]⟩
  · rintro ⟨w, rfl⟩
    exact InvariantForm.apply_weylGroup_smul P w lam lam

end RootPairing
