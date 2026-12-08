/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Expand
public import TauCeti.LinearAlgebra.LinearMap.LeftInverse

/-!
# The map `1 - φ` on `ψ`-fixed vectors need not be surjective

For a linear endomorphism `φ` with a left inverse `ψ`, the map `1 - φ` sends the `ψ`-fixed
vectors into the kernel of `ψ` (`LinearMap.fixedSubmoduleToKer`). It need not be onto: on `R[X]`
take `φ = expand 3` and its left inverse `ψ = contract 3`. The variable `X` lies in the kernel of
`ψ`, but if `x - φ x = X` with `ψ x = x`, then `x` has coefficient `1` at every power of `3`,
which no polynomial has.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), §4.2.
-/

public section

open Function Polynomial

namespace LinearMap

/-- The map `1 - φ` from the `ψ`-fixed vectors to the kernel of `ψ` need not be surjective, even
though `ψ ∘ φ = id`. For instance, on `R[X]` take `φ = expand 3` and its left inverse
`ψ = contract 3`: the variable `X` lies in the kernel of `ψ` but is not `x - φ x` for any
`ψ`-fixed `x`. -/
theorem exists_not_surjective_fixedSubmoduleToKer (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (φ ψ : R[X] →ₗ[R] R[X]) (h : LeftInverse ψ φ), ¬ Surjective (fixedSubmoduleToKer h) := by
  have h3 : (3 : ℕ) ≠ 0 := by norm_num
  refine ⟨(expand R 3).toLinearMap, contractLinearMap h3,
    fun x ↦ (contractLinearMap_apply h3 _).trans (contract_expand _ h3), fun hs ↦ ?_⟩
  have hX : X ∈ ker (contractLinearMap (R := R) h3) := by
    rw [mem_ker]
    ext n
    simp only [coeff_contractLinearMap, coeff_X, coeff_zero, ite_eq_right_iff]
    omega
  obtain ⟨⟨x, hx⟩, hxX⟩ := hs ⟨X, hX⟩
  rw [mem_fixedSubmodule_iff] at hx
  have hx1 : x.coeff 1 = 1 := by
    have hsub : x - expand R 3 x = X :=
      (coe_fixedSubmoduleToKer_apply _ _).symm.trans (congrArg Subtype.val hxX)
    have := congrArg (fun p : R[X] ↦ p.coeff 1) hsub
    simpa [coeff_expand (by norm_num : 0 < 3)] using this
  -- A `ψ`-fixed polynomial has `x.coeff n = x.coeff (n * 3)`, so `x.coeff 1 = x.coeff (3 ^ k)`.
  have hpow (k : ℕ) : x.coeff (3 ^ k) = 1 := by
    induction k with
    | zero => simpa using hx1
    | succ k ih => rw [pow_succ, ← coeff_contractLinearMap h3, hx, ih]
  have hlt : x.natDegree < 3 ^ x.natDegree := Nat.lt_pow_self (by norm_num)
  exact one_ne_zero ((hpow _).symm.trans (coeff_eq_zero_of_natDegree_lt hlt))

end LinearMap
