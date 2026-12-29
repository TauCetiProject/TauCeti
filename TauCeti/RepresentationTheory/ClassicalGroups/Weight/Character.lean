/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Decomposition
public import Mathlib.RepresentationTheory.Character
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Weight multiplicities from torus characters

For a finite-dimensional representation whose integer weight spaces span the carrier and whose
weight characters separate weights, its
character on the diagonal torus is the sum of the weight characters with their multiplicities.
Consequently, if that character is the evaluation of a polynomial, its coefficients are the
dimensions of the corresponding weight spaces. This identifies combinatorial character
coefficients with representation-theoretic multiplicities.

Coefficient recovery requires an infinite coefficient field and spanning integer weight spaces.
It identifies coefficients with dimensions cast into the field; in characteristic zero,
this determines the dimensions as natural numbers.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Lecture 15.
* Formal sources: `LinearMap.trace_eq_sum_trace_restrict'` and
  `TauCeti.linearIndependent_weightCharHom` (Artin's independence of torus characters).
-/

public section

open TauCeti

namespace Representation

universe u v

variable {K : Type u} [Field K] {n : ℕ}
  {W : Type v} [AddCommGroup W] [Module K W] [Module.Finite K W]

omit [Module.Finite K W] in
/-- The diagonal torus preserves every weight space. -/
theorem mapsTo_diagonal_weightSpace
    (ρ : Representation K (Matrix.GeneralLinearGroup (Fin n) K) W) (l : Fin n → ℤ)
    (t : Fin n → Kˣ) :
    Set.MapsTo (ρ (Matrix.GeneralLinearGroup.diagonal t)) (weightSpace ρ l)
      (weightSpace ρ l) := by
  intro w hw
  rw [apply_of_mem_weightSpace hw]
  exact Submodule.smul_mem _ _ hw

omit [Module.Finite K W] in
/-- A point of the diagonal torus acts on a weight space as a scalar, the value of the weight
character. -/
theorem restrict_diagonal_weightSpace
    (ρ : Representation K (Matrix.GeneralLinearGroup (Fin n) K) W) (l : Fin n → ℤ)
    (t : Fin n → Kˣ) :
    (ρ (Matrix.GeneralLinearGroup.diagonal t)).restrict
        (fun _ hw => ρ.mapsTo_diagonal_weightSpace l t hw) =
      weightCharHom K l t • 1 := by
  ext w
  rw [LinearMap.coe_restrict_apply]
  simpa only [LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_smul,
    weightCharHom_apply] using apply_of_mem_weightSpace w.property t

/-- The torus character is the sum of the weight characters with their multiplicities,
provided the integer weight spaces span the representation and weight characters separate
weights. -/
theorem character_diagGL_eq_sum_finrank_weightSpace
    (ρ : Representation K (Matrix.GeneralLinearGroup (Fin n) K) W)
    (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (hρ : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤) (t : Fin n → Kˣ) :
    ρ.character (Matrix.GeneralLinearGroup.diagonal t) =
      ∑ l ∈ (finite_setOf_weightSpace_ne_bot hchar ρ).toFinset,
        (Module.finrank K (weightSpace ρ l) : K) * weightCharHom K l t := by
  classical
  rw [Representation.character, LinearMap.trace_eq_sum_trace_restrict'
    (isInternal_weightSpace_of_iSup_eq_top hchar hρ)
      (finite_setOf_weightSpace_ne_bot hchar ρ) (ρ.mapsTo_diagonal_weightSpace · t)]
  simp only [restrict_diagonal_weightSpace, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]

/-- The torus character is the sum, over all weights, of the weight characters with their
multiplicities, provided the integer weight spaces span the representation and weight characters
separate weights. -/
theorem character_diagGL_eq_finsum_finrank_weightSpace
    (ρ : Representation K (Matrix.GeneralLinearGroup (Fin n) K) W)
    (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (hρ : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤) (t : Fin n → Kˣ) :
    ρ.character (Matrix.GeneralLinearGroup.diagonal t) =
      ∑ᶠ l : Fin n → ℤ, (Module.finrank K (weightSpace ρ l) : K) * weightCharHom K l t := by
  rw [character_diagGL_eq_sum_finrank_weightSpace ρ hchar hρ t, eq_comm]
  refine finsum_eq_sum_of_support_subset _ fun l hl ↦ ?_
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  rintro hbot
  apply hl
  simp only [Submodule.finrank_eq_zero.mpr hbot, Nat.cast_zero, zero_mul]

/-- If a torus character is represented by a polynomial, the coefficient of each monomial
is the dimension of its integer weight space, cast into the coefficient field.
In characteristic zero this recovers the dimension as a natural number. -/
theorem coeff_eq_finrank_weightSpace_of_character_diagGL [Infinite K]
    (ρ : Representation K (Matrix.GeneralLinearGroup (Fin n) K) W)
    (hρ : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤) (P : MvPolynomial (Fin n) K)
    (hP : ∀ t : Fin n → Kˣ, ρ.character (Matrix.GeneralLinearGroup.diagonal t) =
      MvPolynomial.eval (fun i => (t i : K)) P) (d : Fin n →₀ ℕ) :
    P.coeff d = (Module.finrank K (weightSpace ρ (fun i => (d i : ℤ))) : K) := by
  classical
  let e : (Fin n →₀ ℕ) → (Fin n → ℤ) := fun d i => (d i : ℤ)
  have he : Function.Injective e := by
    intro d d' h
    ext i
    exact Nat.cast_injective (congrFun h i)
  have hs : Function.support (fun l => (Module.finrank K (weightSpace ρ l) : K)) ⊆
      {l | weightSpace ρ l ≠ ⊥} := by
    intro l hl hbot
    exact hl (by dsimp only; rw [hbot]; simp)
  let a : (Fin n → ℤ) →₀ K := Finsupp.ofSupportFinite
    (fun l => (Module.finrank K (weightSpace ρ l) : K))
    ((finite_setOf_weightSpace_ne_bot weightChar_injective ρ).subset hs)
  have hcomb : Finsupp.linearCombination K (fun l => ⇑(weightCharHom K l)) a =
      Finsupp.linearCombination K (fun l => ⇑(weightCharHom K l))
        (Finsupp.mapDomain e P.coeff) := by
    rw [Finsupp.linearCombination_apply_of_mem_supported K
      (s := (finite_setOf_weightSpace_ne_bot weightChar_injective ρ).toFinset) (by
        simpa only [Finsupp.mem_supported, a, Finsupp.ofSupportFinite_support,
          Set.Finite.coe_toFinset] using hs), Finsupp.linearCombination_mapDomain]
    ext t
    rw [Finset.sum_apply]
    simp only [a, Finsupp.ofSupportFinite_coe, Pi.smul_apply, smul_eq_mul]
    rw [← ρ.character_diagGL_eq_sum_finrank_weightSpace weightChar_injective hρ, hP t,
      Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    simp [e, weightCharHom_apply, weightChar_apply, torusCharacter_def]
  have ha := LinearIndependent.finsuppLinearCombination_injective
    (linearIndependent_weightCharHom (K := K) (κ := Fin n)) hcomb
  have h := congrArg (fun b : (Fin n → ℤ) →₀ K => b (e d)) ha
  simpa only [a, Finsupp.ofSupportFinite_coe, Finsupp.mapDomain_apply_of_injective he] using h.symm

end Representation
