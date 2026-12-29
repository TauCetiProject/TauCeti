/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basis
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
this determines the dimensions as natural numbers. There a polynomial character is moreover the sum
of the monomials of the weights of any basis of weight vectors, and these weights have nonnegative
entries (`Module.Basis.exists_eq_sum_monomial_of_character_diagonal`).

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Lecture 15.
* Formal sources: `LinearMap.trace_eq_sum_trace_restrict'` and
  `TauCeti.linearIndependent_weightCharHom` (Artin's independence of torus characters).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 2 to Chapter 7, pp. 446–448.
* `Module.Basis.exists_eq_sum_monomial_of_character_diagonal` is adapted from
  `EnumerativeCombinatorics.exists_charLaurent_eq_sum_monomial` in
  `EnumerativeCombinatorics/GLRepresentation/CompositionPlethysm.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0, by Colin Defant). There the representation
  is polynomial over `ℂ`; here the character is assumed to be a polynomial, and the proof uses the
  independence of torus characters.
-/

public section

open TauCeti

universe u v

/-- The value of a polynomial `P` at the entries of `t` is the combination of the weight
characters `t ↦ t ^ d`, for the monomials `d` of `P`, with the coefficients of `P`. -/
theorem TauCeti.linearCombination_weightCharHom_mapDomain {K : Type u} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) :
    Finsupp.linearCombination K (fun l ↦ ⇑(weightCharHom K l))
        (Finsupp.mapDomain (fun (d : Fin n →₀ ℕ) i ↦ (d i : ℤ)) P.coeff) =
      fun t ↦ MvPolynomial.eval (fun i ↦ (t i : K)) P := by
  ext t
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [weightCharHom_apply, weightChar_apply, torusCharacter_def]

namespace Representation

variable {K : Type u} [Field K] {n : ℕ}
  {W : Type v} [AddCommGroup W] [Module K W] [Module.Finite K W]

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
  have hmaps (l : Fin n → ℤ) :
      Set.MapsTo (ρ (Matrix.GeneralLinearGroup.diagonal t)) (weightSpace ρ l)
          (weightSpace ρ l) := by
    intro w hw
    rw [apply_of_mem_weightSpace hw]
    exact Submodule.smul_mem _ _ hw
  have hrestrict (l : Fin n → ℤ) :
      (ρ (Matrix.GeneralLinearGroup.diagonal t)).restrict (fun w hw => hmaps l hw) =
        weightCharHom K l t • LinearMap.id := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    rw [LinearMap.coe_restrict_apply]
    simpa only [LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_smul, weightCharHom_apply] using apply_of_mem_weightSpace w.property t
  rw [Representation.character, LinearMap.trace_eq_sum_trace_restrict'
    (isInternal_weightSpace_of_iSup_eq_top hchar hρ)
      (finite_setOf_weightSpace_ne_bot hchar ρ) hmaps]
  simp only [hrestrict, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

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
          Set.Finite.coe_toFinset] using hs), linearCombination_weightCharHom_mapDomain]
    ext t
    rw [Finset.sum_apply]
    simp only [a, Finsupp.ofSupportFinite_coe, Pi.smul_apply, smul_eq_mul]
    rw [← ρ.character_diagGL_eq_sum_finrank_weightSpace weightChar_injective hρ, hP t]
  have ha := LinearIndependent.finsuppLinearCombination_injective
    (linearIndependent_weightCharHom (K := K) (κ := Fin n)) hcomb
  have h := congrArg (fun b : (Fin n → ℤ) →₀ K => b (e d)) ha
  simpa only [a, Finsupp.ofSupportFinite_coe, Finsupp.mapDomain_apply_of_injective he] using h.symm

end Representation

/-- **A polynomial torus character is a sum of monomials.** If `b` consists of weight vectors of
`ρ`, of weights `a j`, and the character at `diag(t)` is a polynomial `P` in `t`, over a field of
characteristic zero, then the weights have nonnegative entries and `P` is the sum of their
monomials. -/
theorem Module.Basis.exists_eq_sum_monomial_of_character_diagonal {K : Type u} [Field K]
    [CharZero K] {n : ℕ} {W : Type v} [AddCommGroup W] [Module K W] {ι : Type*} [Fintype ι]
    {ρ : Representation K (Matrix.GeneralLinearGroup (Fin n) K) W} (b : Module.Basis ι K W)
    {a : ι → Fin n → ℤ} (hb : ∀ j, b j ∈ weightSpace ρ (a j)) {P : MvPolynomial (Fin n) K}
    (hP : ∀ t : Fin n → Kˣ, ρ.character (Matrix.GeneralLinearGroup.diagonal t) =
      MvPolynomial.eval (fun i ↦ (t i : K)) P) :
    ∃ c : ι → Fin n →₀ ℕ, (∀ j i, a j i = c j i) ∧
      P = ∑ j, MvPolynomial.monomial (c j) 1 := by
  classical
  let e : (Fin n →₀ ℕ) → (Fin n → ℤ) := fun d i ↦ (d i : ℤ)
  have he : Function.Injective e := fun d d' h ↦ Finsupp.ext fun i ↦
    Nat.cast_injective (congrFun h i)
  have hinj := LinearIndependent.finsuppLinearCombination_injective
    (linearIndependent_weightCharHom (K := K) (κ := Fin n))
  -- by independence of the weight characters, the monomials of `P` are the weights
  have hcomb : ∑ j, Finsupp.single (a j) (1 : K) = Finsupp.mapDomain e P.coeff := by
    refine hinj ?_
    rw [linearCombination_weightCharHom_mapDomain]
    ext t
    rw [← hP t, b.character_diagonal_eq_sum hb]
    simp [weightCharHom_apply, weightChar_apply, torusCharacter_def]
  -- in characteristic zero the coefficient of each weight is nonzero
  have hrange (j : ι) : ∃ d, e d = a j := by
    by_contra! h
    have hzero := Finsupp.mapDomain_of_notMem_range P.coeff (a j) (by simpa using h)
    rw [← hcomb, sum_apply] at hzero
    simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_eq_zero,
      Finset.card_eq_zero] at hzero
    exact Finset.filter_eq_empty_iff.mp hzero (Finset.mem_univ j) rfl
  choose c hc using hrange
  refine ⟨c, fun j i ↦ (congrFun (hc j) i).symm, ?_⟩
  -- so `P` is recovered, since distinct monomials are distinct weights
  refine MvPolynomial.ext _ _ fun d ↦ ?_
  have h := congrArg (fun f : (Fin n → ℤ) →₀ K ↦ f (e d)) hcomb
  simp only [Finsupp.mapDomain_apply_of_injective he, sum_apply, ← hc,
    Finsupp.single_apply, he.eq_iff] at h
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  exact h.symm
