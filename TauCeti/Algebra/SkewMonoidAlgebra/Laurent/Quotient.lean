/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Support
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Division

/-!
# Cyclic quotients of skew Laurent operator rings

Let `L` be a division ring with an action of `ℤ` and let `D = L[Φ, Φ⁻¹; σ]` be the skew Laurent
operator ring. For a nonzero operator `P`, the cyclic left module `D ⧸ D P` is a left
`L`-vector space whose dimension is the support width `P.degWidth`: after multiplying `P` on the
left by a unit, it becomes monic and supported in `[0, n]` with nonzero constant coefficient, and
the classes of `Φ⁰, …, Φⁿ⁻¹` form a basis by right division. For `P = 0` the quotient is `D`
itself, which is infinite-dimensional, so its `Module.finrank` is `0 = degWidth 0`.

Consequently isomorphic cyclic `D`-modules have generators of equal support width. For a
difference module presented by a cyclic vector this width is the rank.

## Main results

* `SkewMonoidAlgebra.finrank_quotient_span_eq_degWidth`: `finrank L (D ⧸ D P) = P.degWidth`.
* `SkewMonoidAlgebra.degWidth_eq_of_linearEquiv`: an isomorphism `D ⧸ D P ≃ D ⧸ D Q` of left
  `D`-modules forces `P.degWidth = Q.degWidth`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.1.1.
-/

public section

open Module Multiplicative

namespace SkewMonoidAlgebra

section Window

variable {L : Type*} [Semiring L]

/-- The operators supported in `[0, n)` form an `L`-submodule. -/
private def window (n : ℕ) : Submodule L (SkewMonoidAlgebra L (Multiplicative ℤ)) where
  carrier := {f | ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → f.coeff (ofAdd i) = 0}
  add_mem' hf hg i hi := by simp [coeff_add, hf i hi, hg i hi]
  zero_mem' i _ := by simp
  smul_mem' c f hf i hi := by simp [coeff_smul, hf i hi]

/-- The monomials `Φ⁰, …, Φⁿ⁻¹` with coefficient one. -/
private noncomputable def windowMonomial (n : ℕ) (i : Fin n) :
    SkewMonoidAlgebra L (Multiplicative ℤ) :=
  single (ofAdd (i : ℤ)) 1

private theorem linearIndependent_windowMonomial (n : ℕ) :
    LinearIndependent L (windowMonomial (L := L) n) :=
  (basisSingleOne (k := L) (G := Multiplicative ℤ)).linearIndependent.comp
    (fun i : Fin n ↦ ofAdd (i : ℤ)) fun i j h ↦ Fin.ext (by exact_mod_cast ofAdd.injective h)

private theorem linearCombination_windowMonomial_mem_window {n : ℕ} (c : Fin n → L) :
    Fintype.linearCombination L (windowMonomial (L := L) n) c ∈ window n := by
  rw [Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ fun j hj ↦ ?_
  simp only [windowMonomial, coeff_single_apply, ofAdd.injective.eq_iff]
  split_ifs with h
  · omega
  · rfl

end Window

variable {L : Type*} [DivisionRing L] [MulSemiringAction (Multiplicative ℤ) L]

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

/-- For a monic operator supported in `[0, n]` with nonzero constant coefficient, the classes of
`Φ⁰, …, Φⁿ⁻¹` give an `L`-linear bijection `(Fin n → L) → D ⧸ D P`. -/
private theorem bijective_mkQ_comp_linearCombination {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hP₀ : P.coeff (ofAdd 0) ≠ 0) :
    Function.Bijective (((Ideal.span {P}).mkQ.restrictScalars L).comp
      (Fintype.linearCombination L (windowMonomial (L := L) n))) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_, fun x ↦ ?_⟩
  · set f := Fintype.linearCombination L (windowMonomial (L := L) n) c with hfdef
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hc
    have hwin (i : ℤ) (hi : i < 0 ∨ 0 + (n : ℤ) ≤ i) : f.coeff (ofAdd i) = 0 :=
      linearCombination_windowMonomial_mem_window c i (by omega)
    have hf0 : f = 0 := (eq_of_mul_add_eq_mul_add_of_isRightRegular (b := 0)
      (by rw [hmonic]; exact isRegular_one.right) hP hP₀.isUnit.isRegular.right
      (q := q) (q' := 0) (r := 0) (r' := f) (by rw [hq, add_zero, zero_mul, zero_add])
      (fun _ _ ↦ by simp) hwin).2.symm
    ext i
    have hsum : ∑ i, c i • windowMonomial (L := L) n i = 0 := by
      rw [← Fintype.linearCombination_apply, ← hfdef, hf0]
    have hli := linearIndependent_windowMonomial (L := L) n
    exact Fintype.linearIndependent_iff.mp hli c hsum i
  · obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨q, r, hqr, hr⟩ :=
      exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hmonic hP hP₀.isUnit g
    refine ⟨fun i ↦ r.coeff (ofAdd (i : ℤ)), ?_⟩
    have hr' : Fintype.linearCombination L (windowMonomial (L := L) n)
        (fun i ↦ r.coeff (ofAdd (i : ℤ))) = r := by
      rw [Fintype.linearCombination_apply]
      simp_rw [windowMonomial, smul_single, smul_eq_mul, mul_one]
      exact sum_single_coeff_of_window r hr
    rw [LinearMap.comp_apply, hr', LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, hqr, sub_add_cancel_right]
    exact (Ideal.span {P}).neg_mem (Ideal.mul_mem_left _ q (Ideal.mem_span_singleton_self P))

omit [MulSemiringAction (Multiplicative ℤ) L] in
/-- The skew Laurent operator ring is infinite-dimensional over its coefficients. -/
private theorem finrank_skewLaurent : finrank L D = 0 :=
  (finrank_eq_nat_card_basis (basisSingleOne (k := L) (G := Multiplicative ℤ))).trans
    Nat.card_eq_zero_of_infinite

/-- **Dimension of a cyclic module.** The quotient of the skew Laurent operator ring by the left
ideal generated by `P` has dimension `P.degWidth` over the coefficients. For `P = 0` both sides
are zero, the quotient being infinite-dimensional. -/
theorem finrank_quotient_span_eq_degWidth (P : D) :
    finrank L (D ⧸ Ideal.span {P}) = P.degWidth := by
  by_cases hP : P = 0
  · subst hP
    rw [degWidth_zero, ← finrank_skewLaurent (L := L)]
    exact ((Submodule.quotEquivOfEqBot (Ideal.span {(0 : D)})
      (Ideal.span_singleton_eq_bot.mpr rfl)).restrictScalars L).finrank_eq
  obtain ⟨u, hmonic, hwin, h₀⟩ := exists_unit_mul_monic hP
  rw [← Ideal.span_singleton_mul_left_unit u.isUnit P, ← (LinearEquiv.ofBijective _
    (bijective_mkQ_comp_linearCombination hmonic hwin h₀)).finrank_eq, Module.finrank_fin_fun L]

/-- Isomorphic cyclic modules over the skew Laurent operator ring have generators of equal
support width. -/
theorem degWidth_eq_of_linearEquiv {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) : P.degWidth = Q.degWidth := by
  rw [← finrank_quotient_span_eq_degWidth, ← finrank_quotient_span_eq_degWidth,
    (e.restrictScalars L).finrank_eq]

end SkewMonoidAlgebra
