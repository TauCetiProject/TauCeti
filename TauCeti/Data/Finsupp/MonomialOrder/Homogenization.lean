/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Equiv
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The monomial order for homogenized polynomials

Homogenizing a polynomial in the variables `σ` adds one variable `t`. A monomial order `m` on the
exponents of the variables `σ` extends to the larger set of variables: compare the exponents of the
original variables by `m`, and break ties by the exponent of `t`. For this order, setting `t = 1` in
a homogeneous polynomial keeps its leading coefficient and forgets the exponent of `t` in its
leading exponent (`MonomialOrder.degree_dehomogenize`).

Homogeneous coordinates are indexed by `Fin (n + 1)`, as for `TauCeti.dehomogenize` and
`Ideal.homogenization`, and the added variable is the one with index `i`. The original variables
`σ` are numbered by an equivalence `e : σ ≃ Fin n`, and `s : σ` corresponds to the coordinate
`i.succAbove (e s)`.

## Main definitions

* `Finsupp.dehomogenizeExponent e i`: the exponent of the original variables in a monomial in the
  homogeneous coordinates.
* `MonomialOrder.homogenization m e i`: the extended monomial order.

## Main statements

* `Finsupp.eq_of_dehomogenizeExponent_eq_of_degree_eq`: an exponent is determined by its total
  degree and the exponents of the original variables.
* `Finsupp.exists_dehomogenizeExponent_eq`: every exponent `b` of the original variables is
  completed to an exponent of any given total degree at least `|b|`.
* `MonomialOrder.homogenization_le_iff` and `MonomialOrder.homogenization_lt_iff`: the comparison.

## References

* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425, Lemma 9 and Proposition 10.
-/

public section

open scoped MonomialOrder

variable {σ : Type*} {n : ℕ}

namespace Finsupp

/-- The map `s ↦ i.succAbove (e s)` from the original variables to the homogeneous coordinates is
injective. -/
private theorem succAbove_comp_injective (e : σ ≃ Fin n) (i : Fin (n + 1)) :
    Function.Injective fun s ↦ i.succAbove (e s) :=
  Fin.succAbove_right_injective.comp e.injective

/-- The exponent of the original variables `σ` in a monomial in the homogeneous coordinates
`Fin (n + 1)`, where `s : σ` corresponds to the coordinate `i.succAbove (e s)`. The exponent of the
added coordinate `i` is forgotten. -/
noncomputable def dehomogenizeExponent (e : σ ≃ Fin n) (i : Fin (n + 1)) :
    (Fin (n + 1) →₀ ℕ) →+ (σ →₀ ℕ) :=
  comapDomain.addMonoidHom (succAbove_comp_injective e i)

variable (e : σ ≃ Fin n) (i : Fin (n + 1)) {a b : Fin (n + 1) →₀ ℕ}

@[simp]
theorem dehomogenizeExponent_apply (a : Fin (n + 1) →₀ ℕ) (s : σ) :
    dehomogenizeExponent e i a s = a (i.succAbove (e s)) :=
  (rfl)

/-- The total degree of an exponent is the exponent of the added variable plus the total degree in
the original variables. -/
theorem degree_eq_add_degree_dehomogenizeExponent (a : Fin (n + 1) →₀ ℕ) :
    a.degree = a i + (dehomogenizeExponent e i a).degree := by
  have : Fintype σ := .ofEquiv _ e.symm
  simp only [degree_eq_sum, Fin.sum_univ_succAbove _ i, dehomogenizeExponent_apply]
  rw [Equiv.sum_comp e fun j ↦ a (i.succAbove j)]

/-- Forgetting the exponent of the added variable is monotone for divisibility. -/
theorem dehomogenizeExponent_mono : Monotone (dehomogenizeExponent e i) :=
  fun _ _ h _ ↦ by simpa using h _

variable {e i}

/-- An exponent is determined by the exponent of the added variable and those of the original
variables. -/
theorem eq_of_dehomogenizeExponent_eq (h : dehomogenizeExponent e i a = dehomogenizeExponent e i b)
    (hi : a i = b i) : a = b := by
  ext j
  refine Fin.succAboveCases i hi (fun l ↦ ?_) j
  simpa using DFunLike.congr_fun h (e.symm l)

/-- An exponent is determined by its total degree and the exponents of the original variables. -/
theorem eq_of_dehomogenizeExponent_eq_of_degree_eq
    (h : dehomogenizeExponent e i a = dehomogenizeExponent e i b) (hd : a.degree = b.degree) :
    a = b := by
  refine eq_of_dehomogenizeExponent_eq h ?_
  rwa [degree_eq_add_degree_dehomogenizeExponent e i, degree_eq_add_degree_dehomogenizeExponent e i,
    h, Nat.add_right_cancel_iff] at hd

variable (e i)

/-- Every exponent `b` of the original variables is completed, by an exponent of the added variable,
to an exponent of any given total degree at least `|b|`. -/
theorem exists_dehomogenizeExponent_eq (b : σ →₀ ℕ) {d : ℕ} (hd : b.degree ≤ d) :
    ∃ a : Fin (n + 1) →₀ ℕ, dehomogenizeExponent e i a = b ∧ a.degree = d := by
  have h : dehomogenizeExponent e i
      (b.mapDomain (fun s ↦ i.succAbove (e s)) + single i (d - b.degree)) = b := by
    ext s
    have : b.mapDomain (fun s ↦ i.succAbove (e s)) (i.succAbove (e s)) = b s :=
      mapDomain_apply_of_injective (succAbove_comp_injective e i) b s
    simp [this]
  refine ⟨_, h, ?_⟩
  rw [map_add, degree_mapDomain, degree_single]
  omega

end Finsupp

namespace MonomialOrder

open Finsupp

/-- The extension of a monomial order `m` on the variables `σ` to homogeneous coordinates indexed by
`Fin (n + 1)`: compare the exponents of the original variables by `m` first, then the exponent of
the added variable `i`. -/
noncomputable def homogenization (m : MonomialOrder σ) (e : σ ≃ Fin n) (i : Fin (n + 1)) :
    MonomialOrder (Fin (n + 1)) where
  syn := m.syn ×ₗ ℕ
  toSyn :=
    { Equiv.ofBijective (fun a ↦ toLex (m.toSyn (dehomogenizeExponent e i a), a i)) <| by
        refine ⟨fun a b h ↦ ?_, fun x ↦ ?_⟩
        · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (toLex.injective h)
          exact eq_of_dehomogenizeExponent_eq (m.toSyn.injective h₁) h₂
        · obtain ⟨a, ha, had⟩ := exists_dehomogenizeExponent_eq e i (m.toSyn.symm (ofLex x).1)
            (Nat.le_add_left _ (ofLex x).2)
          refine ⟨a, ofLex.injective (Prod.ext ?_ ?_)⟩
          · exact (congrArg m.toSyn ha).trans (m.toSyn.apply_symm_apply _)
          · rw [degree_eq_add_degree_dehomogenizeExponent e i, ha] at had
            exact Nat.add_right_cancel had with
      map_add' := fun a b ↦ ofLex.injective <|
        Prod.ext ((congrArg m.toSyn (map_add _ a b)).trans (map_add m.toSyn _ _)) rfl }
  toSyn_monotone a b h := by
    refine Prod.Lex.le_iff.2 ?_
    rcases (m.toSyn_monotone (dehomogenizeExponent_mono e i h)).lt_or_eq with h' | h'
    · exact .inl h'
    · exact .inr ⟨h', h i⟩

variable (m : MonomialOrder σ) (e : σ ≃ Fin n) (i : Fin (n + 1)) {a b : Fin (n + 1) →₀ ℕ}

private theorem toSyn_homogenization (a : Fin (n + 1) →₀ ℕ) :
    (m.homogenization e i).toSyn a = toLex (m.toSyn (dehomogenizeExponent e i a), a i) :=
  rfl

/-- The weak comparison in the extended order. -/
theorem homogenization_le_iff :
    a ≼[m.homogenization e i] b ↔
      dehomogenizeExponent e i a ≺[m] dehomogenizeExponent e i b ∨
        dehomogenizeExponent e i a = dehomogenizeExponent e i b ∧ a i ≤ b i :=
  Prod.Lex.le_iff.trans (by simp only [toSyn_homogenization, ofLex_toLex, m.toSyn.injective.eq_iff])

/-- The strict comparison in the extended order. -/
theorem homogenization_lt_iff :
    a ≺[m.homogenization e i] b ↔
      dehomogenizeExponent e i a ≺[m] dehomogenizeExponent e i b ∨
        dehomogenizeExponent e i a = dehomogenizeExponent e i b ∧ a i < b i :=
  Prod.Lex.lt_iff.trans (by simp only [toSyn_homogenization, ofLex_toLex, m.toSyn.injective.eq_iff])

/-- A comparison in the extended order gives a comparison of the exponents of the original
variables. -/
theorem dehomogenizeExponent_le_of_homogenization_le (h : a ≼[m.homogenization e i] b) :
    dehomogenizeExponent e i a ≼[m] dehomogenizeExponent e i b := by
  rcases (homogenization_le_iff m e i).1 h with h | ⟨h, -⟩
  · exact h.le
  · rw [h]

end MonomialOrder
