/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Order.Group.Equiv
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Extending a monomial order by one coordinate

Given a monomial order `m` on the exponents in `n` variables and a position `i : Fin (n + 1)`,
`MonomialOrder.insertNth m i` is the monomial order on the exponents in `n + 1` variables that
compares the exponents of the retained coordinates `i.succAbove` by `m` first, and breaks ties
by the exponent of the new coordinate `i`, the larger exponent being the larger monomial.

This is the order used to dehomogenize Gröbner bases: setting the coordinate `i` to one turns a
homogeneous polynomial into a polynomial in the retained coordinates, and for this order its
leading monomial becomes the leading monomial of the result (see
`TauCeti.RingTheory.MvPolynomial.Groebner.Dehomogenization`). Unlike the usual construction for
graded orders, `m` need not be graded.

The construction embeds the exponents into the lexicographic product of `m.syn` and `ℕ`; both
factors are well ordered. It follows the construction of `MonomialOrder.weightRefinement`
(`TauCeti.Data.Finsupp.MonomialOrder.Refinement`).

## References

* David Cox, John Little and Donal O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed.,
  Springer, 2015, Section 8.4, the order `>_h` in the proof of Theorem 4.
* Antonio Montes and Michael Wibmer, *Gröbner bases for polynomial systems with parameters*,
  J. Symbolic Comput. 45 (2010), 1391-1425, Lemma 9 and Proposition 10.
-/

public section

open Finsupp
open scoped MonomialOrder

namespace MonomialOrder

variable {n : ℕ}

/-- The monomial order on `Fin (n + 1)` that compares the exponents of the coordinates
`i.succAbove` by `m`, and then the exponent of the coordinate `i`. -/
noncomputable def insertNth (m : MonomialOrder (Fin n)) (i : Fin (n + 1)) :
    MonomialOrder (Fin (n + 1)) := by
  let f : (Fin (n + 1) →₀ ℕ) →+ (m.syn ×ₗ ℕ) :=
    (toLexAddEquiv (m.syn × ℕ)).toAddMonoidHom.comp
      ((m.toSyn.toAddMonoidHom.comp (comapDomain.addMonoidHom i.succAbove_right_injective)).prod
        (FunLike.evalAddMonoidHom (Fin (n + 1) →₀ ℕ) i))
  exact
    { syn := AddMonoidHom.mrange f
      isOrderedAddMonoid_syn :=
        { add_le_add_left := fun a b h c ↦
            add_le_add_left (α := m.syn ×ₗ ℕ) h c.val }
      toSyn := AddEquiv.ofLeftInverse' f
        (g := fun x ↦ equivFunOnFinite.symm (i.insertNth (ofLex x).2 (m.toSyn.symm (ofLex x).1)))
        (fun a ↦ by
          ext j
          refine Fin.succAboveCases i ?_ (fun l ↦ ?_) j <;>
            simp [f, comapDomain.addMonoidHom, comapDomain_apply])
      toSyn_monotone := by
        intro a b hab
        apply Prod.Lex.le_iff.2
        have h : comapDomain.addMonoidHom i.succAbove_right_injective a ≤
            comapDomain.addMonoidHom i.succAbove_right_injective b :=
          fun j ↦ by simpa [comapDomain.addMonoidHom] using hab (i.succAbove j)
        rcases (m.toSyn_monotone h).lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hab i⟩ }

variable (m : MonomialOrder (Fin n)) (i : Fin (n + 1)) {a b : Fin (n + 1) →₀ ℕ}

/-- Restricting along `i.succAbove` reindexes the exponents of the coordinates other than `i`. -/
private theorem comapDomain_addMonoidHom_succAbove (c : Fin (n + 1) →₀ ℕ) :
    comapDomain.addMonoidHom i.succAbove_right_injective c =
      equivFunOnFinite.symm (c ∘ i.succAbove) := by
  ext
  simp [comapDomain.addMonoidHom]

/-- The weak comparison in `MonomialOrder.insertNth`: the retained coordinates are compared by
`m`, and ties are broken by the exponent of the coordinate `i`. -/
theorem insertNth_le_iff :
    a ≼[m.insertNth i] b ↔
      equivFunOnFinite.symm (a ∘ i.succAbove) ≺[m] equivFunOnFinite.symm (b ∘ i.succAbove) ∨
        equivFunOnFinite.symm (a ∘ i.succAbove) = equivFunOnFinite.symm (b ∘ i.succAbove) ∧
          a i ≤ b i := by
  simp only [← comapDomain_addMonoidHom_succAbove]
  exact Prod.Lex.le_iff.trans (or_congr Iff.rfl (and_congr m.toSyn.injective.eq_iff Iff.rfl))

/-- The strict comparison in `MonomialOrder.insertNth`. -/
theorem insertNth_lt_iff :
    a ≺[m.insertNth i] b ↔
      equivFunOnFinite.symm (a ∘ i.succAbove) ≺[m] equivFunOnFinite.symm (b ∘ i.succAbove) ∨
        equivFunOnFinite.symm (a ∘ i.succAbove) = equivFunOnFinite.symm (b ∘ i.succAbove) ∧
          a i < b i := by
  simp only [← comapDomain_addMonoidHom_succAbove]
  exact Prod.Lex.lt_iff.trans (or_congr Iff.rfl (and_congr m.toSyn.injective.eq_iff Iff.rfl))

/-- A weak comparison in `MonomialOrder.insertNth` restricts to a weak comparison in `m` of the
exponents of the retained coordinates. -/
theorem le_of_insertNth_le (h : a ≼[m.insertNth i] b) :
    equivFunOnFinite.symm (a ∘ i.succAbove) ≼[m] equivFunOnFinite.symm (b ∘ i.succAbove) := by
  rcases (m.insertNth_le_iff i).1 h with h | ⟨h, -⟩
  · exact h.le
  · exact h ▸ le_rfl

end MonomialOrder
