/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import TauCeti.Data.Fin.ReversalPair

/-!
# The lattice of exponents that the reversal negates

The sublattice `TauCeti.antiReversalLattice N` of `ℤ ^ N` consists of the `a` with
`a i.rev = -a i`. It is free on the pairs of indices exchanged by the reversal.

For the unitary group in `N` variables of an unramified quadratic extension, the dual torus consists
of the diagonal matrices `x` in `GL_N`, and the Frobenius element acts on its characters by
`a ↦ -(a ∘ rev)`. So this is the lattice of the fixed characters, the relative lattice. Its
characters are the monomials in the ratios `x i / x i.rev`.

## Main definitions

* `TauCeti.antiReversalLattice`: the lattice of the exponents `a` with `a i.rev = -a i`.
* `TauCeti.antiReversalLatticeEquiv`: its basis indexed by the pairs.

## Main results

* `TauCeti.prod_zpow_antiReversalLatticeEquiv`: the character with exponent in the lattice is a
  monomial in the ratios.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Invent. Math. 228 (2022), Appendix B.1.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {N : ℕ}

variable (N) in
/-- The sublattice of `ℤ ^ N` fixed by `a ↦ -(a ∘ rev)`, the action of the pinned graph automorphism
of `GL_N` on the cocharacters of the diagonal torus. -/
def antiReversalLattice : AddSubgroup (Fin N → ℤ) where
  carrier := {a | ∀ i, a i.rev = -a i}
  zero_mem' := by simp
  add_mem' ha hb i := by rw [Pi.add_apply, Pi.add_apply, ha i, hb i, neg_add]
  neg_mem' ha i := by rw [Pi.neg_apply, Pi.neg_apply, ha i]

/-- Membership in the lattice of exponents `a` with `a i.rev = -a i`. -/
theorem mem_antiReversalLattice {a : Fin N → ℤ} :
    a ∈ antiReversalLattice N ↔ ∀ i, a i.rev = -a i :=
  Iff.rfl

variable (N) in
/-- The lattice of exponents `a` with `a i.rev = -a i` is free on the pairs. -/
def antiReversalLatticeEquiv : (ReversalPair N →₀ ℤ) ≃+ antiReversalLattice N where
  toFun c := ⟨reversalPairNegExtend c,
    mem_antiReversalLattice.2 (reversalPairNegExtend_rev neg_zero c)⟩
  invFun a := Finsupp.equivFunOnFinite.symm fun i ↦ (a : Fin N → ℤ) i
  left_inv c := by ext; simp
  right_inv a := Subtype.ext <| reversalPairNegExtend_comp_coe
      (mem_antiReversalLattice.1 a.property) fun i hi ↦ by
    have := mem_antiReversalLattice.1 a.property i
    rw [hi] at this
    exact self_eq_neg.1 this
  map_add' c c' := by
    ext i
    simp [reversalPairNegExtend_add]

/-- The exponent attached to `c` is `c p` and `-c p` at the two elements of the pair `p`. -/
@[simp]
theorem coe_antiReversalLatticeEquiv_apply (c : ReversalPair N →₀ ℤ) (i : Fin N) :
    (antiReversalLatticeEquiv N c : Fin N → ℤ) i = reversalPairNegExtend c i :=
  (rfl)

/-- The coordinates of `a` in the basis are its values at the smaller elements of the pairs. -/
@[simp]
theorem antiReversalLatticeEquiv_symm_apply (a : antiReversalLattice N) (i : ReversalPair N) :
    (antiReversalLatticeEquiv N).symm a i = (a : Fin N → ℤ) i :=
  (rfl)

/-- The character of the torus attached to an exponent `a` with `a i.rev = -a i` is a Laurent
monomial in the ratios `x i / x i.rev`. -/
theorem prod_zpow_antiReversalLatticeEquiv {G : Type*} [DivisionCommMonoid G] (x : Fin N → G)
    (c : ReversalPair N →₀ ℤ) :
    ∏ i, x i ^ (antiReversalLatticeEquiv N c : Fin N → ℤ) i =
      c.prod fun i n ↦ (x i / x (i : Fin N).rev) ^ n := by
  rw [prod_eq_prod_reversalPair_mul, Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _,
    prod_eq_one (s := filter _ _) fun i hi ↦ by
      rw [coe_antiReversalLatticeEquiv_apply,
        reversalPairNegExtend_of_rev_eq _ (mem_filter.1 hi).2, zpow_zero], mul_one]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [coe_antiReversalLatticeEquiv_apply, coe_antiReversalLatticeEquiv_apply,
    reversalPairNegExtend_rev_coe, reversalPairNegExtend_coe, div_zpow, zpow_neg, div_eq_mul_inv]

end TauCeti
