/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
public import Mathlib.Data.Finsupp.Pointwise
public import TauCeti.Algebra.HopfAlgebra.Milnor.GradedDual
import TauCeti.Data.Finsupp.DivMod
import TauCeti.Data.Nat.Choose.Lucas
import TauCeti.LinearAlgebra.Basis.OfSMulTower

/-!
# Freeness of the graded dual of the Milnor Hopf algebra over its finite chain

Let `A` be the graded dual of the Milnor Hopf algebra `R[ξ₁, ξ₂, …]`
(`TauCeti.MilnorHopfAlgebra.gradedDual`), and let `A(h) ⊆ A` be the subalgebra of a profile function
`h` (`TauCeti.MilnorHopfAlgebra.profileSubalgebra`). This file proves that `A` is free as a left and
as a right module over `A(h)`. In particular `A` is free on both sides over each member
`TauCeti.MilnorHopfAlgebra.chainSubalgebra R p N` of the finite chain. For `R = 𝔽₂` and `p = 2`
these are the subalgebras `A(N - 2)` of the mod `2` Steenrod algebra; for odd `p` and `R = 𝔽ₚ` they
are subalgebras of the algebra of reduced powers.

The bases are explicit. Let `P(c)` be the functional dual to the monomial `∏ ξₛ ^ cₛ`. The `P(c)`
with `cₛ < p ^ h s` for all `s` form a basis of `A(h)` over `R`. The `P(c)` such that each `cₛ` is
divisible by `p ^ h s` form a basis of `A` over `A(h)`, on either side. The reason is that
`P(r) * P(s)` is a multiple of `P(r + s)` plus terms of smaller total exponent
(`TauCeti.MilnorHopfAlgebra.ofConv_dualMonomial_mul_dualMonomial_prod`). If `r` and `s` are taken
from the two families, then the multiple is `1` by Lucas' theorem, and each exponent is `r + s` for
exactly one such pair, by division with remainder. So the products of the two families are related
to Milnor's basis of `A` by a unitriangular change of coordinates.

That a connected graded Hopf algebra over a field is free over each graded Hopf subalgebra is a
theorem of Milnor and Moore. The proof here does not use it, and works over every commutative ring
of exponential characteristic `p`.

## Main definitions

* `TauCeti.MilnorHopfAlgebra.gradedDualLeftBasis`, `TauCeti.MilnorHopfAlgebra.gradedDualRightBasis`:
  the bases of the graded dual as a left and as a right module over the subalgebra of `h`.

## Main results

* `TauCeti.MilnorHopfAlgebra.moduleFree_profileSubalgebra_gradedDual`,
  `TauCeti.MilnorHopfAlgebra.moduleFree_op_profileSubalgebra_gradedDual`: the graded dual is free on
  both sides over the subalgebra of `h`.
* `TauCeti.MilnorHopfAlgebra.moduleFree_chainSubalgebra_gradedDual`,
  `TauCeti.MilnorHopfAlgebra.moduleFree_op_chainSubalgebra_gradedDual`: the graded dual is free on
  both sides over each member of the finite chain.

## Implementation notes

A right module over a subalgebra `S` is a module over `S.op`, a subalgebra of the opposite algebra.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. 67 (1958), 150-171.
* J. W. Milnor and J. C. Moore, *On the structure of Hopf algebras*, Ann. of Math. 81 (1965),
  211-264, Theorem 4.4.
* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435-460, Section 2.
-/

public section

open Finset WithConv

namespace TauCeti

namespace MilnorHopfAlgebra

universe u

variable {R : Type u} [CommRing R] {p : ℕ} [ExpChar R p] {h : ℕ → ℕ}

/-! ### The coefficients of the leading terms -/

/-- By Lucas' theorem, `p ^ k * a + b choose p ^ k * a` is `1` modulo `p` if `b < p ^ k`. -/
private theorem cast_choose_pow_mul_add (hp : p ≠ 1) {k a b : ℕ} (hb : b < p ^ k) :
    ((p ^ k * a + b).choose (p ^ k * a) : R) = 1 := by
  cases ‹ExpChar R p› with
  | zero => exact absurd rfl hp
  | prime hprime =>
    have := Fact.mk hprime
    have h := Choose.choose_pow_mul_modEq_choose_div_nat (p := p) (p ^ k * a + b) k a
    rw [Nat.mul_add_div (pow_pos hprime.pos k), Nat.div_eq_of_lt hb, add_zero,
      Nat.choose_self] at h
    simpa using (CharP.natCast_eq_natCast R p).mpr h

/-- The leading coefficient of `P(q • d) * P(c)` is `1`, where `q` is the function `s ↦ p ^ h s` and
`cₛ < qₛ`. -/
private theorem cast_prod_choose_smul (hp : p ≠ 1) (d : ℕ →₀ ℕ) {c : ℕ →₀ ℕ}
    (hc : ∀ s, c s < p ^ h (s + 1)) :
    ((((fun s ↦ p ^ h (s + 1)) • d).prod fun i k ↦
      (((fun s ↦ p ^ h (s + 1)) • d + c : ℕ →₀ ℕ) i).choose k : ℕ) : R) = 1 := by
  rw [Finsupp.prod, Nat.cast_prod]
  exact prod_eq_one fun i _ ↦ by simpa using cast_choose_pow_mul_add hp (hc i)

/-- The leading coefficient of `P(c) * P(q • d)` is `1`, where `q` is the function `s ↦ p ^ h s` and
`cₛ < qₛ`. -/
private theorem cast_prod_choose_box (hp : p ≠ 1) (d : ℕ →₀ ℕ) {c : ℕ →₀ ℕ}
    (hc : ∀ s, c s < p ^ h (s + 1)) :
    ((c.prod fun i k ↦ (((fun s ↦ p ^ h (s + 1)) • d + c : ℕ →₀ ℕ) i).choose k : ℕ) : R) = 1 := by
  rw [Finsupp.prod, Nat.cast_prod]
  refine prod_eq_one fun i _ ↦ ?_
  simpa [Nat.choose_symm_add] using cast_choose_pow_mul_add (R := R) (a := d i) hp (hc i)

/-! ### The bases -/

variable (R p h) in
/-- Milnor's basis of the graded dual, indexed by division with remainder: the index `(d, c)` stands
for the exponents `p ^ h s * dₛ + cₛ`, with `cₛ < p ^ h s`. -/
private noncomputable def divModBasis (hp : p ≠ 1) :
    Module.Basis ((ℕ →₀ ℕ) × {c : ℕ →₀ ℕ // ∀ s, c s < p ^ h (s + 1)}) R (gradedDual R p) :=
  (gradedDualBasis R p hp).reindex (Finsupp.pointwiseSMulAddEquiv fun s ↦
    (pow_pos (expChar_pos R p) (h (s + 1))).ne').symm

/-- The coordinates in `divModBasis` are the values on the monomials. -/
private theorem divModBasis_repr (hp : p ≠ 1) (φ : gradedDual R p)
    (x : (ℕ →₀ ℕ) × {c : ℕ →₀ ℕ // ∀ s, c s < p ^ h (s + 1)}) :
    (divModBasis R p h hp).repr φ x = (φ : ConvolutionDual R (MilnorHopfAlgebra R p)).ofConv
      (((fun s ↦ p ^ h (s + 1)) • x.1 + x.2.val).prod fun i k ↦ xi (i + 1) ^ k) := by
  rw [divModBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    Finsupp.pointwiseSMulAddEquiv_apply, gradedDualBasis_repr]

/-- Division with remainder is unique. -/
private theorem smul_add_inj (hp : 0 < p)
    {x y : (ℕ →₀ ℕ) × {c : ℕ →₀ ℕ // ∀ s, c s < p ^ h (s + 1)}} :
    (fun s ↦ p ^ h (s + 1)) • x.1 + x.2.val = (fun s ↦ p ^ h (s + 1)) • y.1 + y.2.val ↔ x = y := by
  simpa using (Finsupp.pointwiseSMulAddEquiv fun s ↦ (pow_pos hp (h (s + 1))).ne').injective.eq_iff
    (a := x) (b := y)

/-- The leading term of `P(c) * P(q • d)`, where `q` is the function `s ↦ p ^ h s` and `cₛ < qₛ`. -/
private theorem divModBasis_repr_smul (hh : IsProfile h) (hp : p ≠ 1) (d : ℕ →₀ ℕ)
    (c : {c : ℕ →₀ ℕ // ∀ s, c s < p ^ h (s + 1)})
    (x : (ℕ →₀ ℕ) × {c : ℕ →₀ ℕ // ∀ s, c s < p ^ h (s + 1)})
    (hx : ¬ ((fun s ↦ p ^ h (s + 1)) • x.1 + x.2.val).degree <
      ((fun s ↦ p ^ h (s + 1)) • d + c.val).degree) :
    (divModBasis R p h hp).repr (profileSubalgebraBasis R p hh hp c •
      gradedDualBasis R p hp ((fun s ↦ p ^ h (s + 1)) • d)) x = Finsupp.single (d, c) 1 x := by
  classical
  rw [divModBasis_repr, Subalgebra.smul_def, smul_eq_mul, MulMemClass.coe_mul,
    coe_profileSubalgebraBasis, coe_gradedDualBasis, coe_gradedDualBasis,
    ofConv_dualMonomial_mul_dualMonomial_prod (by rw [add_comm]; exact not_lt.mp hx),
    add_comm c.val]
  rcases eq_or_ne x (d, c) with rfl | hxd
  · rw [ite_eq_left rfl, cast_prod_choose_box hp d c.property, Finsupp.single_eq_same]
  · rw [ite_eq_right (mt (smul_add_inj (y := (d, c)) (expChar_pos R p)).mp hxd),
      Finsupp.single_eq_of_ne hxd]

variable (R p) in
/-- Milnor's basis of the subalgebra of `h`, as a basis of the opposite subalgebra. -/
private noncomputable def profileSubalgebraOpBasis (hh : IsProfile h) (hp : p ≠ 1) :
    Module.Basis {c : ℕ →₀ ℕ // ∀ s, c s < p ^ h (s + 1)} R (profileSubalgebra R p hh).op :=
  (profileSubalgebraBasis R p hh hp).map
    ((MulOpposite.opLinearEquiv R).trans (profileSubalgebra R p hh).mopAlgEquivOp.toLinearEquiv)

/-- The leading term of `P(q • d) * P(c)`, where `q` is the function `s ↦ p ^ h s` and `cₛ < qₛ`. -/
private theorem divModBasis_repr_op_smul (hh : IsProfile h) (hp : p ≠ 1) (d : ℕ →₀ ℕ)
    (c : {c : ℕ →₀ ℕ // ∀ s, c s < p ^ h (s + 1)})
    (x : (ℕ →₀ ℕ) × {c : ℕ →₀ ℕ // ∀ s, c s < p ^ h (s + 1)})
    (hx : ¬ ((fun s ↦ p ^ h (s + 1)) • x.1 + x.2.val).degree <
      ((fun s ↦ p ^ h (s + 1)) • d + c.val).degree) :
    (divModBasis R p h hp).repr (profileSubalgebraOpBasis R p hh hp c •
      gradedDualBasis R p hp ((fun s ↦ p ^ h (s + 1)) • d)) x = Finsupp.single (d, c) 1 x := by
  classical
  have hsmul : profileSubalgebraOpBasis R p hh hp c •
      gradedDualBasis R p hp ((fun s ↦ p ^ h (s + 1)) • d) =
        gradedDualBasis R p hp ((fun s ↦ p ^ h (s + 1)) • d) * gradedDualBasis R p hp c := by
    rw [← coe_profileSubalgebraBasis hh, profileSubalgebraOpBasis, Module.Basis.map_apply]
    rfl
  rw [divModBasis_repr, hsmul, MulMemClass.coe_mul, coe_gradedDualBasis, coe_gradedDualBasis,
    ofConv_dualMonomial_mul_dualMonomial_prod (not_lt.mp hx)]
  rcases eq_or_ne x (d, c) with rfl | hxd
  · rw [ite_eq_left rfl, cast_prod_choose_smul hp d c.property, Finsupp.single_eq_same]
  · rw [ite_eq_right (mt (smul_add_inj (y := (d, c)) (expChar_pos R p)).mp hxd),
      Finsupp.single_eq_of_ne hxd]

variable (R p) in
/-- **The left basis**: the functionals dual to the monomials in which the exponent of each `ξₛ` is
divisible by `p ^ h s` form a basis of the graded dual as a left module over the subalgebra of
`h`. -/
noncomputable def gradedDualLeftBasis (hh : IsProfile h) (hp : p ≠ 1) :
    Module.Basis (ℕ →₀ ℕ) (profileSubalgebra R p hh) (gradedDual R p) :=
  (profileSubalgebraBasis R p hh hp).ofSMulTowerOfTriangular (divModBasis R p h hp)
    (fun d ↦ gradedDualBasis R p hp ((fun s ↦ p ^ h (s + 1)) • d))
    (fun x ↦ ((fun s ↦ p ^ h (s + 1)) • x.1 + x.2.val).degree) (divModBasis_repr_smul hh hp)

@[simp]
theorem gradedDualLeftBasis_apply (hh : IsProfile h) (hp : p ≠ 1) (d : ℕ →₀ ℕ) :
    gradedDualLeftBasis R p hh hp d =
      gradedDualBasis R p hp ((fun s ↦ p ^ h (s + 1)) • d) := by
  rw [gradedDualLeftBasis]
  exact Module.Basis.ofSMulTowerOfTriangular_apply ..

variable (R p) in
/-- **The right basis**: the functionals dual to the monomials in which the exponent of each `ξₛ` is
divisible by `p ^ h s` form a basis of the graded dual as a right module over the subalgebra of
`h`. -/
noncomputable def gradedDualRightBasis (hh : IsProfile h) (hp : p ≠ 1) :
    Module.Basis (ℕ →₀ ℕ) (profileSubalgebra R p hh).op (gradedDual R p) :=
  (profileSubalgebraOpBasis R p hh hp).ofSMulTowerOfTriangular (divModBasis R p h hp)
    (fun d ↦ gradedDualBasis R p hp ((fun s ↦ p ^ h (s + 1)) • d))
    (fun x ↦ ((fun s ↦ p ^ h (s + 1)) • x.1 + x.2.val).degree) (divModBasis_repr_op_smul hh hp)

@[simp]
theorem gradedDualRightBasis_apply (hh : IsProfile h) (hp : p ≠ 1) (d : ℕ →₀ ℕ) :
    gradedDualRightBasis R p hh hp d =
      gradedDualBasis R p hp ((fun s ↦ p ^ h (s + 1)) • d) := by
  rw [gradedDualRightBasis]
  exact Module.Basis.ofSMulTowerOfTriangular_apply ..

/-! ### Freeness -/

/-- **Freeness over the subalgebra of a profile function, on the left**: the graded dual is free as
a left module over the subalgebra of `h`. -/
theorem moduleFree_profileSubalgebra_gradedDual (hh : IsProfile h) :
    Module.Free (profileSubalgebra R p hh) (gradedDual R p) := by
  rcases eq_or_ne p 1 with rfl | hp
  · -- If `p = 1`, then the subalgebra is the whole graded dual.
    rw [profileSubalgebra_one_eq_top]
    exact .of_equiv ({ Subalgebra.topEquiv.toLinearEquiv with map_smul' := fun _ _ ↦ rfl } :
      (⊤ : Subalgebra R (gradedDual R 1)) ≃ₗ[(⊤ : Subalgebra R (gradedDual R 1))] gradedDual R 1)
  · exact .of_basis (gradedDualLeftBasis R p hh hp)

/-- **Freeness over the subalgebra of a profile function, on the right**: the graded dual is free as
a right module over the subalgebra of `h`. -/
theorem moduleFree_op_profileSubalgebra_gradedDual (hh : IsProfile h) :
    Module.Free (profileSubalgebra R p hh).op (gradedDual R p) := by
  rcases eq_or_ne p 1 with rfl | hp
  · -- If `p = 1`, then the subalgebra is the whole graded dual.
    rw [profileSubalgebra_one_eq_top, Subalgebra.op_top]
    exact .of_equiv ({ Subalgebra.topEquiv.toLinearEquiv.trans (MulOpposite.opLinearEquiv R).symm
      with map_smul' := fun _ _ ↦ rfl } : (⊤ : Subalgebra R (gradedDual R 1)ᵐᵒᵖ)
        ≃ₗ[(⊤ : Subalgebra R (gradedDual R 1)ᵐᵒᵖ)] gradedDual R 1)
  · exact .of_basis (gradedDualRightBasis R p hh hp)

/-- **The graded dual is free over the finite chain, on the left.** -/
instance moduleFree_chainSubalgebra_gradedDual (N : ℕ) :
    Module.Free (chainSubalgebra R p N) (gradedDual R p) := by
  rw [chainSubalgebra_eq_profileSubalgebra]
  exact moduleFree_profileSubalgebra_gradedDual _

/-- **The graded dual is free over the finite chain, on the right.** -/
instance moduleFree_op_chainSubalgebra_gradedDual (N : ℕ) :
    Module.Free (chainSubalgebra R p N).op (gradedDual R p) := by
  rw [chainSubalgebra_eq_profileSubalgebra]
  exact moduleFree_op_profileSubalgebra_gradedDual _

end MilnorHopfAlgebra

end TauCeti
