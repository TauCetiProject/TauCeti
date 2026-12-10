/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Group.Hom.Lift

/-!
# Factoring homomorphisms through a surjection onto a finite product

Let `f : G →* ∀ i, A i` be a surjective homomorphism onto a finite product of commutative groups.
A homomorphism `χ : G →* M` to a commutative monoid is then a product `g ↦ ∏ i, ψ i (f g i)` of
homomorphisms `ψ i : A i →* M` if and only if it kills the kernel of `f`, and the family `ψ` is
unique. This combines `MonoidHom.existsUnique_comp_eq_iff_ker_le` with
`Pi.monoidHomMulEquiv`.

## Main results

* `MonoidHom.pi_eq_of_forall_prod_eq`: a family `ψ` is determined by the products
  `g ↦ ∏ i, ψ i (f g i)`.
* `MonoidHom.existsUnique_forall_eq_prod_iff_ker_le`: `χ` factors uniquely as such a product
  exactly when it kills the kernel of `f`.
-/

public section

namespace MonoidHom

variable {G M ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, CommMonoid (A i)] [CommMonoid M]

omit [∀ i, CommMonoid (A i)] in
/-- The homomorphism `a ↦ ∏ i, ψ i (a i)` attached to a family `ψ` by `Pi.monoidHomMulEquiv`. -/
@[to_additive /-- The homomorphism `a ↦ ∑ i, ψ i (a i)` attached to a family `ψ` by
`Pi.addMonoidHomAddEquiv`. -/]
private theorem monoidHomMulEquiv_symm_apply [DecidableEq ι] [∀ i, CommMonoid (A i)]
    (ψ : (i : ι) → A i →* M) (a : (i : ι) → A i) :
    (Pi.monoidHomMulEquiv A M).symm ψ a = ∏ i, ψ i (a i) := by
  -- The inverse of `Pi.monoidHomMulEquiv` is the product of the compositions with evaluation.
  change (∏ i, (ψ i).comp (Pi.evalMonoidHom A i)) a = _
  simp only [finsetProd_apply, comp_apply, Pi.evalMonoidHom_apply]

/-- Through a surjection onto a finite product, a family of homomorphisms on the factors is
determined by the products `g ↦ ∏ i, ψ i (f g i)`. -/
@[to_additive /-- Through a surjection onto a finite product, a family of additive
homomorphisms on the factors is determined by the sums `g ↦ ∑ i, ψ i (f g i)`. -/]
theorem pi_eq_of_forall_prod_eq [MulOneClass G] (f : G →* (i : ι) → A i)
    (hf : Function.Surjective f) {ψ ψ' : (i : ι) → A i →* M}
    (h : ∀ g, ∏ i, ψ i (f g i) = ∏ i, ψ' i (f g i)) : ψ = ψ' := by
  classical
  refine (Pi.monoidHomMulEquiv A M).symm.injective
    ((cancel_right hf).mp (MonoidHom.ext fun g ↦ ?_))
  simpa only [comp_apply, monoidHomMulEquiv_symm_apply] using h g

/-- A homomorphism `χ` out of a group factors uniquely as `g ↦ ∏ i, ψ i (f g i)` through a
surjection `f` onto a finite product of commutative groups if and only if it kills the kernel of
`f`. The target may be any commutative monoid. -/
@[to_additive /-- An additive homomorphism `χ` out of an additive group factors uniquely as
`g ↦ ∑ i, ψ i (f g i)` through a surjection `f` onto a finite product of additive commutative
groups if and only if it kills the kernel of `f`. The target may be any additive commutative
monoid. -/]
theorem existsUnique_forall_eq_prod_iff_ker_le {A : ι → Type*} [∀ i, CommGroup (A i)] [Group G]
    (χ : G →* M) (f : G →* (i : ι) → A i) (hf : Function.Surjective f) :
    (∃! ψ : (i : ι) → A i →* M, ∀ g, χ g = ∏ i, ψ i (f g i)) ↔ f.ker ≤ χ.ker := by
  classical
  let e := Pi.monoidHomMulEquiv A M
  have key (ψ : (i : ι) → A i →* M) :
      (∀ g, χ g = ∏ i, ψ i (f g i)) ↔ (e.symm ψ).comp f = χ := by
    simp only [MonoidHom.ext_iff, comp_apply, e, monoidHomMulEquiv_symm_apply, eq_comm]
  exact (existsUnique_congr key).trans <|
    (e.toEquiv.existsUnique_congr_left (p := fun φ ↦ φ.comp f = χ)).symm.trans
      (existsUnique_comp_eq_iff_ker_le χ f hf)

end MonoidHom
