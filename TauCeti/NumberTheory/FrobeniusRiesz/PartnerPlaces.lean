/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pointwise.Finset.Translate
public import TauCeti.Algebra.Group.Subgroup.Translate
public import TauCeti.GroupTheory.Index.Two

/-!
# Partner places in Frobenius Riesz sums

In an abelian CM host, the places are the elements of a subgroup `K` of index two (the kernel
of a quadratic character), and complex conjugation `c` lies outside `K`. For a place `t`, the
partner of an element `g` of the nontrivial coset is `c * g * t`; this is the bijection
`Subgroup.notMemEquivOfIndexTwo` from the nontrivial coset onto `K`.

The thick places of `u` are the left translate `(c * σ * u) • S` of the thick set `S`, where `σ`
is the ramified involution. This file computes the elements whose partner is a thick place: they
form the translate `σ * u * S * t⁻¹` used in the thick part of the Frobenius average
(`TauCeti.FrobeniusRiesz.coe_notMemEquivOfIndexTwo_mem_smul_finset_iff`, from the group-level
`Finset.mul_mul_mem_smul_finset_iff` with `a = σ * u`). When `u`, `S` and `t` lie in a subgroup
`A`, the thick places lie in the coset `(c * σ) • A` (`Finset.coe_smul_finset_subset_smul_coe`
with `a = c * σ`) and these Frobenius elements in `σ • A`
(`Subgroup.mul_mul_mul_inv_mem_smul_coe`); for `A = K` and `σ ∉ K` they lie in the nontrivial
coset (`Subgroup.mul_mul_mul_inv_notMem_of_notMem`).

The separation of thick places from tops is not automatic. In the cyclic-host application, the
place character is trivial on `c * σ`, the second auxiliary character is nontrivial on `c * σ`,
and the tops lie in the joint kernel of the two characters. Taking `A` to be each of the two
kernels then shows that the thick places are places but not tops. The factor of two between
the places and the joint kernel is `MonoidHom.card_ker_eq_two_mul_card_inf_ker`.

The place convention is that of Levent Alpöge's `Formalism.HC.Frame.placeOf`; the thick
translate occurs in `Deduction.CharacterBalanceMoves.core` in `ChCore.lean` in the
[published formalization](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005).
-/

public section

open Pointwise

namespace TauCeti.FrobeniusRiesz

variable {G : Type*} [Group G]

/-- A Frobenius element has a thick partner at the place `t` exactly when it lies in the
translate `σ * u * S * t⁻¹`. -/
theorem coe_notMemEquivOfIndexTwo_mem_smul_finset_iff [DecidableEq G] {K : Subgroup G}
    (hK : K.index = 2) {c : G} (hc : c ∉ K) (t : K) (g : {g : G // g ∉ K}) (σ u : G)
    (S : Finset G) :
    (K.notMemEquivOfIndexTwo hK hc t g : G) ∈ (c * σ * u) • S ↔
      ∃ s ∈ S, σ * u * s * (t : G)⁻¹ = g := by
  rw [Subgroup.coe_notMemEquivOfIndexTwo_apply, mul_assoc c σ u, Finset.mul_mul_mem_smul_finset_iff]

end TauCeti.FrobeniusRiesz
