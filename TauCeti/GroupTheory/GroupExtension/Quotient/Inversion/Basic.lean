/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Quotient.Action
import TauCeti.GroupTheory.Index.Two

/-!
# Quotient modules of index two acting by inversion

Let `N` be an abelian normal subgroup of index two in `G`, and suppose that some element `s` of
`G` outside `N` inverts `N` by conjugation, as a reflection of a dihedral group and an element
`xa i` of a generalized quaternion group invert their cyclic subgroup of rotations. Then every
element outside `N` inverts `N` (`TauCeti.conj_eq_inv_of_notMem_of_index_two`), so `G ⧸ N` has
order two and acts on `N` through the conjugation module `Subgroup.quotientConjugationAction`
with its identity acting trivially and its other element acting by `x ↦ x⁻¹`
(`Subgroup.quotientConjugationAction_smul_eq_inv`).

## Main results

* `Subgroup.quotientConjugationAction_smul_eq_inv`: the non-trivial coset acts by inversion.
-/

public section

namespace Subgroup

open scoped IsMulCommutative

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] [IsMulCommutative N]

attribute [local instance] quotientConjugationAction

/-- If `N` has index two and some `s ∉ N` inverts `N` by conjugation, then the coset of `N`
other than `N` itself acts on `N` by inversion. -/
theorem quotientConjugationAction_smul_eq_inv (hN : N.index = 2) {s : G} (hs : s ∉ N)
    (hinv : ∀ x ∈ N, s * x * s⁻¹ = x⁻¹) {y : G ⧸ N} (hy : y ≠ 1) (x : N) :
    y • x = x⁻¹ := by
  induction y using QuotientGroup.induction_on with
  | H g =>
    have hg : g ∉ N := fun hg ↦ hy ((QuotientGroup.eq_one_iff g).2 hg)
    rw [quotientConjugationAction_mk_smul]
    exact Subtype.ext <| (MulAut.conjNormal_apply g x).trans <|
      (TauCeti.conj_eq_inv_of_notMem_of_index_two hN hs hinv hg x.property).trans
        (InvMemClass.coe_inv x).symm

end Subgroup
