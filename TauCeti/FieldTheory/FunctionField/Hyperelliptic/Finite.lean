/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.Finite
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.BranchPlaces

import TauCeti.FieldTheory.Galois.FixedField

/-!
# Finiteness of the automorphism group of a hyperelliptic function field

Let `k` be a field of characteristic other than two and `F / k` a function field with exact
constants, of genus `g ≥ 2`, with a rational subfield `k(x)` of index two. Every
`k`-automorphism of `F` preserves `k(x)` and permutes the branch places of `k(x)`, and with them
the rational ones among them. A rational branch place has a rational place of `F` above it, so
exactness of the constants is automatic once there is one. An automorphism whose restriction to
`k(x)` fixes three rational places fixes `k(x)` pointwise, by rigidity in genus zero, so it is the
identity or the hyperelliptic involution. Hence, as soon as `k(x)` has `r ≥ 3` rational branch
places, `Aut(F / k)` is finite, of order at most `2 · r!`. Over an algebraically closed `k` all
`2g + 2 ≥ 6` branch places are rational, so `Aut(F / k)` is finite of order at most
`2 · (2g + 2)!`. This is the hyperelliptic case of the finiteness of the automorphism group of a
function field of genus at least two.

## Main results

* `TauCeti.branchPermHom`: the action of `Aut(F / k)` on the branch places of `k(x)`, evaluated by
  `TauCeti.branchPermHom_apply` and `TauCeti.branchPermHom_symm_apply`.
* `TauCeti.rationalBranchPermHom`: the action on the rational branch places, evaluated by
  `TauCeti.rationalBranchPermHom_apply` and `TauCeti.rationalBranchPermHom_symm_apply`. Its kernel
  is the group of automorphisms over `k(x)` when there are at least three of them
  (`TauCeti.ker_rationalBranchPermHom`), as is the kernel of `TauCeti.branchPermHom`
  (`TauCeti.ker_branchPermHom`).
* `TauCeti.finite_algEquiv_of_three_le_card_rationalBranchPlaces`: **with three rational branch
  places, `Aut(F / k)` is finite** over any field of characteristic other than two, and
  `TauCeti.card_algEquiv_le_of_three_le_card_rationalBranchPlaces`: of order at most `2 · r!`.
* `TauCeti.finite_algEquiv_of_finrank_adjoin_eq_two`: over an algebraically closed field
  `Aut(F / k)` is finite, and `TauCeti.card_algEquiv_le_of_finrank_adjoin_eq_two`: of order at most
  `2 · (2g + 2)!`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Exercise 3.17 and Proposition 6.2.4.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
  [NeZero (2 : k)] {x : F} (hx : Transcendental k x) (hdeg : Module.finrank k⟮x⟯ F = 2)
  [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F]

/-- **The action of `Aut(F / k)` on the branch places of `k(x)`**, through the restriction of
automorphisms to `k(x)`. -/
noncomputable def branchPermHom : (F ≃ₐ[k] F) →* Equiv.Perm (branchPlaces hx) :=
  placePermHomOfInvariant (restrictAdjoinHom hF hex hg hx hdeg)
    fun σ _ hP ↦ smul_mem_branchPlaces hF hex hx hdeg hg σ hP

/-- The action of an automorphism on a branch place is the action of its restriction to `k(x)`. -/
@[simp]
theorem branchPermHom_apply (σ : F ≃ₐ[k] F) (P : branchPlaces hx) :
    ((branchPermHom hF hex hg hx hdeg σ) P : Place k k⟮x⟯) =
      restrictAdjoinHom hF hex hg hx hdeg σ • (P : Place k k⟮x⟯) :=
  placePermHomOfInvariant_apply _ _ σ P

/-- The inverse action of an automorphism on a branch place. -/
@[simp]
theorem branchPermHom_symm_apply (σ : F ≃ₐ[k] F) (P : branchPlaces hx) :
    (((branchPermHom hF hex hg hx hdeg σ).symm) P : Place k k⟮x⟯) =
      (restrictAdjoinHom hF hex hg hx hdeg σ)⁻¹ • (P : Place k k⟮x⟯) :=
  placePermHomOfInvariant_symm_apply _ _ σ P

/-- **The action of `Aut(F / k)` on the rational branch places of `k(x)`**, through the
restriction of automorphisms to `k(x)`. -/
noncomputable def rationalBranchPermHom : (F ≃ₐ[k] F) →* Equiv.Perm (rationalBranchPlaces hx) :=
  placePermHomOfInvariant (restrictAdjoinHom hF hex hg hx hdeg)
    fun σ _ hP ↦ smul_mem_rationalBranchPlaces hF hex hx hdeg hg σ hP

/-- The action of an automorphism on a rational branch place is the action of its restriction to
`k(x)`. -/
@[simp]
theorem rationalBranchPermHom_apply (σ : F ≃ₐ[k] F) (P : rationalBranchPlaces hx) :
    ((rationalBranchPermHom hF hex hg hx hdeg σ) P : Place k k⟮x⟯) =
      restrictAdjoinHom hF hex hg hx hdeg σ • (P : Place k k⟮x⟯) :=
  placePermHomOfInvariant_apply _ _ σ P

/-- The inverse action of an automorphism on a rational branch place. -/
@[simp]
theorem rationalBranchPermHom_symm_apply (σ : F ≃ₐ[k] F) (P : rationalBranchPlaces hx) :
    (((rationalBranchPermHom hF hex hg hx hdeg σ).symm) P : Place k k⟮x⟯) =
      (restrictAdjoinHom hF hex hg hx hdeg σ)⁻¹ • (P : Place k k⟮x⟯) :=
  placePermHomOfInvariant_symm_apply _ _ σ P

/-- **The kernel of the action on at least three rational branch places is the group of
automorphisms over `k(x)`**, over any field of characteristic other than two: an automorphism
fixing three rational branch places restricts to an automorphism of the genus-zero field `k(x)`
fixing three of its rational places, so it fixes `k(x)` pointwise by rigidity. -/
theorem ker_rationalBranchPermHom (h3 : 3 ≤ (rationalBranchPlaces hx).card) :
    (rationalBranchPermHom hF hex hg hx hdeg).ker = k⟮x⟯.fixingSubgroup := by
  rw [← ker_restrictAdjoinHom hF hex hg hx hdeg]
  refine le_antisymm ?_ (fun σ hσ ↦ ?_)
  · refine ker_placePermHomOfInvariant_le _ hx.isFunctionField_adjoin
      ((k⟮x⟯).val.isIntegrallyClosedIn (k⟮x⟯).val.injective hex) (rationalBranchPlaces hx) _
      (fun P hP ↦ ((mem_rationalBranchPlaces_iff hx).mp hP).2) ?_
    rwa [genus_adjoin_simple_eq_zero]
  · exact ker_le_ker_placePermHomOfInvariant _ _ hσ

/-- **The kernel of the action on the branch places is the group of automorphisms over `k(x)`**
when at least three branch places are rational, for instance over an algebraically closed field:
an automorphism fixing every branch place fixes the rational ones, so it fixes `k(x)` pointwise
by `TauCeti.ker_rationalBranchPermHom`; conversely an automorphism fixing `k(x)` pointwise
restricts to the identity. -/
theorem ker_branchPermHom (h3 : 3 ≤ (rationalBranchPlaces hx).card) :
    (branchPermHom hF hex hg hx hdeg).ker = k⟮x⟯.fixingSubgroup := by
  refine le_antisymm (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
  · rw [← ker_rationalBranchPermHom hF hex hg hx hdeg h3, MonoidHom.mem_ker]
    rw [MonoidHom.mem_ker] at hσ
    refine Equiv.ext fun P ↦ Subtype.ext ?_
    have h := congrArg (fun e : Equiv.Perm (branchPlaces hx) ↦
      (e ⟨P, ((mem_rationalBranchPlaces_iff hx).mp P.property).1⟩ : Place k k⟮x⟯)) hσ
    simpa using h
  · rw [← ker_restrictAdjoinHom hF hex hg hx hdeg] at hσ
    exact ker_le_ker_placePermHomOfInvariant _ _ hσ

include hg hx hdeg in
/-- **The automorphism group of a hyperelliptic function field with three rational branch places
is finite**, over any field of characteristic other than two: the action on the rational branch
places has finite image, and its kernel is the group of automorphisms over `k(x)`, of order two.
The constants are exact because a rational branch place exists
(`TauCeti.isIntegrallyClosedIn_of_rationalBranchPlaces_nonempty`). -/
theorem finite_algEquiv_of_three_le_card_rationalBranchPlaces
    (h3 : 3 ≤ (rationalBranchPlaces hx).card) : Finite (F ≃ₐ[k] F) := by
  have hF : IsFunctionField k F := hx.isFunctionField_adjoin.finite_extension
  have hex : IsIntegrallyClosedIn k F :=
    isIntegrallyClosedIn_of_rationalBranchPlaces_nonempty hx hdeg (Finset.card_pos.mp (by omega))
  refine (rationalBranchPermHom hF hex hg hx hdeg).finite_iff_finite_ker_range.mpr
    ⟨?_, inferInstance⟩
  rw [ker_rationalBranchPermHom hF hex hg hx hdeg h3]
  infer_instance

include hg hx hdeg in
/-- **The order of the automorphism group is at most `2 · r!`**, where `r ≥ 3` is the number of
rational branch places of `k(x)`: the quotient by the hyperelliptic involution embeds in their
symmetric group. -/
theorem card_algEquiv_le_of_three_le_card_rationalBranchPlaces
    (h3 : 3 ≤ (rationalBranchPlaces hx).card) :
    Nat.card (F ≃ₐ[k] F) ≤ 2 * (rationalBranchPlaces hx).card.factorial := by
  have hF : IsFunctionField k F := hx.isFunctionField_adjoin.finite_extension
  have hex : IsIntegrallyClosedIn k F :=
    isIntegrallyClosedIn_of_rationalBranchPlaces_nonempty hx hdeg (Finset.card_pos.mp (by omega))
  have _hfin := finite_algEquiv_of_three_le_card_rationalBranchPlaces hg hx hdeg h3
  rw [← Subgroup.card_ker_mul_card_range (rationalBranchPermHom hF hex hg hx hdeg),
    ker_rationalBranchPermHom hF hex hg hx hdeg h3,
    IntermediateField.natCard_fixingSubgroup_of_finrank_eq_two k⟮x⟯ hdeg]
  refine Nat.mul_le_mul_left 2 (Subgroup.card_le_card_group _ |>.trans ?_)
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]

omit [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F] in
include hg hx hdeg in
/-- **The automorphism group of a hyperelliptic function field is finite** over an algebraically
closed field of characteristic other than two: all `2g + 2 ≥ 6` branch places are rational. -/
theorem finite_algEquiv_of_finrank_adjoin_eq_two [IsAlgClosed k] : Finite (F ≃ₐ[k] F) := by
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsSeparable k⟮x⟯ F := Algebra.isSeparable_of_finrank_eq_two
    (by rw [← map_ofNat (algebraMap k k⟮x⟯) 2]; exact (map_ne_zero _).mpr two_ne_zero) hdeg
  exact finite_algEquiv_of_three_le_card_rationalBranchPlaces hg hx hdeg
    (by rw [rationalBranchPlaces_eq_branchPlaces, card_branchPlaces hx hdeg]; omega)

omit [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F] in
include hg hx hdeg in
/-- **The order of the automorphism group is at most `2 · (2g + 2)!`** over an algebraically closed
field: the quotient by the hyperelliptic involution embeds in the symmetric group of the `2g + 2`
branch places. -/
theorem card_algEquiv_le_of_finrank_adjoin_eq_two [IsAlgClosed k] :
    Nat.card (F ≃ₐ[k] F) ≤ 2 * (2 * genus k F + 2).factorial := by
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsSeparable k⟮x⟯ F := Algebra.isSeparable_of_finrank_eq_two
    (by rw [← map_ofNat (algebraMap k k⟮x⟯) 2]; exact (map_ne_zero _).mpr two_ne_zero) hdeg
  have h := card_algEquiv_le_of_three_le_card_rationalBranchPlaces hg hx hdeg
    (by rw [rationalBranchPlaces_eq_branchPlaces, card_branchPlaces hx hdeg]; omega)
  rwa [rationalBranchPlaces_eq_branchPlaces, card_branchPlaces hx hdeg] at h

end TauCeti
