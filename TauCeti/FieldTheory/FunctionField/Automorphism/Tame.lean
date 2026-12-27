/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.IsFunctionField` and `IntermediateField.fixedField` occur in the statements below, with
-- `TauCeti.IsFunctionField.fixedField` making the fixed field a function field over `k`.
public import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
-- `TauCeti.Place.IsTame` and `TauCeti.Divisor.tameDifferent` occur in the statements below.
public import TauCeti.FieldTheory.FunctionField.Different.Tame
-- `TauCeti.Place.ramificationIdx` and the inertia group of a place occur in the statements below.
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
-- `TauCeti.genus` occurs in the statements below.
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
-- `IntermediateField.finiteDimensional_fixedField` and `IntermediateField.isGalois_fixedField` make
-- `F` a finite Galois extension of the fixed field, which the statements below need in order to
-- elaborate at all.
public import TauCeti.FieldTheory.Galois.FixedField
-- Non-public, in the proofs only: the tame Hurwitz genus formula.
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-!
# Tame groups of automorphisms of a function field

Let `F / k` be an algebraic function field and let `H` be a finite group of `k`-automorphisms of
`F` whose order is invertible in `k`. Then every place `Q` of `F` is tame over the fixed field
`F^H` (`TauCeti.Place.isTame_fixedField`), because `F / F^H` is a Galois extension of degree `|H|`
(`TauCeti.Place.isTame_of_cast_finrank_ne_zero`). No hypothesis on `k` is needed: for instance `k`
need not be perfect. A group of any finite order may act tamely, for instance without ramification,
and then so do its subgroups (`TauCeti.Place.IsTame.fixedField_of_le`).

If the residue extension at `Q` is separable, as it is at a tame place, the ramification index of
`Q` over `F^H` is the order of `H ∩ I_Q`, the elements of `H` in the inertia group of `Q`
(`TauCeti.Place.ramificationIdx_fixedField`), by the count `|H ∩ I_Q| = e · f_ins` of the inertia
group (`TauCeti.Place.card_fixingSubgroup_inf_inertiaSubgroup`).

For a finite group every place of which is tame over the fixed field, with `k` the exact constant
field of `F`, the tame Hurwitz formula for `F / F^H` reads

`2g - 2 = |H| (2 g(F^H) - 2) + deg Diff_tame(F / F^H)`

(`TauCeti.two_mul_genus_sub_two_eq_natCard_mul_add_degree_tameDifferent`).

## Main results

* `TauCeti.Place.ramificationIdx_fixedField`: `e(Q ∣ Q ∩ F^H) = |H ∩ I_Q|` for a finite group `H`,
  if the residue extension at `Q` is separable.
* `TauCeti.Place.isTame_fixedField`: for a finite group `H` of order invertible in `k`, every
  place is tame over `F^H`.
* `TauCeti.Place.IsTame.fixedField_of_le`: a place that is tame over `F^G` is tame over `F^H` for
  every subgroup `H` of `G`.
* `TauCeti.two_mul_genus_sub_two_eq_natCard_mul_add_degree_tameDifferent`: the Hurwitz genus
  formula for `F / F^H` when every place is tame.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.4.13 and Theorem 3.8.2.
-/

public section

open IntermediateField

namespace TauCeti

variable {k : Type*} {F : Type*} [Field k] [Field F] [Algebra k F]

namespace Place

variable (H : Subgroup (F ≃ₐ[k] F)) [Finite H] (Q : Place k F)

/-- **The ramification index over a fixed field is the order of the inertia group** (Stichtenoth,
Theorem 3.8.2): for a finite group `H` of automorphisms of `F` and a place `Q` of `F` whose residue
field is separable over that of its restriction to the fixed field `F^H`, the ramification index
of `Q` over `F^H` is the number of elements of `H` in the inertia group of `Q`. The place may be
wildly ramified. -/
theorem ramificationIdx_fixedField
    [Algebra.IsSeparable (Q.restrict k (fixedField H)).ResidueField Q.ResidueField] :
    ramificationIdx (fixedField H) Q = Nat.card ↥(H ⊓
      (Q.integers.inertiaSubgroup k).map (Q.integers.decompositionSubgroup k).subtype) := by
  have hcard := card_fixingSubgroup_inf_inertiaSubgroup k Q (fixedField H)
  rw [fixingSubgroup_fixedField_of_finite H,
    (isSeparable_iff_finInsepDegree_eq_one _ _).1 inferInstance, mul_one] at hcard
  exact hcard.symm

/-- **A group of order invertible in `k` acts tamely**: for a finite group `H` of automorphisms of
`F` whose order is invertible in `k`, every place of `F` is tame over the fixed field `F^H`. No
hypothesis on `k` is needed. -/
theorem isTame_fixedField (hH : (Nat.card H : k) ≠ 0) : IsTame k (fixedField H) Q :=
  isTame_of_cast_finrank_ne_zero k _ (by rwa [Subgroup.finrank_fixedField_eq_card]) Q

variable {H Q} in
/-- **Subgroups of a group acting tamely act tamely**: for finite groups `H ≤ G` of automorphisms
of `F`, a place of `F` that is tame over `F^G` is tame over `F^H`. -/
theorem IsTame.fixedField_of_le {G : Subgroup (F ≃ₐ[k] F)} [Finite G] (hHG : H ≤ G)
    (h : IsTame k (fixedField G) Q) : IsTame k (fixedField H) Q := by
  let : Algebra (fixedField G) (fixedField H) := (inclusion (fixedField_le hHG)).toAlgebra
  -- The inclusion of `F^G` into `F^H` does not change the underlying element of `F`.
  have : IsScalarTower (fixedField G) (fixedField H) F := .of_algebraMap_eq fun _ ↦ rfl
  exact h.tower_top

end Place

/-- **The Hurwitz genus formula for a fixed field**: for a finite group `H` of automorphisms of a
function field `F` with exact constant field `k`, every place of which is tame over `F^H`,
`2g(F) - 2 = |H| (2g(F^H) - 2) + deg Diff_tame(F / F^H)`. -/
theorem two_mul_genus_sub_two_eq_natCard_mul_add_degree_tameDifferent
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (H : Subgroup (F ≃ₐ[k] F))
    [Finite H] (htame : ∀ Q : Place k F, Place.IsTame k (fixedField H) Q) :
    2 * (genus k F : ℤ) - 2 = Nat.card H * (2 * genus k (fixedField H) - 2) +
      Divisor.degree (Divisor.tameDifferent k F (hF.fixedField H)) := by
  have h := (two_mul_genus_sub_two_eq_iff_forall_isTame (hF.fixedField H) hF
    ((fixedField H).val.isIntegrallyClosedIn (fixedField H).val.injective hex) hex).2 htame
  rwa [geometricDegree_eq_finrank, Subgroup.finrank_fixedField_eq_card] at h

end TauCeti
