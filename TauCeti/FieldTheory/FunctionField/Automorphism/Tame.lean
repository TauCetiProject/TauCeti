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
-- Non-public, in the proofs only: the tame Hurwitz genus formula, the fundamental identity, the
-- finiteness of residue extensions and separability of extensions of invertible degree.
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.Separable.PrimeDegree

/-!
# Tame groups of automorphisms of a function field

Let `F / k` be an algebraic function field and let `H` be a finite group of `k`-automorphisms of
`F` whose order is invertible in `k`. Then every place `Q` of `F` is tame over the fixed field
`F^H` (`TauCeti.Place.isTame_fixedField`): the residue extension at `Q` is separable, and the
ramification index of `Q` over `F^H` is the order of `H ∩ I_Q`, the elements of `H` in the
inertia group of `Q` (`TauCeti.Place.ramificationIdx_fixedField`). The residue degree divides
`[F : F^H] = |H|`, which is invertible, so the residue extension is separable; the count
`|H ∩ I_Q| = e · f_ins` of the inertia group
(`TauCeti.Place.card_fixingSubgroup_inf_inertiaSubgroup`) then gives the ramification index. No
hypothesis on `k` is needed: for instance `k` need not be perfect.

For a finite group every place of which is tame over the fixed field, with `k` the exact constant
field of `F`, the tame Hurwitz formula for `F / F^H` reads

`2g - 2 = |H| (2 g(F^H) - 2) + deg Diff_tame(F / F^H)`

(`TauCeti.two_mul_genus_sub_two_eq_natCard_mul_add_degree_tameDifferent`).

## Main results

* `TauCeti.Place.isSeparable_residueField_fixedField`: for a finite group `H` of order invertible
  in `k`, the residue extensions of `F / F^H` are separable.
* `TauCeti.Place.ramificationIdx_fixedField`: `e(Q ∣ Q ∩ F^H) = |H ∩ I_Q|` for a finite group `H`,
  if the residue extension at `Q` is separable.
* `TauCeti.Place.isTame_fixedField`: for a finite group `H` of order invertible in `k`, every
  place is tame over `F^H`.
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

variable (H : Subgroup (F ≃ₐ[k] F)) [Finite H] (hH : (Nat.card H : k) ≠ 0) (Q : Place k F)

include hH in
/-- **The residue extensions of a fixed field are separable**: for a finite group `H` of
automorphisms of `F` whose order is invertible in `k`, the residue field of every place `Q` of `F`
is separable over that of its restriction to the fixed field `F^H`. No hypothesis on `k` is
needed. -/
theorem isSeparable_residueField_fixedField :
    Algebra.IsSeparable (Q.restrict k (fixedField H)).ResidueField Q.ResidueField := by
  -- The residue degree divides `[F : F^H] = |H|`, which is nonzero in the residue field.
  have hκ : (Nat.card H : (Q.restrict k (fixedField H)).ResidueField) ≠ 0 := by
    rwa [← map_natCast (algebraMap k _), map_ne_zero]
  have hdvd : relativeDegree k (fixedField H) Q ∣ Nat.card H := by
    rw [← Subgroup.finrank_fixedField_eq_card,
      ← ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := fixedField H) Q]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact Algebra.isSeparable_of_cast_finrank_ne_zero
    (relativeDegree_def (k := k) (F := fixedField H) Q ▸
      ne_zero_of_dvd_ne_zero hκ (Nat.cast_dvd_cast hdvd))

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

include hH in
/-- **A group of order invertible in `k` acts tamely**: for a finite group `H` of automorphisms of
`F` whose order is invertible in `k`, every place of `F` is tame over the fixed field `F^H`. Its
ramification index divides `|H|`, and its residue extension is separable. No hypothesis on `k` is
needed. -/
theorem isTame_fixedField : IsTame k (fixedField H) Q := by
  have hsep := isSeparable_residueField_fixedField H hH Q
  have hκ : (Nat.card H : (Q.restrict k (fixedField H)).ResidueField) ≠ 0 := by
    rwa [← map_natCast (algebraMap k _), map_ne_zero]
  have hdvd : ramificationIdx (fixedField H) Q ∣ Nat.card H :=
    ramificationIdx_fixedField H Q ▸ Subgroup.card_dvd_of_le inf_le_left
  exact (isTame_iff_isSeparable_residueField k _ Q).2
    ⟨hsep, ne_zero_of_dvd_ne_zero hκ (Nat.cast_dvd_cast hdvd)⟩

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
