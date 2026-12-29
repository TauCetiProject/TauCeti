/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.Torus.Maximal
import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Even

/-!
# The root groups of the split special orthogonal groups

Let `q_l` be the standard split form on `Rˡ` over a commutative ring `R`, with no assumption on `2`.
This file constructs the systems of root groups
(`TauCeti.SplitMaximalTorus.RootGroups`) of `SO(q_{2m+1}) = ker(det) ⊆ O(q_{2m+1})` and of
`SO(q_{2n})`, the kernel of the Dickson invariant, for their diagonal split maximal tori
`splitFormSplitMaximalTorus` and `splitEvenSplitMaximalTorus`. The root groups are the root
subgroups `a ↦ x_α(a)`, except that for the short roots `-ε_k` of `SO(q_{2m+1})` the parameter has
the opposite sign, as the relation between opposite root groups requires.

## Main definitions

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `splitFormRootGroups`: the root groups of `SO(q_l)`, for odd `l`.
* `splitEvenRootGroups`: the root groups of `SO(q_{2n})`.

## Main results

* `detKernelPointsMulEquiv_splitFormRootGroups_rootPoints` and
  `pointsMulEquiv_splitEvenRootGroups_rootPoints`: the matrices of their points.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1 and
  Notations 1.3.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the root subgroups of the
  orthogonal groups in the antidiagonal model.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm)

universe u w

namespace TauCeti.AntidiagonalSpecialOrthogonal

variable {R : Type u} [CommRing R]

/-! ### Odd rank -/

section Odd

variable {l : ℕ}

/-- The roots of `oddRootDatum` in the form required by `rootGroupsOfSurjective`. -/
private theorem exists_oddRootDatum_root_eq_iff_of_odd (hl : Odd l)
    (v : ULift.{u} (Fin (l / 2)) → ℤ) :
    (∃ i, ⇑((oddRootDatum.{u} (l / 2)).root i) = v) ↔ v ⬝ᵥ v = 2 ∨ Odd l ∧ v ⬝ᵥ v = 1 := by
  rw [exists_oddRootDatum_root_eq_iff, and_iff_right hl]

variable (R) in
/-- **The root groups of `SO(q_l) = ker(det) ⊆ O(q_l)` for odd `l`**, over every commutative ring,
for the diagonal split maximal torus. -/
noncomputable def splitFormRootGroups (hl : Odd l) :
    (splitFormSplitMaximalTorus R l).RootGroups (oddRootDatum.{u} (l / 2)) :=
  rootGroupsOfSurjective (𝟙 _) (x := fun α ↦ splitFormRootSubgroupCoordinateMap α R)
    (fun _ ↦ Category.id_comp _)
    (by rw [Category.id_comp, splitFormSplitMaximalTorus_coordinateMap])
    (exists_oddRootDatum_root_eq_iff_of_odd hl)
    dotProduct_self_mul_oddRootDatum_toLinearMap_coroot Function.surjective_id

/-- **The root groups of `SO(q_l)`, for odd `l`, on points**: the root group of the root of a
standard index `α` is `a ↦ x_α(sign α · a)`. -/
theorem detKernelPointsMulEquiv_splitFormRootGroups_rootPoints (hl : Odd l)
    {i : GLSymplecticFin.RootSubgroupIndex (l / 2)} {α : SplitFormRootIndex l} (hα : α.IsStandard)
    (h : α.root = ⇑((oddRootDatum.{u} (l / 2)).root i)) {A : Type w} [CommRing A] [Algebra R A]
    (a : A) :
    ((QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A
        ((splitFormRootGroups R hl).rootPoints i (.ofAdd a)) : GL (Fin l) A) :
      Matrix (Fin l) (Fin l) A) = splitFormRootMatrix α (((α.sign : ℤ) : A) * a) := by
  have key := detKernelPointsMulEquiv_rootGroupsOfSurjective_rootPoints (𝟙 _)
    (x := fun α ↦ splitFormRootSubgroupCoordinateMap α R) (fun _ ↦ Category.id_comp _)
    (by rw [Category.id_comp, splitFormSplitMaximalTorus_coordinateMap])
    (exists_oddRootDatum_root_eq_iff_of_odd hl)
    dotProduct_self_mul_oddRootDatum_toLinearMap_coroot Function.surjective_id hα h a
  rwa [CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.mapDomain_id] at key

end Odd

/-! ### Even rank -/

section Even

variable {n : ℕ}

/-- The roots of `evenRootDatum` in the form required by `rootGroupsOfSurjective`. -/
private theorem exists_evenRootDatum_root_eq_iff_two_mul (v : ULift.{u} (Fin (2 * n / 2)) → ℤ) :
    (∃ i, ⇑((evenRootDatum.{u} (2 * n / 2)).root i) = v) ↔
      v ⬝ᵥ v = 2 ∨ Odd (2 * n) ∧ v ⬝ᵥ v = 1 := by
  rw [exists_evenRootDatum_root_eq_iff, or_iff_left fun h ↦
    Nat.not_odd_iff_even.mpr (even_two_mul n) h.1]

variable [NeZero n]

variable (R n) in
/-- **The root groups of `SO(q_{2n})`**, the kernel of the Dickson invariant, over every commutative
ring, for the diagonal split maximal torus. -/
noncomputable def splitEvenRootGroups :
    (splitEvenSplitMaximalTorus R n).RootGroups (evenRootDatum.{u} (2 * n / 2)) :=
  rootGroupsOfSurjective (splitEvenDetKernelRestriction R n)
    (splitEvenDetKernelRestriction_comp_splitEvenRootSubgroupCoordinateMap R)
    (by rw [splitEvenSplitMaximalTorus_coordinateMap,
      splitEvenDetKernelRestriction_comp_splitEvenDiagonalTorusCoordinateMap])
    exists_evenRootDatum_root_eq_iff_two_mul dotProduct_self_mul_evenRootDatum_toLinearMap_coroot
    (splitEvenDetKernelRestriction_surjective R n)

/-- **The root groups of `SO(q_{2n})` on points**: under the inclusion of `SO(q_{2n})` into
`O(q_{2n})`, the root group of the root of a standard index `α` is `a ↦ x_α(a)`. -/
theorem pointsMulEquiv_splitEvenRootGroups_rootPoints {i : DynkinType.TypeDRoot (2 * n / 2)}
    {α : SplitFormRootIndex (2 * n)} (hα : α.IsStandard)
    (h : α.root = ⇑((evenRootDatum.{u} (2 * n / 2)).root i)) {A : Type w} [CommRing A] [Algebra R A]
    (a : A) :
    ((QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) ((splitEvenRootGroups R n).rootPoints i (.ofAdd a))) :
        GL (Fin (2 * n)) A) : Matrix (Fin (2 * n)) (Fin (2 * n)) A) = splitFormRootMatrix α a := by
  have hsign : α.sign = 1 := by
    cases α with
    | long r => exact SplitFormRootIndex.sign_long r
    | short s =>
      have h1 := congrArg Fin.val s.rev_m
      rw [Fin.val_rev] at h1
      omega
  have key := detKernelPointsMulEquiv_rootGroupsOfSurjective_rootPoints
    (splitEvenDetKernelRestriction R n)
    (splitEvenDetKernelRestriction_comp_splitEvenRootSubgroupCoordinateMap R)
    (by rw [splitEvenSplitMaximalTorus_coordinateMap,
      splitEvenDetKernelRestriction_comp_splitEvenDiagonalTorusCoordinateMap])
    exists_evenRootDatum_root_eq_iff_two_mul dotProduct_self_mul_evenRootDatum_toLinearMap_coroot
    (splitEvenDetKernelRestriction_surjective R n) hα h a
  rw [hsign, Units.val_one, Int.cast_one, one_mul,
    ← QuadraticOrthogonal.detKernelPointsMulEquiv_coe] at key
  rw [splitEvenRootGroups, ← key,
    ← SplitFormUpperTriangular.pointsMulEquiv_mapPointsFunctor_evenRestriction,
    ← mkQuotient_comp_splitEvenDetKernelRestriction,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    CommHopfAlgCat.quotientPointsHom_apply, BialgHom.mapDomain_apply]

end Even

end TauCeti.AntidiagonalSpecialOrthogonal
