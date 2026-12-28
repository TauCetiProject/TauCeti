/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Simple
import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.GroupTheory.GroupAction.TwoTransitive.DoubleCoset
import TauCeti.GroupTheory.GroupAction.TwoTransitive.FixingSubgroup
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LinearAlgebra.Projectivization.Action

/-!
# The Suzuki groups are doubly transitive

Let `q = 2^(2m+1)` with `m ≠ 0`, let `Sz(q)` be `TauCeti.suzukiGroup m` and `B` its Borel
subgroup `TauCeti.Suzuki.borelSubgroupOf m`. The Bruhat decomposition `Sz(q) = B ∪ B w B`
(`TauCeti.Suzuki.mem_borelSubgroupOf_or_mem_doubleCoset`) says that the elements outside `B` form
a single double coset of `B`, so by the double coset criterion
(`Subgroup.isMultiplyPretransitive_two_quotient_of_mem_or_mem_doubleCoset`) `Sz(q)` is doubly
transitive on the cosets of `B`. The normal core of `B` is trivial
(`TauCeti.Suzuki.normalCore_borelSubgroupOf`), so the action is faithful.

The unipotent subgroup `U` is regular on the cosets other than `B`. In the normalizer of `Sz(q)`,
the stabilizer of the point `B` normalizes `U`, so triple transitivity would make `U` commutative.
The group `B` is also the stabilizer of the point `∞ = [0 : 0 : 0 : 1]` of projective three-space
over `𝔽_q`. The orbit of `∞` is called the Suzuki–Tits ovoid.

## Main definitions and results

* `TauCeti.Suzuki.pointInfty`: the point `∞`.
* `TauCeti.Suzuki.isMultiplyPretransitive_two_suzukiGroup`: `Sz(q)` is doubly transitive on the
  cosets of its Borel subgroup.
* `TauCeti.Suzuki.faithfulSMul_suzukiGroup`: this action is faithful.
* `TauCeti.Suzuki.existsUnique_unipotentSubgroupOf_smul_eq`: `U` is regular on the cosets `≠ B`.
* `TauCeti.Suzuki.isCyclic_fixingSubgroup_pair`, `TauCeti.Suzuki.natCard_fixingSubgroup_pair`: the
  subgroup fixing two distinct points is cyclic of order `q - 1`.
* `TauCeti.Suzuki.not_isMultiplyPretransitive_three_of_le_normalizer`: no group of permutations of
  the cosets that normalizes `Sz(q)` is triply transitive.
* `TauCeti.Suzuki.stabilizer_pointInfty`: the stabilizer of `∞` is the Borel subgroup.
* `TauCeti.Suzuki.bijOn_quotientLift_pointInfty`: the action on the cosets of the Borel subgroup is
  the action on the ovoid.

## References

* P. J. Cameron, *Notes on classical groups*, §7.2, Theorem 7.4 and the remarks after it, p. 80.
-/

public section

open MulAction
open scoped LinearAlgebra.Projectivization

namespace TauCeti.Suzuki

variable {m : ℕ}

/-- The Suzuki group `Sz(2^(2m+1))`, `m ≠ 0`, is doubly transitive on the cosets of its Borel
subgroup. -/
theorem isMultiplyPretransitive_two_suzukiGroup (hm : m ≠ 0) :
    MulAction.IsMultiplyPretransitive (suzukiGroup m) (suzukiGroup m ⧸ borelSubgroupOf m) 2 :=
  Subgroup.isMultiplyPretransitive_two_quotient_of_mem_or_mem_doubleCoset le_rfl
    (mem_borelSubgroupOf_or_mem_doubleCoset m hm)

/-- The Suzuki group acts faithfully on the cosets of its Borel subgroup. -/
instance faithfulSMul_suzukiGroup :
    FaithfulSMul (suzukiGroup m) (suzukiGroup m ⧸ borelSubgroupOf m) :=
  (Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot _).mpr (normalCore_borelSubgroupOf m)

/-- **The unipotent subgroup of `Sz(2^(2m+1))`, `m ≠ 0`, is regular on the cosets other than the
Borel subgroup.** -/
theorem existsUnique_unipotentSubgroupOf_smul_eq (hm : m ≠ 0)
    {x y : suzukiGroup m ⧸ borelSubgroupOf m} (hx : x ≠ (1 : suzukiGroup m))
    (hy : y ≠ (1 : suzukiGroup m)) : ∃! u : unipotentSubgroupOf m, u • x = y :=
  Subgroup.existsUnique_smul_eq_of_mem_or_mem_doubleCoset
    (unipotentSubgroupOf_le_borelSubgroupOf m) (weylOf_notMem_borelSubgroupOf m)
    (mem_borelSubgroupOf_or_mem_doubleCoset_unipotentSubgroupOf hm)
    (fun _ hu _ hu' _ hb _ hb' ↦ eq_of_mul_weylOf_mul_eq hu hu' hb hb') hx hy

/-! ## The stabilizer of two points -/

/-- The subgroup of the Suzuki group fixing the coset `B` of the Borel subgroup and the coset `w B`
of the Weyl element is the torus. -/
theorem fixingSubgroup_one_weylOf :
    fixingSubgroup (suzukiGroup m)
        {((1 : suzukiGroup m) : suzukiGroup m ⧸ borelSubgroupOf m), (weylOf m : _ ⧸ _)} =
      (torus m).range.subgroupOf (suzukiGroup m) := by
  ext g
  simp only [mem_fixingSubgroup_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
    smul_quotientGroup_mk_eq_self_iff, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    InvMemClass.coe_inv, weyl_inv, inv_one, one_mul, mul_one]
  rw [and_congr_right fun h ↦ weyl_mul_mul_weyl_mem_borelSubgroup_iff h]
  exact and_iff_right_of_imp fun h ↦ range_torus_le_borelSubgroup m h

/-- The subgroup of `Sz(2^(2m+1))`, `m ≠ 0`, fixing two distinct cosets of the Borel subgroup is
isomorphic to the multiplicative group of the field with `2^(2m+1)` elements. -/
theorem nonempty_units_mulEquiv_fixingSubgroup_pair (hm : m ≠ 0)
    {x y : suzukiGroup m ⧸ borelSubgroupOf m} (hxy : x ≠ y) :
    Nonempty ((GaloisField 2 (2 * m + 1))ˣ ≃* fixingSubgroup (suzukiGroup m) {x, y}) := by
  have hw : ((1 : suzukiGroup m) : suzukiGroup m ⧸ borelSubgroupOf m) ≠ weylOf m := fun h ↦
    weylOf_notMem_borelSubgroupOf m (by simpa using QuotientGroup.eq.mp h)
  -- By double transitivity the two points may be taken to be `B` and `w B`.
  obtain ⟨g, rfl, rfl⟩ :=
    is_two_pretransitive_iff.mp (isMultiplyPretransitive_two_suzukiGroup hm) hw hxy
  exact ⟨((MonoidHom.ofInjective (torus_injective m)).trans (Subgroup.subgroupOfEquivOfLe
    ((range_torus_le_borelSubgroup m).trans (borelSubgroup_le_suzukiGroup m))).symm).trans
      ((MulEquiv.subgroupCongr fixingSubgroup_one_weylOf.symm).trans
        (SubMulAction.fixingSubgroupEquivFixingSubgroup (g := g) (by simp [Set.smul_set_insert])))⟩

/-- **The subgroup of `Sz(2^(2m+1))`, `m ≠ 0`, fixing two distinct points is cyclic.** -/
theorem isCyclic_fixingSubgroup_pair (hm : m ≠ 0) {x y : suzukiGroup m ⧸ borelSubgroupOf m}
    (hxy : x ≠ y) : IsCyclic (fixingSubgroup (suzukiGroup m) {x, y}) :=
  have ⟨e⟩ := nonempty_units_mulEquiv_fixingSubgroup_pair hm hxy
  e.isCyclic.mp inferInstance

/-- **The subgroup of `Sz(q)` fixing two distinct points has order `q - 1`**, for `q = 2^(2m+1)` and
`m ≠ 0`. -/
theorem natCard_fixingSubgroup_pair (hm : m ≠ 0) {x y : suzukiGroup m ⧸ borelSubgroupOf m}
    (hxy : x ≠ y) : Nat.card (fixingSubgroup (suzukiGroup m) {x, y}) = 2 ^ (2 * m + 1) - 1 := by
  obtain ⟨e⟩ := nonempty_units_mulEquiv_fixingSubgroup_pair hm hxy
  rw [← Nat.card_congr e.toEquiv, Nat.card_units, GaloisField.card 2 _ (by omega)]

/-- In `Sz(8)` the subgroup fixing two distinct points has order `7`. -/
example {x y : suzukiGroup 1 ⧸ borelSubgroupOf 1} (hxy : x ≠ y) :
    Nat.card (fixingSubgroup (suzukiGroup 1) {x, y}) = 7 := by
  norm_num [natCard_fixingSubgroup_pair one_ne_zero hxy]

/-! ## The action is not triply transitive -/

/-- **No group of permutations of the cosets of the Borel subgroup that normalizes the Suzuki group
`Sz(2^(2m+1))`, `m ≠ 0`, is triply transitive.** The group need not contain the Suzuki group. -/
theorem not_isMultiplyPretransitive_three_of_le_normalizer (hm : m ≠ 0)
    {G : Subgroup (Equiv.Perm (suzukiGroup m ⧸ borelSubgroupOf m))}
    (hG : G ≤ Subgroup.normalizer
      (toPermHom (suzukiGroup m) (suzukiGroup m ⧸ borelSubgroupOf m)).range) :
    ¬ IsMultiplyPretransitive G (suzukiGroup m ⧸ borelSubgroupOf m) 3 := fun _ ↦ by
  have hB : fixingSubgroup (suzukiGroup m)
      {((1 : suzukiGroup m) : suzukiGroup m ⧸ borelSubgroupOf m)} = borelSubgroupOf m := by
    ext; simp [mem_fixingSubgroup_iff]
  -- The unipotent subgroup is a normal Sylow subgroup of `B`, so it is characteristic in `B`.
  have hU := (default : Sylow 2 (borelSubgroupOf m)).characteristic_of_normal (by
    rw [coe_sylow_two_borelSubgroupOf]; infer_instance)
  rw [coe_sylow_two_borelSubgroupOf, ← hB] at hU
  exact not_isMulCommutative_unipotentSubgroupOf hm
    (Subgroup.exists_prime_pow_eq_one_of_regular_of_characteristic (Set.ncard_singleton _) _
      (hB.symm ▸ unipotentSubgroupOf_le_borelSubgroupOf m)
      (fun _ _ ↦ existsUnique_unipotentSubgroupOf_smul_eq hm) hG).1

/-- **The Suzuki group `Sz(2^(2m+1))`, `m ≠ 0`, is not triply transitive** on the cosets of its
Borel subgroup. -/
theorem not_isMultiplyPretransitive_three_suzukiGroup (hm : m ≠ 0) :
    ¬ IsMultiplyPretransitive (suzukiGroup m) (suzukiGroup m ⧸ borelSubgroupOf m) 3 := fun _ ↦
  not_isMultiplyPretransitive_three_of_le_normalizer hm Subgroup.le_normalizer
    ((isMultiplyPretransitive_range_toPermHom_iff _ _).mpr ‹_›)

/-! ## The action on the Suzuki–Tits ovoid -/

variable (m) in
/-- The point `∞ = [0 : 0 : 0 : 1]` of projective three-space over `𝔽_q`, `q = 2^(2m+1)`. -/
noncomputable def pointInfty : ℙ (GaloisField 2 (2 * m + 1)) (Fin 4 → GaloisField 2 (2 * m + 1)) :=
  .mk _ ![0, 0, 0, 1] (by simp)

/-- The point `∞` is spanned by the last basis vector. -/
theorem pointInfty_def (m : ℕ) : pointInfty m = .mk _ ![0, 0, 0, 1] (by simp) := (rfl)

/-- The Weyl element carries `∞` to `[1 : 0 : 0 : 0]`. -/
@[simp]
theorem weyl_smul_pointInfty : weyl m • pointInfty m = .mk _ ![1, 0, 0, 0] (by simp) := by
  rw [pointInfty_def]
  refine Projectivization.smul_mk_eq_mk_of_smul_eq_smul (c := 1) _ _ (funext fun i ↦ ?_)
  fin_cases i <;> simp [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The Borel subgroup fixes the point `∞`. -/
@[simp]
theorem smul_pointInfty_of_mem {g : suzukiGroup m} (hg : g ∈ borelSubgroupOf m) :
    g • pointInfty m = pointInfty m := by
  obtain ⟨κ, a, b, h⟩ := mem_borelSubgroup.mp (Subgroup.mem_subgroupOf.mp hg)
  rw [pointInfty_def]
  refine Projectivization.smul_mk_eq_mk_of_smul_eq_smul
    (c := (κ : GaloisField 2 (2 * m + 1))⁻¹) _ _ (funext fun i ↦ ?_)
  fin_cases i <;> simp [Subgroup.smul_def, Units.smul_def, ← h, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]

/-- **The stabilizer of the point `∞` in `Sz(2^(2m+1))`, `m ≠ 0`, is the Borel subgroup.** -/
@[simp]
theorem stabilizer_pointInfty (hm : m ≠ 0) :
    stabilizer (suzukiGroup m) (pointInfty m) = borelSubgroupOf m := by
  refine (Subgroup.eq_or_eq_top_of_le_of_notMem_imp_mem_doubleCoset (borelSubgroupOf m) _ (weylOf m)
    (fun {g} hg ↦ (mem_borelSubgroupOf_or_mem_doubleCoset m hm g).resolve_left hg)
    fun _ hg ↦ smul_pointInfty_of_mem hg).resolve_right fun h ↦ ?_
  -- The Weyl element does not fix `∞`, since `w • ∞ = [1 : 0 : 0 : 0]`.
  have hw : weylOf m • pointInfty m = pointInfty m := mem_stabilizer_iff.mp (h ▸ Subgroup.mem_top _)
  rw [Subgroup.mk_smul, weyl_smul_pointInfty, pointInfty_def, Projectivization.mk_eq_mk_iff'] at hw
  simpa using congrFun hw.choose_spec 0

/-- The point `∞` is a fixed point of the Borel subgroup. -/
theorem pointInfty_mem_fixedPoints : pointInfty m ∈ fixedPoints (borelSubgroupOf m) _ :=
  mem_fixedPoints.mpr fun g ↦ (Subgroup.smul_def g _).trans (smul_pointInfty_of_mem g.property)

/-- **The action of `Sz(2^(2m+1))`, `m ≠ 0`, on the cosets of its Borel subgroup `B` is its action
on the Suzuki–Tits ovoid**: `g B ↦ g • ∞` is an equivariant bijection onto the orbit of `∞`. -/
theorem bijOn_quotientLift_pointInfty (hm : m ≠ 0) :
    Set.BijOn ((borelSubgroupOf m).quotientLift (pointInfty m) pointInfty_mem_fixedPoints)
      Set.univ (orbit (suzukiGroup m) (pointInfty m)) := by
  rw [← Subgroup.range_quotientLift (hs := pointInfty_mem_fixedPoints), ← Set.image_univ]
  exact (Subgroup.quotientLift_injective_iff.mpr (stabilizer_pointInfty hm)).injOn.bijOn_image

end TauCeti.Suzuki
