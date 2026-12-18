/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.GroupTheory.NormalSubgroup.Socle
import Mathlib.GroupTheory.Complement
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.GroupTheory.GroupAction.Centralizer
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.GroupAction.Regular.Basic
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Perm.Centralizer.Transitive

/-!
# The socle of a primitive permutation group

Let a group `G` act faithfully and quasi-primitively on `Ω`; this includes every faithful primitive
action. Each statement of this file assumes faithfulness only of the subgroups that need it,
namely of some of the normal subgroups in the statement and of their centralizers; when `G` acts
faithfully, so does every subgroup. A nontrivial normal subgroup of `G` is then transitive
(`MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot`) and its centralizer in `G`
acts freely (`Subgroup.isCancelSMul_centralizer_of_normal_of_ne_bot`). This file describes the
minimal normal subgroups of `G`: there are at most two, and at most one if one of them is
commutative. Consequently the socle of `G` is trivial, or a minimal normal subgroup, or the join
of two minimal normal subgroups. The first case does not occur for a finite nontrivial `G`
(`Subgroup.socle_eq_bot_iff`), and the second is `Subgroup.IsMinimalNormal.socle_eq_of_forall_eq`.

* A nontrivial normal subgroup that acts freely is a minimal normal subgroup; this needs only a
  quasi-primitive action on a nonempty type.
* A nontrivial commutative normal subgroup `N` is regular and equal to its centralizer
  (`Subgroup.isCancelSMul_of_normal_of_isMulCommutative`,
  `Subgroup.centralizer_eq_self_of_normal_of_isMulCommutative`). So it is a minimal normal subgroup
  containing its centralizer, hence the only minimal normal subgroup and the socle of `G`.
* The centralizer of a nontrivial normal subgroup `T` is trivial or a minimal normal subgroup. If
  `T` is not commutative, then in the second case the centralizer is not `T`, and `T` and its
  centralizer are both regular
  (`Subgroup.centralizer_eq_bot_or_isMinimalNormal_of_not_isMulCommutative`).
* If `K` and `L` are distinct minimal normal subgroups, they centralize each other
  (`Subgroup.IsMinimalNormal.le_centralizer_of_ne`). Hence each of `K` and `L` is the centralizer
  of the other (`Subgroup.eq_centralizer_of_normal_of_le_centralizer`), both are regular, and there
  is no third minimal normal subgroup, so the socle of `G` is `K ⊔ L`. Neither is commutative,
  since a commutative one would be the only minimal normal subgroup. The centralizer of the image
  of `K` in `Equiv.Perm Ω` is the
  image of `L`, and a base point `a` gives an isomorphism from `K` onto `L` sending `k` to the
  element `l` with `l • a = k⁻¹ • a`.

A minimal normal subgroup `N` of a group, if `N` itself acts faithfully and quasi-primitively on
`Ω`, is a simple group or has `(Nat.card Ω) ^ 2` elements: a finite `N` is the join of its minimal
normal subgroups, so if it is not simple it has two of them, which are regular and meet trivially.

No finiteness is assumed in these results. The last result of the file is about finite
groups: when `G` is finite and solvable, a minimal normal subgroup is elementary abelian of order
`p ^ k`, by `Subgroup.IsMinimalNormal.exists_prime_mulEquiv_pi_zmod`, and, being commutative,
it acts regularly. So the number of points is a prime power: this is a theorem of Galois. For
instance a group acting faithfully and primitively on six points, such as `A₅` acting on the six
points of the projective line over `𝔽₅`, is not solvable.

## Main definitions

* `Subgroup.IsMinimalNormal.mulEquivOfNe`: the isomorphism between two distinct minimal normal
  subgroups given by a base point.

## Main results

* `Subgroup.isMinimalNormal_of_normal_of_isCancelSMul`: a nontrivial normal subgroup acting freely
  is a minimal normal subgroup.
* `Subgroup.isMinimalNormal_of_normal_of_isMulCommutative`,
  `Subgroup.IsMinimalNormal.eq_of_normal_of_isMulCommutative`,
  `Subgroup.socle_eq_of_normal_of_isMulCommutative`: a nontrivial commutative normal subgroup is a
  minimal normal subgroup, is the only one, and is the socle.
* `Subgroup.isMinimalNormal_centralizer_of_normal`: a nontrivial centralizer of a nontrivial
  normal subgroup is a minimal normal subgroup.
* `Subgroup.centralizer_eq_bot_or_isMinimalNormal_of_not_isMulCommutative`: the centralizer of a
  noncommutative normal subgroup `T` is trivial, or a minimal normal subgroup other than `T`, with
  `T` and the centralizer both regular.
* `Subgroup.IsMinimalNormal.isPretransitive`, `Subgroup.IsMinimalNormal.isCancelSMul_centralizer`:
  a minimal normal subgroup is transitive and its centralizer acts freely.
* `Subgroup.IsMinimalNormal.eq_centralizer_of_ne`, `Subgroup.IsMinimalNormal.isCancelSMul_of_ne`,
  `Subgroup.IsMinimalNormal.eq_or_eq_of_ne`: of two distinct minimal normal subgroups, each is the
  centralizer of the other, both are regular, and there is no third.
* `Subgroup.IsMinimalNormal.socle_eq_sup_of_ne`: the socle is the join of two distinct minimal
  normal subgroups.
* `Subgroup.IsMinimalNormal.centralizer_range_toPermHom_eq_of_ne`: the centralizer in
  `Equiv.Perm Ω` of the image of one of two distinct minimal normal subgroups is the image of the
  other.
* `Subgroup.IsMinimalNormal.mulEquivOfNe_apply_smul`, `Subgroup.IsMinimalNormal.mulEquivOfNe_symm`:
  the isomorphism sends `k` to the element moving `a` to `k⁻¹ • a`, and its inverse is the
  isomorphism in the other direction.
* `Subgroup.IsMinimalNormal.isSimpleGroup_or_natCard_eq_sq`: a minimal normal subgroup `N` of a
  group that itself acts faithfully and quasi-primitively on `Ω` (no action of the ambient group
  is assumed) is a simple group or has `(Nat.card Ω) ^ 2` elements.
* `MulAction.IsQuasiPreprimitive.isPrimePow_natCard`: **Galois's theorem**, a finite solvable
  group acting faithfully and quasi-primitively on at least two points acts on a set whose size
  is a prime power.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Theorem 4.3B and Corollary 4.3B, pp. 114-115, and the proof of Theorem 7.2E.
* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, Theorem 4.4.
-/

public section

namespace Subgroup

open MulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-! ### Normal subgroups acting freely, and commutative normal subgroups -/

variable (Ω) in
/-- In a group acting quasi-primitively on a nonempty type `Ω`, a nontrivial normal subgroup that
acts freely, and so regularly, is a minimal normal subgroup. -/
theorem isMinimalNormal_of_normal_of_isCancelSMul [Nonempty Ω] [IsQuasiPreprimitive G Ω]
    (N : Subgroup G) [N.Normal] [IsCancelSMul N Ω] (hN : N ≠ ⊥) : N.IsMinimalNormal :=
  isMinimalNormal_iff.mpr ⟨‹_›, hN, fun _ hMN _ ↦ or_iff_not_imp_left.mpr fun hM ↦
    TauCeti.MulAction.eq_of_normal_of_le_of_stabilizer_eq_bot
      (IsCancelSMul.stabilizer_eq_bot (Classical.arbitrary Ω)) hMN hM⟩

variable (Ω) in
/-- In a group acting quasi-primitively on `Ω`, a nontrivial commutative normal subgroup that acts
faithfully is a minimal normal subgroup. When the whole group acts faithfully, so does every
subgroup. -/
theorem isMinimalNormal_of_normal_of_isMulCommutative [IsQuasiPreprimitive G Ω]
    (N : Subgroup G) [N.Normal] [FaithfulSMul N Ω] [IsMulCommutative N] (hN : N ≠ ⊥) :
    N.IsMinimalNormal := by
  have := isCancelSMul_of_normal_of_isMulCommutative (X := Ω) N
  -- The nontrivial subgroup `N` acts faithfully on `Ω`, so `Ω` has a point.
  have := (nontrivial_iff_ne_bot N).mpr hN
  have := FaithfulSMul.nonempty N Ω
  exact isMinimalNormal_of_normal_of_isCancelSMul Ω N hN

variable (Ω) in
/-- In a group acting quasi-primitively on `Ω`, every minimal normal subgroup is equal to any
given nontrivial commutative normal subgroup whose centralizer acts faithfully on `Ω`. When the
whole group acts faithfully, so does every subgroup. -/
theorem IsMinimalNormal.eq_of_normal_of_isMulCommutative
    [IsQuasiPreprimitive G Ω] {L : Subgroup G} (hL : L.IsMinimalNormal)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] [FaithfulSMul (centralizer (N : Set G)) Ω]
    (hN : N ≠ ⊥) : L = N :=
  -- The commutative subgroup `N` is contained in its centralizer, so it acts faithfully.
  have := faithfulSMul_of_le (α := Ω) (le_centralizer_iff_isMulCommutative.mpr ‹IsMulCommutative N›)
  (isMinimalNormal_of_normal_of_isMulCommutative Ω N hN).eq_of_centralizer_le
    (centralizer_eq_self_of_normal_of_isMulCommutative Ω N hN).le hL

variable (Ω) in
/-- In a group acting quasi-primitively on `Ω`, a nontrivial commutative normal subgroup whose
centralizer acts faithfully on `Ω` is the socle. When the whole group acts faithfully, so does
every subgroup. -/
theorem socle_eq_of_normal_of_isMulCommutative [IsQuasiPreprimitive G Ω]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] [FaithfulSMul (centralizer (N : Set G)) Ω]
    (hN : N ≠ ⊥) : socle G = N :=
  -- The commutative subgroup `N` is contained in its centralizer, so it acts faithfully.
  have := faithfulSMul_of_le (α := Ω) (le_centralizer_iff_isMulCommutative.mpr ‹IsMulCommutative N›)
  (isMinimalNormal_of_normal_of_isMulCommutative Ω N hN).socle_eq_of_centralizer_le
    (centralizer_eq_self_of_normal_of_isMulCommutative Ω N hN).le

/-! ### The centralizer of a normal subgroup -/

variable (Ω) in
/-- In a group acting quasi-primitively on `Ω`, let `T` be a nontrivial normal subgroup such that
`T` and its centralizer act faithfully on `Ω`. If the centralizer of `T` is nontrivial, it is a
minimal normal subgroup. When the whole group acts faithfully, so does every subgroup. -/
theorem isMinimalNormal_centralizer_of_normal [IsQuasiPreprimitive G Ω] (T : Subgroup G)
    [T.Normal] [FaithfulSMul T Ω] [FaithfulSMul (centralizer (T : Set G)) Ω] (hT : T ≠ ⊥)
    (hC : centralizer (T : Set G) ≠ ⊥) : (centralizer (T : Set G)).IsMinimalNormal :=
  -- A nontrivial normal subgroup `M` of the centralizer is its centralizer, being transitive.
  isMinimalNormal_iff.mpr ⟨inferInstance, hC, fun _ hMC hM ↦ or_iff_not_imp_left.mpr fun hM' ↦
    have := hM
    eq_centralizer_of_normal_of_le_centralizer Ω hT hM' hMC⟩

variable (Ω) in
/-- **The centralizer of a noncommutative normal subgroup of a quasi-primitive group.** In a group
acting quasi-primitively on `Ω`, let `T` be a noncommutative normal subgroup such that `T` and its
centralizer act faithfully on `Ω`. Then the centralizer of `T` is trivial, or it is a minimal
normal subgroup other than `T`, and then `T` and its centralizer both act freely, so regularly.
Neither simplicity nor minimality of `T` is assumed. When the whole group acts faithfully, so does
every subgroup. -/
theorem centralizer_eq_bot_or_isMinimalNormal_of_not_isMulCommutative [IsQuasiPreprimitive G Ω]
    (T : Subgroup G) [T.Normal] [FaithfulSMul T Ω] [FaithfulSMul (centralizer (T : Set G)) Ω]
    (hT : ¬IsMulCommutative T) :
    centralizer (T : Set G) = ⊥ ∨ (centralizer (T : Set G)).IsMinimalNormal ∧
      centralizer (T : Set G) ≠ T ∧ IsCancelSMul T Ω ∧
        IsCancelSMul (centralizer (T : Set G)) Ω := by
  refine or_iff_not_imp_left.mpr fun hC ↦ ?_
  have hT' : T ≠ ⊥ := by
    rintro rfl
    exact hT inferInstance
  exact ⟨isMinimalNormal_centralizer_of_normal Ω T hT' hC,
    fun h ↦ hT (le_centralizer_iff_isMulCommutative.mp h.ge),
    isCancelSMul_of_normal_of_centralizer_ne_bot T hC,
    isCancelSMul_centralizer_of_normal_of_ne_bot T hT'⟩

namespace IsMinimalNormal

variable {K L : Subgroup G}

/-! ### Minimal normal subgroups -/

/-- In a group acting quasi-primitively, a minimal normal subgroup that acts faithfully acts
transitively. When the whole group acts faithfully, so does every subgroup. -/
theorem isPretransitive [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω]
    (hK : K.IsMinimalNormal) : IsPretransitive K Ω :=
  have := hK.normal
  IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot K hK.ne_bot

/-- In a group acting quasi-primitively, let `K` be a minimal normal subgroup such that `K` and
its centralizer act faithfully. Then the centralizer of `K` acts freely. When the whole group acts
faithfully, so does every subgroup. -/
theorem isCancelSMul_centralizer [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω]
    [FaithfulSMul (centralizer (K : Set G)) Ω] (hK : K.IsMinimalNormal) :
    IsCancelSMul (centralizer (K : Set G)) Ω :=
  have := hK.normal
  isCancelSMul_centralizer_of_normal_of_ne_bot K hK.ne_bot

/-! ### Two distinct minimal normal subgroups -/

variable (Ω) in
/-- In a group acting quasi-primitively on `Ω`, let `K` and `L` be distinct minimal normal
subgroups such that `K` and its centralizer act faithfully on `Ω`. Then `L` is the centralizer of
`K`. When the whole group acts faithfully, so does every subgroup. -/
theorem eq_centralizer_of_ne [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω]
    [FaithfulSMul (centralizer (K : Set G)) Ω]
    (hK : K.IsMinimalNormal) (hL : L.IsMinimalNormal) (hKL : K ≠ L) :
    L = centralizer (K : Set G) :=
  have := hK.normal
  have := hL.normal
  eq_centralizer_of_normal_of_le_centralizer Ω hK.ne_bot hL.ne_bot (hK.le_centralizer_of_ne hL hKL)

/-- In a group acting quasi-primitively, a minimal normal subgroup `K` that acts faithfully acts
freely, and so regularly, when there is a second minimal normal subgroup `L` that acts faithfully:
the actions of `K` and `L` commute, and `L` is transitive. When the whole group acts faithfully,
so does every subgroup. -/
theorem isCancelSMul_of_ne [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω] [FaithfulSMul L Ω]
    (hK : K.IsMinimalNormal) (hL : L.IsMinimalNormal) (hKL : K ≠ L) :
    IsCancelSMul K Ω :=
  have := hL.isPretransitive (Ω := Ω)
  have : SMulCommClass L K Ω :=
    smulCommClass_of_le_centralizer L (hL.le_centralizer_of_ne hK hKL.symm)
  TauCeti.isCancelSMul_of_smulCommClass_of_isPretransitive L

variable (Ω) in
/-- In a group acting quasi-primitively on `Ω`, let `K` and `L` be distinct minimal normal
subgroups such that `K` and its centralizer act faithfully on `Ω`. Then `K` and `L` are the only
minimal normal subgroups. When the whole group acts faithfully, so does every subgroup. -/
theorem eq_or_eq_of_ne [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω]
    [FaithfulSMul (centralizer (K : Set G)) Ω]
    (hK : K.IsMinimalNormal) (hL : L.IsMinimalNormal) (hKL : K ≠ L)
    {M : Subgroup G} (hM : M.IsMinimalNormal) : M = K ∨ M = L :=
  or_iff_not_imp_left.mpr fun hMK ↦
    (hK.eq_centralizer_of_ne Ω hM (Ne.symm hMK)).trans (hK.eq_centralizer_of_ne Ω hL hKL).symm

variable (Ω) in
/-- In a group acting quasi-primitively on `Ω`, let `K` and `L` be distinct minimal normal
subgroups such that `K` and its centralizer act faithfully on `Ω`. Then the socle is `K ⊔ L`.
When the whole group acts faithfully, so does every subgroup. -/
theorem socle_eq_sup_of_ne [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω]
    [FaithfulSMul (centralizer (K : Set G)) Ω]
    (hK : K.IsMinimalNormal) (hL : L.IsMinimalNormal) (hKL : K ≠ L) : socle G = K ⊔ L :=
  hK.socle_eq_sup_of_forall_eq_or_eq hL fun _ hM ↦ hK.eq_or_eq_of_ne Ω hL hKL hM

/-- In a group acting quasi-primitively on `Ω`, let `K` and `L` be distinct minimal normal
subgroups that act faithfully on `Ω`. The centralizer in `Equiv.Perm Ω` of the image of `K` is the
image of `L`. When the whole group acts faithfully, so does every subgroup. -/
theorem centralizer_range_toPermHom_eq_of_ne [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω]
    [FaithfulSMul L Ω] (hK : K.IsMinimalNormal) (hL : L.IsMinimalNormal) (hKL : K ≠ L) :
    centralizer (Set.range (toPermHom K Ω)) = (toPermHom L Ω).range := by
  have := hK.isPretransitive (Ω := Ω)
  have := hL.isPretransitive (Ω := Ω)
  have : SMulCommClass K L Ω := smulCommClass_of_le_centralizer K (hK.le_centralizer_of_ne hL hKL)
  exact TauCeti.MulAction.centralizer_range_toPermHom_eq_range_of_smulCommClass K L

/-- In a group acting quasi-primitively on `Ω`, the isomorphism between two distinct minimal
normal subgroups `K` and `L` that act faithfully on `Ω`, given by a base point `a`: it sends `k` to
the element `l` of `L` with `l • a = k⁻¹ • a`; see `mulEquivOfNe_apply_smul`. It is
`TauCeti.MulAction.regularMulEquivOfSMulCommClass` for the actions of `K` and `L`, which are
regular and commute. When the whole group acts faithfully, so does every subgroup. -/
noncomputable def mulEquivOfNe [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω] [FaithfulSMul L Ω]
    (hK : K.IsMinimalNormal) (hL : L.IsMinimalNormal) (hKL : K ≠ L) (a : Ω) : K ≃* L :=
  haveI := hK.isPretransitive (Ω := Ω)
  haveI := hL.isPretransitive (Ω := Ω)
  haveI := hK.isCancelSMul_of_ne (Ω := Ω) hL hKL
  haveI : SMulCommClass K L Ω :=
    smulCommClass_of_le_centralizer K (hK.le_centralizer_of_ne hL hKL)
  TauCeti.MulAction.regularMulEquivOfSMulCommClass K L a

/-- The isomorphism between two distinct minimal normal subgroups given by the base point `a`
sends `k` to an element moving `a` to `k⁻¹ • a`. Since `L` acts freely, this value determines the
element. Here the group acts quasi-primitively and `K` and `L` act faithfully. -/
@[simp]
theorem mulEquivOfNe_apply_smul [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω] [FaithfulSMul L Ω]
    (hK : K.IsMinimalNormal) (hL : L.IsMinimalNormal) (hKL : K ≠ L) (a : Ω) (k : K) :
    mulEquivOfNe hK hL hKL a k • a = k⁻¹ • a := by
  rw [mulEquivOfNe, TauCeti.MulAction.regularMulEquivOfSMulCommClass_apply_smul]

/-- The inverse of the isomorphism from `K` onto `L` given by the base point `a` is the
isomorphism from `L` onto `K` given by `a`. Here the group acts quasi-primitively and `K` and `L`
act faithfully. -/
@[simp]
theorem mulEquivOfNe_symm [IsQuasiPreprimitive G Ω] [FaithfulSMul K Ω] [FaithfulSMul L Ω]
    (hK : K.IsMinimalNormal) (hL : L.IsMinimalNormal) (hKL : K ≠ L) (a : Ω) :
    (mulEquivOfNe hK hL hKL a).symm = mulEquivOfNe hL hK hKL.symm a := by
  have := hK.isCancelSMul_of_ne (Ω := Ω) hL hKL
  refine MulEquiv.ext fun l ↦ IsCancelSMul.right_cancel _ _ a ?_
  rw [mulEquivOfNe_apply_smul, mulEquivOfNe,
    TauCeti.MulAction.regularMulEquivOfSMulCommClass_symm_apply_smul]

/-! ### A minimal normal subgroup acting quasi-primitively -/

omit [MulAction G Ω] in
/-- Let `N` be a minimal normal subgroup of a group `G`, acting faithfully and quasi-primitively on
`Ω`. Then `N` is a simple group or has `(Nat.card Ω) ^ 2` elements. Indeed, if a finite `N` is not
simple, it is the join of two minimal normal subgroups of `N`, which are regular and meet
trivially.

Only an action of `N` is assumed. No finiteness is assumed: if `N` is infinite then so is `Ω`, and
both cardinalities are `0`. -/
theorem isSimpleGroup_or_natCard_eq_sq {N : Subgroup G} [MulAction N Ω] [FaithfulSMul N Ω]
    [IsQuasiPreprimitive N Ω] (hN : N.IsMinimalNormal) :
    IsSimpleGroup N ∨ Nat.card N = Nat.card Ω ^ 2 := by
  have : Nontrivial N := (nontrivial_iff_ne_bot N).mpr hN.ne_bot
  obtain ⟨a⟩ := FaithfulSMul.nonempty N Ω
  rcases finite_or_infinite N with _ | _
  swap
  · -- A group acting faithfully on a finite type is finite.
    have : Infinite Ω := not_finite_iff_infinite.mp fun _ ↦
      have := Finite.of_injective _ (toPerm_injective (α := N) (β := Ω))
      not_finite N
    exact Or.inr (by
      rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite, zero_pow two_ne_zero])
  -- Let `A` be a minimal normal subgroup of `N`. The socle of `N` is `N`, so if `A` is the only
  -- minimal normal subgroup of `N`, then `A = N` and `N` is simple.
  obtain ⟨A, hA, -⟩ := exists_isMinimalNormal_le (M := (⊤ : Subgroup N)) top_ne_bot
  refine or_iff_not_imp_left.mpr fun hsimple ↦ ?_
  obtain ⟨B, hB, hBA⟩ : ∃ B : Subgroup N, B.IsMinimalNormal ∧ B ≠ A := by
    by_contra! h
    obtain rfl : A = ⊤ := (hA.socle_eq_of_forall_eq h).symm.trans hN.socle_eq_top
    exact hsimple (isMinimalNormal_top_iff.mp hA)
  -- Otherwise `N` has a second one, `B`. Then `A` and `B` are regular, and `N` is their join.
  have := hA.normal
  have := hB.normal
  have := hA.isPretransitive (Ω := Ω)
  have := hB.isPretransitive (Ω := Ω)
  have := hA.isCancelSMul_of_ne (Ω := Ω) hB hBA.symm
  have := hB.isCancelSMul_of_ne (Ω := Ω) hA hBA
  have hsup : A ⊔ B = ⊤ := (hA.socle_eq_sup_of_ne Ω hB hBA.symm).symm.trans hN.socle_eq_top
  have hAB : A.IsComplement' B :=
    isComplement'_of_disjoint_and_mul_eq_univ (hA.disjoint_of_ne hB hBA.symm)
      (by rw [← mul_normal, hsup, coe_top])
  rw [← hAB.card_mul_card, natCard_eq_of_regular A a, natCard_eq_of_regular B a, sq]

end IsMinimalNormal

end Subgroup

namespace MulAction.IsQuasiPreprimitive

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- **Galois's theorem on solvable primitive groups.** A solvable group acting faithfully and
quasi-primitively on a finite set with at least two points, for instance faithfully and
primitively, acts on a set whose number of elements is a prime power. -/
theorem isPrimePow_natCard [Finite Ω] [Nontrivial Ω] [Group.IsSolvable G] [FaithfulSMul G Ω]
    [IsQuasiPreprimitive G Ω] : IsPrimePow (Nat.card Ω) := by
  have : Finite G := Finite.of_injective _ (toPerm_injective (α := G) (β := Ω))
  -- `G` is nontrivial, since it moves some point.
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  obtain ⟨g, hg⟩ := exists_smul_eq G a b
  have : Nontrivial G := ⟨⟨g, 1, fun h ↦ hab (by rwa [h, one_smul] at hg)⟩⟩
  -- A minimal normal subgroup `N` is elementary abelian, and it acts regularly.
  obtain ⟨N, hN, -⟩ := Subgroup.exists_isMinimalNormal_le (M := (⊤ : Subgroup G)) top_ne_bot
  have := hN.normal
  have := hN.isMulCommutative
  have := Subgroup.isCancelSMul_of_normal_of_isMulCommutative (X := Ω) N
  have := isPretransitive_of_normal_of_ne_bot (X := Ω) N hN.ne_bot
  obtain ⟨p, hp, k, ⟨e⟩⟩ := hN.exists_prime_mulEquiv_pi_zmod
  -- A regular action has as many points as group elements.
  have hΩN : Nat.card Ω = Nat.card N :=
    (Nat.dvd_antisymm (natCard_dvd_natCard_of_isCancelSMul (G := N))
      (TauCeti.natCard_dvd_natCard_of_isPretransitive N)).symm
  have hcard : Nat.card Ω = p ^ k := by
    rw [hΩN, Nat.card_congr e.toEquiv]
    simp [Nat.card_fun, Nat.card_congr Multiplicative.toAdd]
  have hk : k ≠ 0 := by
    rintro rfl
    exact (Finite.one_lt_card (α := Ω)).ne' (by rw [hcard, pow_zero])
  exact hcard ▸ hp.isPrimePow.pow hk

end MulAction.IsQuasiPreprimitive
