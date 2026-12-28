/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Ring.Action.Subobjects
public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.GroupTheory.GroupAction.OfQuotient
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.GroupTheory.GroupAction.FixedPoints

/-!
# Invariant subrings and fixed-point unit reflection

An invariant subring for a monoid action remains invariant after restricting the action to a
submonoid, or to any other submonoid-like subobject such as a subgroup. This instance lets
constructions such as ramification groups be applied directly to a subgroup of the acting group.

`FixedPoints.mem_subring` and `FixedPoints.coe_subring` describe the fixed subring
`FixedPoints.subring B G`, and `TauCeti.fixedPoints_subring_bot` shows that the trivial subgroup
fixes all of `B`. A normal subgroup's fixed subring carries the quotient action, with the
noncommutative construction `Subgroup.fixedPointsSubringQuotientAction`. We also record the
canonical equivalences between fixed-point subobjects
(`TauCeti.fixedPointsAddSubgroupEquivSubring`, `TauCeti.fixedPointsSubmonoidEquivSubsemiring`,
`TauCeti.fixedPointsSubsemiringEquivSubring`,
`TauCeti.fixedPointsSubsemiringEquivSubalgebra`, `TauCeti.fixedPointsSubringEquivSubalgebra`),
that inclusions from `FixedPoints.subring B G` and `FixedPoints.subalgebra A B G` into `B` reflect
and preserve units (`TauCeti.isUnit_coe_fixedPoints_subring_iff`,
`TauCeti.isUnit_coe_fixedPoints_subalgebra_iff`) and divisibility under left-cancellative
multiplication (`TauCeti.coe_dvd_coe_fixedPoints_subsemiring_iff`,
`TauCeti.coe_dvd_coe_fixedPoints_subring_iff`, `TauCeti.coe_dvd_coe_fixedPoints_subalgebra_iff`)
or by a left regular element (`TauCeti.coe_dvd_coe_fixedPoints_subsemiring_iff_of_isLeftRegular`,
`TauCeti.coe_dvd_coe_fixedPoints_subring_iff_of_isLeftRegular`,
`TauCeti.coe_dvd_coe_fixedPoints_subalgebra_iff_of_isLeftRegular`),
and the tower infrastructure `B^G ≤ B^H` (`TauCeti.fixedPoints_subalgebra_le`,
`TauCeti.fixedPointsSubalgebraAlgebra`, `TauCeti.coe_algebraMap_fixedPoints_subalgebra`,
`TauCeti.isScalarTower_fixedPoints_subalgebra`, `TauCeti.faithfulSMul_fixedPoints_subalgebra`).

Finally, `TauCeti.algebraMap_div_algebraMap_mem_fixedPoints_iff` says that in a division semiring
`L` containing a commutative semiring `B`, with an action of a monoid on `L` compatible with its
scalar action on `B`, the fraction `b / c` is invariant if and only if `(g • b) * c = b * (g • c)`
for all `g`.
-/

public section

/-- Coercing the action on an invariant subring gives the ambient action. -/
@[simp low, norm_cast] -- Prefer specialized rules such as `TauCeti.coe_smul_integer`.
theorem IsInvariantSubring.coe_smul {M R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R]
    {S : Subring R} [IsInvariantSubring M S] (g : M) (a : S) :
    ((g • a : S) : R) = g • (a : R) :=
  (rfl)

namespace Submonoid

variable {M R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R]
variable {S : Type*} [SetLike S M] [SubmonoidClass S M] (s : S)
variable (U : Subring R) [IsInvariantSubring M U]

/-- A subring invariant under a monoid action is invariant under the restricted action of every
submonoid-like subobject, such as a submonoid or a subgroup. -/
instance isInvariantSubring : IsInvariantSubring s U where
  smul_mem m _ hx := IsInvariantSubring.smul_mem (m : M) hx

end Submonoid

namespace FixedPoints

variable {B G : Type*} [Ring B] [Monoid G] [MulSemiringAction G B]

/-- Membership in the fixed subring. -/
@[simp]
theorem mem_subring {x : B} : x ∈ FixedPoints.subring B G ↔ ∀ g : G, g • x = x :=
  Iff.rfl

/-- The fixed subring has the fixed points of the action as its underlying set. -/
@[simp, norm_cast]
theorem coe_subring : (FixedPoints.subring B G : Set B) = MulAction.fixedPoints G B :=
  (rfl)

end FixedPoints

namespace TauCeti

section FixedPointsEquiv

/-- The canonical additive equivalence between the fixed-point additive subgroup and subring. -/
def fixedPointsAddSubgroupEquivSubring (B G : Type*) [Ring B] [Monoid G]
    [MulSemiringAction G B] : FixedPoints.addSubgroup G B ≃+ FixedPoints.subring B G where
  toFun x := ⟨x, FixedPoints.mem_subring.mpr ((FixedPoints.mem_addSubgroup G B x).mp x.property)⟩
  invFun x := ⟨x, (FixedPoints.mem_addSubgroup G B x).mpr (FixedPoints.mem_subring.mp x.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- The fixed-point additive equivalence preserves the underlying ring element. -/
@[simp]
theorem coe_fixedPointsAddSubgroupEquivSubring_apply {B G : Type*} [Ring B] [Monoid G]
    [MulSemiringAction G B] (x : FixedPoints.addSubgroup G B) :
    ((fixedPointsAddSubgroupEquivSubring B G x : FixedPoints.subring B G) : B) = x :=
  (rfl)

/-- The inverse fixed-point additive equivalence preserves the underlying ring element. -/
@[simp]
theorem coe_fixedPointsAddSubgroupEquivSubring_symm_apply {B G : Type*} [Ring B] [Monoid G]
    [MulSemiringAction G B] (x : FixedPoints.subring B G) :
    (((fixedPointsAddSubgroupEquivSubring B G).symm x : FixedPoints.addSubgroup G B) : B) = x :=
  (rfl)

/-- The canonical multiplicative equivalence
`FixedPoints.submonoid G B ≃* FixedPoints.subsemiring B G`. -/
def fixedPointsSubmonoidEquivSubsemiring (B G : Type*) [Semiring B] [Monoid G]
    [MulSemiringAction G B] : FixedPoints.submonoid G B ≃* FixedPoints.subsemiring B G :=
  MulEquiv.refl _

@[simp]
theorem coe_fixedPointsSubmonoidEquivSubsemiring_apply {B G : Type*} [Semiring B] [Monoid G]
    [MulSemiringAction G B] (x : FixedPoints.submonoid G B) :
    ((fixedPointsSubmonoidEquivSubsemiring B G x : FixedPoints.subsemiring B G) : B) = x :=
  (rfl)

@[simp]
theorem coe_fixedPointsSubmonoidEquivSubsemiring_symm_apply {B G : Type*} [Semiring B] [Monoid G]
    [MulSemiringAction G B] (x : FixedPoints.subsemiring B G) :
    (((fixedPointsSubmonoidEquivSubsemiring B G).symm x : FixedPoints.submonoid G B) : B) = x :=
  (rfl)

/-- The canonical ring isomorphism `FixedPoints.subsemiring B G ≃+* FixedPoints.subring B G`. -/
def fixedPointsSubsemiringEquivSubring (B G : Type*) [Ring B] [Monoid G]
    [MulSemiringAction G B] : FixedPoints.subsemiring B G ≃+* FixedPoints.subring B G :=
  RingEquiv.refl _

@[simp]
theorem coe_fixedPointsSubsemiringEquivSubring_apply {B G : Type*} [Ring B] [Monoid G]
    [MulSemiringAction G B] (x : FixedPoints.subsemiring B G) :
    ((fixedPointsSubsemiringEquivSubring B G x : FixedPoints.subring B G) : B) = x :=
  (rfl)

@[simp]
theorem coe_fixedPointsSubsemiringEquivSubring_symm_apply {B G : Type*} [Ring B] [Monoid G]
    [MulSemiringAction G B] (x : FixedPoints.subring B G) :
    (((fixedPointsSubsemiringEquivSubring B G).symm x : FixedPoints.subsemiring B G) : B) = x :=
  (rfl)

/-- The canonical ring isomorphism
`FixedPoints.subsemiring B G ≃+* FixedPoints.subalgebra A B G`. -/
def fixedPointsSubsemiringEquivSubalgebra (A B G : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B] :
    FixedPoints.subsemiring B G ≃+* FixedPoints.subalgebra A B G :=
  RingEquiv.refl _

@[simp]
theorem coe_fixedPointsSubsemiringEquivSubalgebra_apply {A B G : Type*} [CommSemiring A]
    [Semiring B] [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    (x : FixedPoints.subsemiring B G) :
    ((fixedPointsSubsemiringEquivSubalgebra A B G x : FixedPoints.subalgebra A B G) : B) = x :=
  (rfl)

@[simp]
theorem coe_fixedPointsSubsemiringEquivSubalgebra_symm_apply {A B G : Type*} [CommSemiring A]
    [Semiring B] [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    (x : FixedPoints.subalgebra A B G) :
    (((fixedPointsSubsemiringEquivSubalgebra A B G).symm x : FixedPoints.subsemiring B G) : B) =
      x :=
  (rfl)

variable (A B G : Type*) [CommSemiring A] [Ring B] [Algebra A B] [Monoid G]
  [MulSemiringAction G B] [SMulCommClass G A B]

/-- The canonical ring isomorphism `FixedPoints.subring B G ≃+* FixedPoints.subalgebra A B G`. -/
def fixedPointsSubringEquivSubalgebra :
    FixedPoints.subring B G ≃+* FixedPoints.subalgebra A B G :=
  RingEquiv.refl _

@[simp]
theorem coe_fixedPointsSubringEquivSubalgebra_apply (x : FixedPoints.subring B G) :
    ((fixedPointsSubringEquivSubalgebra A B G x : FixedPoints.subalgebra A B G) : B) = x :=
  (rfl)

@[simp]
theorem coe_fixedPointsSubringEquivSubalgebra_symm_apply
    (x : FixedPoints.subalgebra A B G) :
    (((fixedPointsSubringEquivSubalgebra A B G).symm x : FixedPoints.subring B G) : B) = x :=
  (rfl)

end FixedPointsEquiv

end TauCeti

namespace Subgroup

/-- The quotient by a normal subgroup acts on its fixed subring, including for noncommutative
rings. This construction is made available explicitly, since Mathlib already provides an
instance when the ring is commutative. The definition is exposed since its underlying actions
are the existing additive and multiplicative quotient actions on the same fixed-point carrier. -/
@[expose, instance_reducible]
def fixedPointsSubringQuotientAction {G A : Type*} [Group G] [Ring A]
    [MulSemiringAction G A] (H : Subgroup G) [H.Normal] :
    MulSemiringAction (G ⧸ H) (FixedPoints.subring A H) where
  __ := (inferInstance : DistribMulAction (G ⧸ H) (FixedPoints.addSubgroup H A))
  __ := (inferInstance : MulDistribMulAction (G ⧸ H) (FixedPoints.submonoid H A))

/-- The additive action underlying the fixed-subring quotient action is the existing action
on the fixed-point additive subgroup. -/
theorem fixedPointsSubringQuotientAction_toDistribMulAction {G A : Type*} [Group G] [Ring A]
    [MulSemiringAction G A] (H : Subgroup G) [H.Normal] :
    (H.fixedPointsSubringQuotientAction (A := A)).toDistribMulAction =
      (inferInstance : DistribMulAction (G ⧸ H) (FixedPoints.addSubgroup H A)) := (rfl)

attribute [local instance] fixedPointsSubringQuotientAction in
/-- A quotient representative acts on the fixed subring by its original action on the ring. -/
@[simp]
theorem coe_fixedPointsSubring_mk_smul {G A : Type*} [Group G] [Ring A]
    [MulSemiringAction G A] (H : Subgroup G) [H.Normal] (g : G) (x : FixedPoints.subring A H) :
    (((g : G ⧸ H) • x : FixedPoints.subring A H) : A) = g • (x : A) := (rfl)

attribute [local instance] fixedPointsSubringQuotientAction in
/-- The additive equivalence between the fixed-point additive subgroup and subring commutes
with the quotient action. -/
theorem fixedPointsAddSubgroupEquivSubring_smul {G A : Type*} [Group G] [Ring A]
    [MulSemiringAction G A] (H : Subgroup G) [H.Normal] (q : G ⧸ H)
    (x : FixedPoints.addSubgroup H A) :
    TauCeti.fixedPointsAddSubgroupEquivSubring A H (q • x) =
      q • TauCeti.fixedPointsAddSubgroupEquivSubring A H x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  apply Subtype.ext
  rw [TauCeti.coe_fixedPointsAddSubgroupEquivSubring_apply, coe_fixedPointsSubring_mk_smul,
    TauCeti.coe_fixedPointsAddSubgroupEquivSubring_apply]
  exact H.fixedPoints_subtype_mk'_smul g x

end Subgroup

namespace TauCeti

/-- The trivial subgroup fixes every element, so its fixed subring is everything. -/
@[simp]
theorem fixedPoints_subring_bot (B G : Type*) [Ring B] [Group G] [MulSemiringAction G B] :
    FixedPoints.subring B (⊥ : Subgroup G) = ⊤ := by
  ext
  simp

/-- Inclusion `FixedPoints.subring B G →+* B` reflects and preserves units. -/
@[simp]
theorem isUnit_coe_fixedPoints_subring_iff {B G : Type*} [Ring B] [Monoid G]
    [MulSemiringAction G B] {x : FixedPoints.subring B G} : IsUnit (x : B) ↔ IsUnit x :=
  let e := (fixedPointsSubmonoidEquivSubsemiring B G).trans
    (fixedPointsSubsemiringEquivSubring B G).toMulEquiv
  (isUnit_coe_fixedPoints_submonoid_iff (x := e.symm x)).trans (MulEquiv.isUnit_map e.symm)

/-- Inclusion `FixedPoints.subalgebra A B G →ₐ[A] B` reflects and preserves units. -/
@[simp]
theorem isUnit_coe_fixedPoints_subalgebra_iff {A B G : Type*} [CommSemiring A] [Semiring B]
    [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    {x : FixedPoints.subalgebra A B G} : IsUnit (x : B) ↔ IsUnit x :=
  let e := (fixedPointsSubmonoidEquivSubsemiring B G).trans
    (fixedPointsSubsemiringEquivSubalgebra A B G).toMulEquiv
  (isUnit_coe_fixedPoints_submonoid_iff (x := e.symm x)).trans (MulEquiv.isUnit_map e.symm)

section FixedPointsDvd

variable {B G : Type*} [Monoid G]

/-- Divisibility by a left regular element of `FixedPoints.subsemiring B G` may be tested in `B`. -/
theorem coe_dvd_coe_fixedPoints_subsemiring_iff_of_isLeftRegular [Semiring B]
    [MulSemiringAction G B] {x y : FixedPoints.subsemiring B G} (hx : IsLeftRegular (x : B)) :
    (x : B) ∣ (y : B) ↔ x ∣ y := by
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨⟨q, fun g ↦ hx ?_⟩, Subtype.ext hq⟩,
    (FixedPoints.subsemiring B G).subtype.map_dvd⟩
  calc (x : B) * (g • q) = g • ((x : B) * q) := by rw [smul_mul', x.property g]
    _ = (x : B) * q := by rw [← hq, y.property g]

/-- Divisibility by a left regular element of `FixedPoints.subring B G` may be tested in `B`. -/
theorem coe_dvd_coe_fixedPoints_subring_iff_of_isLeftRegular [Ring B] [MulSemiringAction G B]
    {x y : FixedPoints.subring B G} (hx : IsLeftRegular (x : B)) : (x : B) ∣ (y : B) ↔ x ∣ y :=
  let e := fixedPointsSubsemiringEquivSubring B G
  (coe_dvd_coe_fixedPoints_subsemiring_iff_of_isLeftRegular (x := e.symm x) (y := e.symm y)
    hx).trans (map_dvd_iff e.symm.toMulEquiv)

/-- Divisibility by a left regular element of `FixedPoints.subalgebra A B G` may be tested in
`B`. -/
theorem coe_dvd_coe_fixedPoints_subalgebra_iff_of_isLeftRegular {A : Type*} [CommSemiring A]
    [Semiring B] [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B]
    {x y : FixedPoints.subalgebra A B G} (hx : IsLeftRegular (x : B)) : (x : B) ∣ (y : B) ↔ x ∣ y :=
  let e := fixedPointsSubsemiringEquivSubalgebra A B G
  (coe_dvd_coe_fixedPoints_subsemiring_iff_of_isLeftRegular (x := e.symm x) (y := e.symm y)
    hx).trans (map_dvd_iff e.symm.toMulEquiv)

/-- Inclusion `FixedPoints.subsemiring B G →+* B` under left-cancellative multiplication reflects
and preserves divisibility. -/
@[simp]
theorem coe_dvd_coe_fixedPoints_subsemiring_iff [Semiring B] [IsLeftCancelMulZero B]
    [MulSemiringAction G B] {x y : FixedPoints.subsemiring B G} : (x : B) ∣ (y : B) ↔ x ∣ y := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨0, Subtype.ext (by simpa using hq)⟩,
      (FixedPoints.subsemiring B G).subtype.map_dvd⟩
  · exact coe_dvd_coe_fixedPoints_subsemiring_iff_of_isLeftRegular
      (mul_right_injective₀ (Subtype.coe_ne_coe.2 hx))

/-- Inclusion `FixedPoints.subring B G →+* B` under left-cancellative multiplication reflects and
preserves divisibility. -/
@[simp]
theorem coe_dvd_coe_fixedPoints_subring_iff [Ring B] [IsLeftCancelMulZero B]
    [MulSemiringAction G B] {x y : FixedPoints.subring B G} : (x : B) ∣ (y : B) ↔ x ∣ y :=
  let e := fixedPointsSubsemiringEquivSubring B G
  (coe_dvd_coe_fixedPoints_subsemiring_iff (x := e.symm x) (y := e.symm y)).trans
    (map_dvd_iff e.symm.toMulEquiv)

/-- Inclusion `FixedPoints.subalgebra A B G →ₐ[A] B` under left-cancellative multiplication reflects
and preserves divisibility. -/
@[simp]
theorem coe_dvd_coe_fixedPoints_subalgebra_iff {A : Type*} [CommSemiring A] [Semiring B]
    [Algebra A B] [IsLeftCancelMulZero B] [MulSemiringAction G B] [SMulCommClass G A B]
    {x y : FixedPoints.subalgebra A B G} : (x : B) ∣ (y : B) ↔ x ∣ y :=
  let e := fixedPointsSubsemiringEquivSubalgebra A B G
  (coe_dvd_coe_fixedPoints_subsemiring_iff (x := e.symm x) (y := e.symm y)).trans
    (map_dvd_iff e.symm.toMulEquiv)

end FixedPointsDvd

section FixedPointsTower

/-- Elements fixed by `G` are fixed by any submonoid-like subobject `H` of `G`. -/
theorem fixedPoints_subalgebra_le {A B G S : Type*} [CommSemiring A] [Semiring B] [Algebra A B]
    [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B] [SetLike S G] [SubmonoidClass S G]
    (H : S) : FixedPoints.subalgebra A B G ≤ FixedPoints.subalgebra A B H :=
  fun _ hx h ↦ hx (h : G)

/-- The `FixedPoints.subalgebra A B G`-algebra structure on `FixedPoints.subalgebra A B H` given
by inclusion. -/
@[instance_reducible]
def fixedPointsSubalgebraAlgebra (A B : Type*) {G S : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    [SetLike S G] [SubmonoidClass S G] (H : S) :
    Algebra (FixedPoints.subalgebra A B G) (FixedPoints.subalgebra A B H) :=
  (Subalgebra.inclusion (fixedPoints_subalgebra_le H)).toAlgebra

/-- The algebra map `FixedPoints.subalgebra A B G →ₐ[A] FixedPoints.subalgebra A B H` acts as the
identity on underlying elements of `B`. -/
@[simp]
theorem coe_algebraMap_fixedPoints_subalgebra {A B G S : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    [SetLike S G] [SubmonoidClass S G] (H : S) (x : FixedPoints.subalgebra A B G) :
    letI := fixedPointsSubalgebraAlgebra A B H
    ((algebraMap (FixedPoints.subalgebra A B G) (FixedPoints.subalgebra A B H) x :
      FixedPoints.subalgebra A B H) : B) = x :=
  (rfl)

/-- Scalar tower `B^G → B^H → B` for `H ≤ G`. -/
theorem isScalarTower_fixedPoints_subalgebra (A B : Type*) {G S : Type*} [CommSemiring A]
    [CommSemiring B] [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    [SetLike S G] [SubmonoidClass S G] (H : S) :
    letI := fixedPointsSubalgebraAlgebra A B H
    IsScalarTower (FixedPoints.subalgebra A B G) (FixedPoints.subalgebra A B H) B :=
  let _ := fixedPointsSubalgebraAlgebra A B H
  Subalgebra.inclusion.isScalarTower_right (fixedPoints_subalgebra_le H) B

/-- Inclusion `B^G → B^H` is faithful. -/
theorem faithfulSMul_fixedPoints_subalgebra (A B : Type*) {G S : Type*} [CommSemiring A]
    [CommSemiring B] [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    [SetLike S G] [SubmonoidClass S G] (H : S) :
    letI := fixedPointsSubalgebraAlgebra A B H
    FaithfulSMul (FixedPoints.subalgebra A B G) (FixedPoints.subalgebra A B H) :=
  let _ := fixedPointsSubalgebraAlgebra A B H
  Subalgebra.inclusion.faithfulSMul (fixedPoints_subalgebra_le H)

end FixedPointsTower

/-- Let `L` be a division semiring containing the commutative semiring `B`, with an action of `G`
compatible with the action on `B`, for instance a fraction field of `B`. The fraction `b / c` is
invariant exactly when `(g • b) * c = b * (g • c)` for all `g`. -/
theorem algebraMap_div_algebraMap_mem_fixedPoints_iff {G B : Type*} [Monoid G] [CommSemiring B]
    [SMul G B] (L : Type*) [DivisionSemiring L] [Algebra B L] [FaithfulSMul B L]
    [MulSemiringAction G L] [SMulDistribClass G B L] (b c : B) :
    algebraMap B L b / algebraMap B L c ∈ MulAction.fixedPoints G L ↔
      ∀ g : G, (g • b) * c = b * (g • c) := by
  let _ := mulSemiringActionOfSmulDistribClass B L G
  obtain rfl | hc := eq_or_ne c 0
  · simp
  have hc' : algebraMap B L c ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective B L)).2 hc
  refine forall_congr' fun g ↦ ?_
  have hgc := (map_ne_zero (MulSemiringAction.toRingHom G L g)).2 hc'
  have hdiv := map_div₀ (MulSemiringAction.toRingHom G L g) (algebraMap B L b) (algebraMap B L c)
  simp only [MulSemiringAction.toRingHom_apply] at hgc hdiv
  have hcomm : Commute (g • algebraMap B L c) (algebraMap B L c) := by
    rw [← algebraMap.smul']
    exact Algebra.commutes _ _
  rw [hdiv, hcomm.div_eq_div_iff hgc hc', ← algebraMap.smul', ← algebraMap.smul', ← map_mul,
    ← map_mul, (FaithfulSMul.algebraMap_injective B L).eq_iff]

end TauCeti
