/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.RingTheory.Invariant.Basic

/-!
# Semilinear actions and the fixed field of a normal subgroup

Let a group `G` act on a field `L` by automorphisms and semilinearly on an `L`-vector space `D`.
For a subgroup `H` of `G`, the action of `H` on `D` is linear over the fixed field `Lᴴ`. So the
fixed vectors `Dᴴ` are a vector space over `Lᴴ`, by `TauCeti.moduleFixedPointsAddSubgroup`. If `H`
is normal, then `G ⧸ H` acts on `Lᴴ` by automorphisms and semilinearly on `Dᴴ`.

## Main definitions

* `Subgroup.fixedPointsSubfieldQuotientAction`: for `H` normal, the action of `G ⧸ H` on the fixed
  field of `H` by automorphisms. It is the counterpart for `FixedPoints.subfield` of
  `Subgroup.fixedPointsSubringQuotientAction`.

## Main results

* `TauCeti.FixedPoints.isInvariant_subfield`: for a group acting on a field by automorphisms,
  every fixed element comes from the fixed subfield.
* `TauCeti.FixedPoints.isGaloisGroup_subfield`: a faithful action gives a Galois group over
  the fixed subfield, without a finiteness assumption.
* `TauCeti.FixedPoints.smulCommClass_subfield_of_smulDistribClass`: a semilinear action of a monoid
  is linear over the fixed field.
* `Subgroup.smulDistribClass_quotient_fixedPoints`: for `H` normal, the action of `G ⧸ H` on the
  fixed vectors of `H` is semilinear over the fixed field of `H`.
-/

public section

namespace TauCeti

/-- For a group acting on a field, each fixed element comes from the fixed subfield. -/
instance FixedPoints.isInvariant_subfield (G L : Type*) [Group G] [Field L]
    [MulSemiringAction G L] : Algebra.IsInvariant (FixedPoints.subfield G L) L G :=
  -- The copy in `FixedPoints.subfield` sets its carrier to `fixedPoints G L`, the same
  -- subtype as for the fixed subring. Both restrict the operations of `L` and use the
  -- inclusion as algebra map, independently of how the infimum is constructed.
  inferInstanceAs (Algebra.IsInvariant (FixedPoints.subring L G) L G)

/-- The actions of `M` and its fixed field on `D` commute if the scalar action is semilinear. -/
instance FixedPoints.smulCommClass_subfield_of_smulDistribClass {M L D : Type*} [Monoid M]
    [Field L] [MulSemiringAction M L] [SMul L D] [SMul M D] [SMulDistribClass M L D] :
    SMulCommClass M (FixedPoints.subfield M L) D where
  smul_comm g a x := by
    simp only [Subfield.smul_def, smul_distrib_smul, a.property g]

/-- A group acting faithfully on a field is a Galois group over its fixed subfield.
Neither the group nor its orbits need to be finite. -/
theorem FixedPoints.isGaloisGroup_subfield (G L : Type*) [Group G] [Field L]
    [MulSemiringAction G L] [FaithfulSMul G L] :
    IsGaloisGroup G (FixedPoints.subfield G L) L :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end TauCeti

namespace Subgroup

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (H : Subgroup G) [H.Normal]

/-- The quotient by a normal subgroup `H` acts on the fixed field of `H` by automorphisms. -/
instance fixedPointsSubfieldQuotientAction :
    MulSemiringAction (G ⧸ H) (FixedPoints.subfield H L) :=
  inferInstanceAs (MulSemiringAction (G ⧸ H) (FixedPoints.subring L H))

/-- The class of `g` acts on the fixed field of `H` as `g` acts on the ambient field. -/
@[simp]
theorem coe_fixedPointsSubfield_mk_smul (g : G) (a : FixedPoints.subfield H L) :
    (((g : G ⧸ H) • a : FixedPoints.subfield H L) : L) = g • (a : L) :=
  (rfl)

/-- If `G` acts semilinearly on `D` and `H` is a normal subgroup, then the action of `G ⧸ H` on the
fixed vectors of `H` is semilinear over the fixed field of `H`. -/
instance smulDistribClass_quotient_fixedPoints {D : Type*} [AddCommGroup D] [Module L D]
    [DistribMulAction G D] [SMulDistribClass G L D] :
    SMulDistribClass (G ⧸ H) (FixedPoints.subfield H L) (FixedPoints.addSubgroup H D) where
  smul_distrib_smul q a x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (by simp [Subfield.smul_def, smul_distrib_smul])

end Subgroup
