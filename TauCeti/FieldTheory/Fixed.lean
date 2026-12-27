/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Fixed
public import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.Algebra.Algebra.SMulDistribClass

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

* `TauCeti.FixedPoints.smulCommClass_subfield_of_smulDistribClass`: a semilinear action of a monoid
  is linear over the fixed field.
* `Subgroup.smulDistribClass_quotient_fixedPoints`: for `H` normal, the action of `G ⧸ H` on the
  fixed vectors of `H` is semilinear over the fixed field of `H`.
-/

public section

namespace TauCeti

/-- A semilinear action of a monoid `M` on an `L`-vector space is linear over the field of the
elements of `L` that `M` fixes. -/
instance FixedPoints.smulCommClass_subfield_of_smulDistribClass {M L D : Type*} [Monoid M]
    [Field L] [MulSemiringAction M L] [MulAction L D] [SMul M D] [SMulDistribClass M L D] :
    SMulCommClass M (FixedPoints.subfield M L) D :=
  MulSemiringAction.smulCommClass_of_smulDistribClass _ L M D

end TauCeti

namespace Subgroup

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (H : Subgroup G) [H.Normal]

/-- The quotient by a normal subgroup `H` acts on the fixed field of `H` by automorphisms. -/
instance fixedPointsSubfieldQuotientAction :
    MulSemiringAction (G ⧸ H) (FixedPoints.subfield H L) where
  __ := (inferInstance : DistribMulAction (G ⧸ H) (FixedPoints.addSubmonoid H L))
  __ := (inferInstance : MulDistribMulAction (G ⧸ H) (FixedPoints.submonoid H L))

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
