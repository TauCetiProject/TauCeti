/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GroupLaw
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion

/-!
# Cyclic subgroups of order one

Over any base scheme, the unique cyclic subgroup of order one is the zero section.
Consequently the moduli problem of a cyclic subgroup of order one is the trivial moduli problem.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData}

/-- The zero section is the unique cyclic subgroup scheme of order one. -/
theorem isCyclicSubgroup_one_iff : E.IsCyclicSubgroup I 1 ↔ I = E.zero.ker := by
  have eq_zero {J : E.carrier.IdealSheafData} (h : E.IsCyclicSubgroup J 1) : J = E.zero.ker := by
    apply le_antisymm
    · simpa only [one_left] using
        ((GroupScheme.exists_grpObj_isMonHom_iff_le (G := Over.mk E.structureMap) J).mp
          h.exists_grpObj_isMonHom).1
    · have hf : J.subschemeι = (J.subschemeι ≫ E.structureMap) ≫ E.zero := by
        simpa using h.subschemeι_comp_mulBy
      simpa only [← hf, Scheme.IdealSheafData.ker_subschemeι] using
        (J.subschemeι ≫ E.structureMap).le_ker_comp E.zero
  refine ⟨eq_zero, ?_⟩
  rintro rfl
  have h := ((isOfExactOrder_one_iff (E := E) (P := 1)).mpr rfl).isCyclicSubgroup_multiplesDivisor
  rwa [eq_zero h] at h

end EllipticCurveGeom

namespace ModuliProblem

variable {B : Scheme.{u}}

/-- An elliptic curve over a base scheme has exactly one level-one cyclic subgroup. -/
noncomputable instance (X : (EllObj B)ᵒᵖ) : Unique ((gammaZero B 1).obj X) where
  default := (gammaZeroEquiv X.unop).symm ⟨_, EllipticCurveGeom.isCyclicSubgroup_one_iff.mpr rfl⟩
  uniq α := (gammaZeroEquiv X.unop).injective <| Subtype.ext <| by
    simpa using EllipticCurveGeom.isCyclicSubgroup_one_iff.mp (gammaZeroEquiv X.unop α).property

/-- The moduli problem of a cyclic subgroup of order one is the trivial moduli problem. -/
noncomputable def gammaZeroOneIso (B : Scheme.{u}) : gammaZero B 1 ≅ 𝟙_ (ModuliProblem B) :=
  isoTensorUnitOfUnique _

end ModuliProblem

end TauCeti.AlgebraicGeometry
