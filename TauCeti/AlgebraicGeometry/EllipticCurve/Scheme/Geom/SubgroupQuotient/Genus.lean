/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.EllipticCurve
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Genus

/-!
# Genus of the fibres of a subgroup quotient

After base change to a field the quotient has a pointed Weierstrass atlas, hence genus one.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

/-- Every field-valued fibre of a subgroup quotient has genus one. This also applies when
the projection to the quotient is inseparable. -/
theorem finrank_cohomology_one_trivial_eq_one_of_isPullback {S : Scheme.{u}}
    {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I)
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    {g : Y ⟶ Q.carrier} {t : Spec (.of k) ⟶ S}
    (H : IsPullback g (Y ↘ Spec (.of k)) Q.structureMap t) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1 := by
  have h₀ : (E.baseChange t).zero ≫ (E.baseChangeIso t).hom ≫ pullback.fst _ _ =
      t ≫ E.zero := by simp
  let B := Q.baseChange (E.isPullback_baseChange t) h₀
  let e := Q.baseChangeIso (E.isPullback_baseChange t) h₀ B ≪≫ H.isoPullback.symm
  let : B.carrier.Over (Spec (.of k)) := ⟨B.structureMap⟩
  have : e.hom.IsOver (Spec (.of k)) := ⟨by
    -- The chosen structure map on B.carrier is B.structureMap.
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, H.isoPullback_inv_snd,
      baseChangeIso_hom_snd]
    rfl⟩
  rw [← e.hom.finrank_cohomology_trivial_of_isIso k 1]
  let C := B.toEllipticCurveGeom B.nonempty_pointedWeierstrassAtlas_of_field
  have hg : letI : C.carrier.Over (Spec (.of k)) := ⟨C.structureMap⟩
      Module.finrank k (Cohomology (InvertibleSheaf.trivial C.carrier).obj 1) = 1 := by
    simpa only [Scheme.genus_def] using C.genus_eq_one
  -- By definition of toEllipticCurveGeom, C.carrier = B.carrier with the same structure map.
  exact hg

/-- At every point of the base, the first cohomology of the structure sheaf on the fibre
of a subgroup quotient has dimension one over the residue field. -/
@[simp↓]
theorem fiberCohomologyFinrank_one_trivial_eq_one {S : Scheme.{u}}
    {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} (Q : E.SubgroupQuotient I) (p : S) :
    fiberCohomologyFinrank (InvertibleSheaf.trivial Q.carrier).obj Q.structureMap 1 p = 1 := by
  let K := S.residueField p
  let := Q.structureMap.fiberOverSpecResidueField p
  refine (fiberCohomologyFinrank_def (InvertibleSheaf.trivial Q.carrier).obj
    Q.structureMap 1 p).trans ?_
  refine (finrank_cohomology_congr K
    (InvertibleSheaf.pullbackTrivialObjIso (Q.structureMap.fiberι p)) 1).trans ?_
  exact Q.finrank_cohomology_one_trivial_eq_one_of_isPullback (k := K)
    (Y := Q.structureMap.fiber p)
    (IsPullback.of_hasPullback Q.structureMap (S.fromSpecResidueField p))

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
