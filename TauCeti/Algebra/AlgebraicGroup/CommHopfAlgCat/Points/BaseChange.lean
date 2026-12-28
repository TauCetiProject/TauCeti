/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-!
# Base change of group-valued point presheaves

The point presheaf of a base-changed Hopf algebra is the original point presheaf restricted to
algebras over the new base. Its components are the scalar-extension equivalences on points.
-/

public section

open CategoryTheory

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type w} [CommRing R] (H : CommHopfAlgCat.{max u v} R)
  (K : Type u) [CommRing K] [Algebra R K]

/-- The point presheaf of the base-changed group is naturally the original point presheaf
restricted to algebras over the new base. -/
noncomputable def pointsGroupPresheafBaseChangeIso :
    (CommAlgCat.restrictScalars.{max u v} (algebraMap R K)).op.op ⋙
        HopfAlgebra.pointsGroupPresheaf H ≅
      HopfAlgebra.pointsGroupPresheaf (baseChange (K := K) H) :=
  (NatIso.ofComponents
    (fun A ↦ (baseChangePointsMulEquiv (K := K) A.unop.unop H).toGrpIso)
    (fun {A B} f ↦ by
      ext g
      exact baseChangePointsMulEquiv_mapValue H f.unop.unop g)).symm

-- The component equations are used explicitly because simp first normalizes the source
-- and target types of the group homomorphisms.

/-- The point-presheaf comparison extends a restricted point to the new base ring. -/
theorem pointsGroupPresheafBaseChangeIso_hom_app_apply (A : (CommAlgCat.{max u v} K)ᵒᵖᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H)
      (CommAlgCat.restrictScalarsObj (algebraMap R K) A.unop.unop)) :
    (H.pointsGroupPresheafBaseChangeIso K).hom.app A g =
      (baseChangePointsMulEquiv (K := K) A.unop.unop H).symm g :=
  (rfl)

/-- The inverse point-presheaf comparison restricts a point to the original base ring. -/
theorem pointsGroupPresheafBaseChangeIso_inv_app_apply (A : (CommAlgCat.{max u v} K)ᵒᵖᵒᵖ)
    (g : HopfAlgebra.points (R := K) (H := baseChange (K := K) H) A.unop.unop) :
    (H.pointsGroupPresheafBaseChangeIso K).inv.app A g =
      baseChangePointsMulEquiv (K := K) A.unop.unop H g :=
  (rfl)

end CommHopfAlgCat
