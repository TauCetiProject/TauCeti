/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
public import TauCeti.AlgebraicGeometry.GroupScheme.Reduced
public import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Reduction of an affine group scheme

Over a perfect field, the spectrum of the quotient by `TauCeti.HopfIdeal.reduction` is
canonically isomorphic over the ambient group to `TauCeti.GroupScheme.reduced`. Both
inclusions are thickenings with reduced source, hence have the same ideal sheaf.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat

universe u

/-- The inclusion of the subgroup cut out by a Hopf ideal is a thickening precisely when
that ideal consists of nilpotents. -/
theorem isThickening_quotientSpecι_iff {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) :
    IsThickening (quotientSpecι H I).hom.hom.left ↔ I.toIdeal ≤ nilradical H := by
  rw [quotientSpecι_hom_hom]
  exact (IsThickening.SpecMap_iff (CommRingCat.ofHom (mkQuotient H I).hom.toAlgHom.toRingHom)
    (mkQuotient_surjective H I)).trans (by rw [CommRingCat.hom_ofHom, mkQuotient_ker])

/-- A reduced quotient coordinate algebra represents a reduced scheme. -/
instance isReduced_quotientSpec {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) (I : HopfIdeal R H) [IsReduced (quotient H I)] :
    IsReduced (quotientSpec H I).X.left := by
  rw [hopfSpec_obj_X_left]
  infer_instance

variable {k : Type u} [Field k] [PerfectField k] (H : _root_.CommHopfAlgCat.{u} k)

/-- The spectrum of the reduced coordinate Hopf algebra is the canonical reduced subgroup. -/
noncomputable def reductionSpecIso :
    quotientSpec H (HopfIdeal.reduction k H) ≅
      GroupScheme.reduced ((hopfSpec (CommRingCat.of k)).obj (Opposite.op H)) := by
  let i := quotientSpecι H (HopfIdeal.reduction k H)
  haveI : IsThickening i.hom.hom.left :=
    (isThickening_quotientSpecι_iff H _).mpr (HopfIdeal.reduction_toIdeal k H).le
  haveI : IsIso (GroupScheme.reducedLift i) := by
    apply (isIso_iff_of_reflects_iso _
      (Grp.forget₂Mon _ ⋙ Mon.forget _ ⋙ Over.forget (Spec (.of k)))).mp
    rw [Functor.comp_map, Functor.comp_map, Over.forget_map, Mon.forget_map,
      Grp.forget₂Mon_map_hom]
    apply IsClosedImmersion.isIso_of_ker_eq i.hom.hom.left
      (GroupScheme.reducedι _).hom.hom.left
    · exact congrArg (fun f ↦ f.hom.hom.left) (GroupScheme.reducedLift_reducedι i)
    · exact le_antisymm (IsThickening.ker_le_ker _ _) (IsThickening.ker_le_ker _ _)
  exact asIso (GroupScheme.reducedLift i)

/-- The comparison identifies the two inclusions into the original group scheme. -/
-- Rewrite before `Functor.comp_obj` expands the `hopfSpec` argument of `reducedι`.
@[reassoc (attr := simp↓)]
theorem reductionSpecIso_hom_reducedι :
    (reductionSpecIso H).hom ≫ GroupScheme.reducedι _ =
      quotientSpecι H (HopfIdeal.reduction k H) := by
  exact GroupScheme.reducedLift_reducedι (quotientSpecι H (HopfIdeal.reduction k H))

end CommHopfAlgCat
