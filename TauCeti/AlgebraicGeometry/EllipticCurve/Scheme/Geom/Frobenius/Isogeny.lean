/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.CommGrp
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Isogeny
public import TauCeti.AlgebraicGeometry.Frobenius.Smooth
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.GroupScheme.Verschiebung
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# Frobenius and Verschiebung for elliptic curves over a scheme

Over any scheme of characteristic `p`, relative Frobenius is an isogeny of degree `p`
from an elliptic curve to its Frobenius twist. Verschiebung is the homomorphism in the other
direction whose composite with it is multiplication by `p`; both composites are multiplication by
`p`, on their respective source curves. Both maps are those of the commutative group scheme of the
curve (`Scheme.relativeFrobeniusCommGrpHom`, `CommGrp.verschiebung`), transported to the
canonical elliptic base change.
These are scheme-theoretic identities, including over nonreduced bases.

The target of Frobenius is the canonical elliptic base change, rather than just the
pullback of an abstract group object. No perfectness assumption on the base is made.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.8.
* The Stacks Project, Tag 0CC6, for the rank of relative Frobenius of a smooth morphism.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
  (hS : (p : Γ(S, ⊤)) = 0)

/-- Relative Frobenius, as a homomorphism to the canonical Frobenius-twisted elliptic curve. -/
noncomputable def relativeFrobenius :
    E.toCommGrp ⟶ (E.baseChange (S.frobenius p hS)).toCommGrp :=
  S.relativeFrobeniusCommGrpHom p hS E.toCommGrp ≫
    (E.baseChangeCommGrpIso (S.frobenius p hS)).inv

/-- Relative Frobenius is the relative Frobenius of the commutative group scheme of `E`, followed by
the comparison of its Frobenius twist with the canonical elliptic base change. -/
theorem relativeFrobenius_eq_relativeFrobeniusCommGrpHom_comp :
    E.relativeFrobenius p hS = S.relativeFrobeniusCommGrpHom p hS E.toCommGrp ≫
      (E.baseChangeCommGrpIso (S.frobenius p hS)).inv :=
  (rfl)

/-- The underlying map of relative Frobenius is the usual relative Frobenius followed by the
comparison with the canonical elliptic base change. -/
theorem relativeFrobenius_left :
    (E.relativeFrobenius p hS).hom.hom.hom.left =
      E.structureMap.relativeFrobenius p hS ≫ (E.baseChangeIso (S.frobenius p hS)).inv := by
  -- The forgetful maps of the group-object categories project out the composite.
  simp [relativeFrobenius]
  rfl

/-- The elliptic relative Frobenius agrees with the scheme relative Frobenius through the
canonical base-change comparison. -/
@[reassoc (attr := simp)]
theorem relativeFrobenius_left_baseChangeIso_hom :
    (E.relativeFrobenius p hS).hom.hom.hom.left ≫
        (E.baseChangeIso (S.frobenius p hS)).hom =
      E.structureMap.relativeFrobenius p hS := by
  simp [relativeFrobenius_left]

/-- Relative Frobenius of an elliptic curve is a finite flat surjective homomorphism. -/
instance isIsogeny_relativeFrobenius : IsIsogeny (E.relativeFrobenius p hS) := by
  have : Smooth E.structureMap := SmoothOfRelativeDimension.smooth 1 _
  apply (isIsogeny_iff _).mpr
  rw [relativeFrobenius_left]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Relative Frobenius has rank `p` everywhere, not rank one, even though it is a universal
homeomorphism. -/
@[simp]
theorem finrank_relativeFrobenius (x : (E.baseChange (S.frobenius p hS)).carrier) :
    (E.relativeFrobenius p hS).hom.hom.hom.left.finrank x = p := by
  have h := Scheme.Hom.finrank_comp_right_of_isIso
    (E.relativeFrobenius p hS).hom.hom.hom.left (E.baseChangeIso (S.frobenius p hS)).hom x
  rw [relativeFrobenius_left_baseChangeIso_hom,
    Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension _ hS 1] at h
  simpa using h.symm

/-- Relative Frobenius is an isogeny of constant degree `p` over an arbitrary base. -/
theorem isogenyOfDegree_relativeFrobenius :
    GroupScheme.IsogenyOfDegree (E.relativeFrobenius p hS).hom p := by
  have : SmoothOfRelativeDimension 1 E.toCommGrp.X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 E.structureMap)
  rw [relativeFrobenius_eq_relativeFrobeniusCommGrpHom_comp, CommGrp.comp_hom]
  simpa using (E.toCommGrp.isogenyOfDegree_relativeFrobeniusCommGrpHom p hS 1).comp
    GroupScheme.isogenyOfDegree_one_of_isIso

/-- Verschiebung, as a homomorphism from the canonical Frobenius-twisted elliptic curve back to the
original elliptic curve. -/
noncomputable def verschiebung :
    (E.baseChange (S.frobenius p hS)).toCommGrp ⟶ E.toCommGrp :=
  (E.baseChangeCommGrpIso (S.frobenius p hS)).hom ≫ E.toCommGrp.verschiebung p hS

/-- Verschiebung is the comparison of the canonical elliptic base change with the Frobenius twist of
the commutative group scheme of `E`, followed by the Verschiebung of that group scheme. -/
theorem verschiebung_def :
    E.verschiebung p hS = (E.baseChangeCommGrpIso (S.frobenius p hS)).hom ≫
      E.toCommGrp.verschiebung p hS :=
  (rfl)

/-- Frobenius followed by Verschiebung is multiplication by `p` on the original curve. -/
@[reassoc]
theorem relativeFrobenius_verschiebung :
    E.relativeFrobenius p hS ≫ E.verschiebung p hS = (p : End E.toCommGrp).asHom := by
  simp [relativeFrobenius, verschiebung, CommGrp.relativeFrobeniusCommGrpHom_comp_verschiebung]

/-- Verschiebung followed by Frobenius is multiplication by `p` on the twisted curve. -/
@[reassoc]
theorem verschiebung_relativeFrobenius :
    E.verschiebung p hS ≫ E.relativeFrobenius p hS =
      (p : End (E.baseChange (S.frobenius p hS)).toCommGrp).asHom := by
  simp [relativeFrobenius, verschiebung,
    CommGrp.verschiebung_comp_relativeFrobeniusCommGrpHom_assoc, End.natCast_asHom_comp]

/-- Verschiebung is the unique homomorphism whose composite after Frobenius is `[p]`. -/
theorem eq_verschiebung (g : (E.baseChange (S.frobenius p hS)).toCommGrp ⟶ E.toCommGrp)
    (hg : E.relativeFrobenius p hS ≫ g = (p : End E.toCommGrp).asHom) :
    g = E.verschiebung p hS := by
  have := GroupScheme.commGrp_epi_of_flat_of_surjective (E.relativeFrobenius p hS)
  rw [← cancel_epi (E.relativeFrobenius p hS), hg, relativeFrobenius_verschiebung]

/-- Verschiebung is the factorisation dual of relative Frobenius. -/
theorem verschiebung_eq_factorisationDual :
    E.verschiebung p hS = GroupScheme.factorisationDual (E.relativeFrobenius p hS)
      (E.isogenyOfDegree_relativeFrobenius p hS) :=
  GroupScheme.eq_factorisationDual _ _ _ (E.relativeFrobenius_verschiebung p hS)

/-- Verschiebung is an isogeny of constant degree `p`. -/
theorem isogenyOfDegree_verschiebung :
    GroupScheme.IsogenyOfDegree (E.verschiebung p hS).hom p := by
  rw [verschiebung_eq_factorisationDual]
  exact isogenyOfDegree_factorisationDual _ (E.isogenyOfDegree_relativeFrobenius p hS)

/-- Verschiebung is finite flat and surjective. -/
instance isIsogeny_verschiebung : IsIsogeny (E.verschiebung p hS) :=
  ⟨(E.isogenyOfDegree_verschiebung p hS).isIsogeny⟩

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
