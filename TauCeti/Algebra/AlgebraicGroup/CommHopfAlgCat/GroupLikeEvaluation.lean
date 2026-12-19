/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.GroupLike.Lift

/-!
# Group-like evaluation in commutative Hopf algebras

When the group-like elements of a commutative Hopf algebra form a basis over the base ring,
evaluation identifies their group algebra with the original Hopf algebra. This isomorphism
is natural in morphisms between such algebras. Over a domain, `linearIndep_groupLikeVal`
supplies the independence hypothesis for torsion-free algebras.
-/

public section

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R] {H K : CommHopfAlgCat.{max u v} R}
variable (hHl : LinearIndependent R (GroupLike.val (R := R) (A := H)))
variable (hH : Submodule.span R (Set.range (GroupLike.val (R := R) (A := H))) = ⊤)

namespace TauCeti.CommHopfAlgCat

/-- Evaluation identifies the group algebra of a group-like basis with its Hopf algebra. -/
noncomputable def evaluationIso :
    CommHopfAlgCat.of R (MonoidAlgebra R (GroupLike R H)) ≅ H :=
  CommHopfAlgCat.isoMk
    (GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop R H hHl hH)

-- Keep this rewrite explicit so simp can still cancel the isomorphism with its inverse.
/-- The forward map of the evaluation isomorphism is the canonical group-like lift. -/
theorem evaluationIso_hom :
    (evaluationIso hHl hH).hom =
      CommHopfAlgCat.ofHom (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := H)) := by
  simp only [evaluationIso, CommHopfAlgCat.isoMk_hom, BialgEquiv.toBialgHom_eq_ofClass,
    GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop_toBialgHom]

/-- A morphism between Hopf algebras with group-like bases acts on their group algebras
by transporting indices along its map on group-like elements. -/
theorem evaluationIso_naturality
    (hKl : LinearIndependent R (GroupLike.val (R := R) (A := K)))
    (hK : Submodule.span R (Set.range (GroupLike.val (R := R) (A := K))) = ⊤)
    (f : H ⟶ K) :
    (evaluationIso hHl hH).hom ≫ f =
      CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f.hom.mapGroupLike) ≫
        (evaluationIso hKl hK).hom := by
  apply CommHopfAlgCat.hom_ext
  simp only [evaluationIso_hom, CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom,
    BialgHom.comp_liftGroupLikeBialgHom]

end TauCeti.CommHopfAlgCat
