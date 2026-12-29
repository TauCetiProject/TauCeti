/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Henselian
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Rank
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Finiteness over a Henselian local ring from fibre ranks

Over a Henselian local ring, let a flat separated morphism locally of finite presentation
have finite fibres. The clopen
finite part contains the closed fibre. Its rank is locally constant, hence constant because
every point specializes to the closed point. If the full fibre ranks are locally constant
as well, each inclusion of fibres is a closed immersion of equal rank, hence an isomorphism.

## References

* Brian Conrad, *Modular curves and rigid-analytic spaces*, Appendix A.1, Lemma A.1.4.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- An open immersion induces an isomorphism on a fibre exactly when its image contains
that fibre. -/
-- The containment condition is a geometric criterion, not a simp normal form for IsIso.
theorem isIso_fiberCompMap_iff {X Y S : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ S) (s : S) :
    IsIso (j.fiberCompMap f s) ↔ f ⁻¹' {s} ⊆ Set.range j := by
  have hOpen : IsOpenImmersion (j.fiberCompMap f s) :=
    MorphismProperty.of_isPullback (j.isPullback_fiberCompMap f s).flip inferInstance
  rw [isIso_iff_isOpenImmersion_and_surjective, and_iff_right hOpen, surjective_iff]
  rw [← Set.range_eq_univ, Scheme.Pullback.range_fst_of_isPullback (j.isPullback_fiberCompMap f s)]
  rw [← f.range_fiberι s, Set.range_subset_iff, Set.eq_univ_iff_forall]
  exact Iff.rfl

/-- The Henselian local case of Conrad's finiteness criterion. The rank of a fibre is the
rank of its structure morphism at the unique point of the residue field spectrum. -/
theorem isFinite_of_isLocallyConstant_fiberFinrank_of_henselianLocalRing
    {A : CommRingCat.{u}} [HenselianLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec A)
    [Flat f] [IsSeparated f] [LocallyOfFinitePresentation f]
    (hf : ∀ y, (f ⁻¹' {y}).Finite)
    (hr : IsLocallyConstant fun y ↦
      (f.fiberToSpecResidueField y).finrank (closedPoint ((Spec A).residueField y))) :
    IsFinite f := by
  let s : Spec A := closedPoint A
  obtain ⟨U, hU, hfin, hclosed⟩ := f.exists_isClopen_isFinite_of_henselianLocalRing (hf s)
  have : IsClosedImmersion U.ι := U.isClosedImmersion_ι_iff.mpr hU.1
  let g := U.ι ≫ f
  have (y : Spec A) : IsFinite (f.fiberToSpecResidueField y) :=
    (f.isFinite_fiberToSpecResidueField_iff_finite_preimage_singleton y).mpr (hf y)
  have rank (y : Spec A) (z : Spec ((Spec A).residueField y)) :
      (g.fiberToSpecResidueField y).finrank z = g.finrank y :=
    (g.finrank_pullback_snd ((Spec A).fromSpecResidueField y) z).trans
      (congrArg g.finrank ((Spec A).fromSpecResidueField_apply y z))
  have hs : IsIso (U.ι.fiberCompMap f s) :=
    (isIso_fiberCompMap_iff _ _ _).mpr (U.range_ι.symm ▸ hclosed)
  have heq : g.finrank s =
      (f.fiberToSpecResidueField s).finrank (closedPoint ((Spec A).residueField s)) := by
    rw [← rank s (closedPoint ((Spec A).residueField s)),
      ← fiberCompMap_fiberToSpecResidueField U.ι f s,
      finrank_comp_left_of_isIso]
  have hsurj : Surjective U.ι := by
    rw [surjective_iff, ← Set.range_eq_univ, Set.eq_univ_iff_forall]
    intro x
    let y := f x
    have hi : IsIso (U.ι.fiberCompMap f y) := by
      apply (isIso_iff_finrank_comp_eq _ (f.fiberToSpecResidueField y)).mpr
      rw [fiberCompMap_fiberToSpecResidueField]
      funext z
      rw [rank y z, Subsingleton.elim z (closedPoint ((Spec A).residueField y))]
      have h := specializes_closedPoint y
      exact (h.mem_open (g.isLocallyConstant_finrank {g.finrank s}) rfl).trans
        (h.mem_open (hr {g.finrank s}) heq.symm).symm
    exact (isIso_fiberCompMap_iff U.ι f y).mp hi (Set.mem_singleton (f x))
  have : IsIso U.ι := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
  simpa using (inferInstance : IsFinite (inv U.ι ≫ U.ι ≫ f))

end AlgebraicGeometry.Scheme.Hom
