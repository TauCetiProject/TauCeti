/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Henselian
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Rank
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent

/-!
# Finiteness over a Henselian local ring from fibre ranks

Over a Henselian local ring, a flat, separated morphism locally of finite type with finite
fibres is finite if its fibre rank is locally constant on the base.

This criterion gives the finiteness step over the henselization before descent.
The clopen finite part containing the closed fibre exhausts every fibre by equality of ranks.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isFinite_of_isLocallyConstant_finrank_fiber_of_henselianLocalRing`
  gives the finiteness criterion over a Henselian local ring.

## References

* Brian Conrad, *Modular curves and rigid-analytic spaces*, Appendix A.1, Lemma A.1.4.
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `A` be a Henselian local ring and `f : X ⟶ Spec A` a flat, separated morphism
locally of finite type with finite fibres. If the fibre rank is locally constant on `Spec A`,
then `f` is finite. The rank of a fibre is the rank of its structure morphism at the unique
point of the residue field spectrum.

This proves the implication to finiteness in Conrad's Lemma A.1.4 over a Henselian local
base. Conrad proves an equivalence for flat morphisms locally of finite presentation.
Here local finite type suffices. -/
theorem isFinite_of_isLocallyConstant_finrank_fiber_of_henselianLocalRing
    {A : CommRingCat.{u}} [HenselianLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec A)
    [Flat f] [IsSeparated f] [LocallyOfFiniteType f]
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
  have hs : IsIso (U.ι.fiberCompMap f s) :=
    (isIso_fiberCompMap_iff _ _ _).mpr (U.range_ι.symm ▸ hclosed)
  have heq : g.finrank s =
      (f.fiberToSpecResidueField s).finrank (closedPoint ((Spec A).residueField s)) := by
    rw [← g.finrank_fiberToSpecResidueField s (closedPoint ((Spec A).residueField s)),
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
      rw [g.finrank_fiberToSpecResidueField y z,
        Subsingleton.elim z (closedPoint ((Spec A).residueField y))]
      have h := specializes_closedPoint y
      exact (g.finrank_eq_of_specializes h).trans
        (h.mem_open (hr {g.finrank s}) heq.symm).symm
    exact (isIso_fiberCompMap_iff U.ι f y).mp hi (Set.mem_singleton (f x))
  exact IsFinite.of_surjective_of_isIntegralHom_comp U.ι f

end AlgebraicGeometry.Scheme.Hom
