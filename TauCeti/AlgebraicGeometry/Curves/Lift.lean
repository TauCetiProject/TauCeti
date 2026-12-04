/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Lifting proper integral curves along surjections

For a proper surjection onto a proper integral curve, the reduced closure of a closed point of
the generic fibre is a proper integral curve that dominates the target. This lets one test
numerical properties on the source of a proper surjection.

## References

* [Stacks Project, Tag 0B2L](https://stacks.math.columbia.edu/tag/0B2L).
-/

public section

open CategoryTheory Order TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] {X C : Scheme.{u}}
  [X.Over (Spec (.of k))] [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- A proper surjection onto a proper integral curve has a closed integral curve dominating the
target, obtained as the reduced closure of a closed point in the generic fibre. -/
theorem exists_isCurveOver_subscheme_of_surjective (g : X ⟶ C) [g.IsOver (Spec (.of k))]
    [IsProper g] [Surjective g] :
    ∃ I : X.IdealSheafData, I.subscheme.IsCurveOver k ∧ IsDominant (I.subschemeι ≫ g) := by
  let η := genericPoint C
  have : Nonempty (g.fiber η) := by
    obtain ⟨x, hx⟩ := g.surjective η
    exact ⟨(g.fiberHomeo η).symm ⟨x, hx⟩⟩
  have : LocallyOfFiniteType (g.fiberToSpecResidueField η) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd g (C.fromSpecResidueField η)))
  have : JacobsonSpace (g.fiber η) := LocallyOfFiniteType.jacobsonSpace
    (g.fiberToSpecResidueField η)
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := g.fiber η))
    isClosed_univ.isLocallyClosed
  obtain ⟨⟨x, hx⟩, rfl⟩ := (g.fiberHomeo η).symm.surjective z
  have isClosed_asFiber (y : C) (hxy : g x = y)
      (hy : IsClosed ({(g.fiberHomeo y).symm ⟨x, hxy⟩} : Set (g.fiber y))) :
      IsClosed ({g.asFiber x} : Set (g.fiber (g x))) := by
    subst y
    have h : (g.fiberHomeo (g x)).symm ⟨x, rfl⟩ = g.asFiber x :=
      (Homeomorph.symm_apply_eq _).mpr (Subtype.ext (g.fiberι_asFiber x).symm)
    rwa [h] at hy
  have : IsProper (X ↘ Spec (.of k)) := by rw [← comp_over g (Spec (.of k))]; infer_instance
  have hh : height x = height η := by
    rw [TauCeti.AlgebraicGeometry.height_eq_height_add_height_asFiber k g x,
      Scheme.height_of_isClosed (isClosed_asFiber η hx hz), add_zero, hx]
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  have hI : I.subschemeι (genericPoint I.subscheme) = x :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton x
  have hdim : topologicalKrullDim I.subscheme = 1 := by
    rw [← (genericPoint_spec I.subscheme).height_eq_topologicalKrullDim,
      ← I.subschemeι.height_apply_eq_height, hI, hh,
      (genericPoint_spec C).height_eq_topologicalKrullDim,
      Scheme.IsCurveOver.topologicalKrullDim_eq_one k]
  have hproper : IsProper (I.subscheme ↘ Spec (.of k)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp]
    infer_instance
  refine ⟨I, Scheme.isCurveOver_iff.mpr ⟨inferInstance, hproper, hdim⟩, ?_⟩
  exact isDominant_iff_genericPoint_eq.mpr (by rw [Scheme.Hom.comp_apply, hI, hx])

end AlgebraicGeometry.Scheme.Hom
