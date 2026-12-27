/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Lifting proper integral curves along surjections

For a proper surjection onto a proper integral curve, the reduced closure of a closed point of
the generic fibre is a proper integral curve that dominates the target. This lets one test
numerical properties on the source of a proper surjection. More generally, over a field, a proper
surjection onto a scheme lifts each proper integral curve closed in its target to an integral curve
closed in its source that maps onto it
(`AlgebraicGeometry.Scheme.Hom.exists_curve_lift_of_surjective`).

## References

* [Stacks Project, Tag 0B2L](https://stacks.math.columbia.edu/tag/0B2L).
-/

public section

open CategoryTheory Order TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] {X C : Scheme.{u}}
  [X.Over (Spec (.of k))] [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- The source of a proper surjection onto a proper integral curve contains a closed integral
subscheme that is a proper curve over `k` and dominates the target. -/
theorem exists_isCurveOver_subscheme_of_surjective (g : X ⟶ C) [g.IsOver (Spec (.of k))]
    [IsProper g] [Surjective g] :
    ∃ I : X.IdealSheafData, I.subscheme.IsCurveOver k ∧ IsDominant (I.subschemeι ≫ g) := by
  let η := genericPoint C
  have : Nonempty (g.fiber η) := by
    obtain ⟨x, hx⟩ := g.surjective η
    exact ⟨(g.fiberHomeo η).symm ⟨x, hx⟩⟩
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

/-- Over a field `k`, a proper surjection `a : Y' ⟶ Y` onto a scheme containing a proper integral
curve `D` lifts `D`: some integral curve closed in `Y'` maps onto `D`. -/
theorem exists_curve_lift_of_surjective {Y Y' D : Scheme.{u}} [Y.Over (Spec (.of k))]
    (a : Y' ⟶ Y) [IsProper a] [Surjective a] (c : D ⟶ Y) [IsClosedImmersion c] [IsIntegral D]
    [IsProper (c ≫ Y ↘ Spec (.of k))] (hdim : topologicalKrullDim D = 1) :
    ∃ (D' : Scheme.{u}) (i : D' ⟶ Y') (w : D' ⟶ D), IsClosedImmersion i ∧ IsIntegral D' ∧
      topologicalKrullDim D' = 1 ∧ Surjective w ∧ i ≫ a = w ≫ c := by
  let : D.Over (Spec (.of k)) := ⟨c ≫ Y ↘ Spec (.of k)⟩
  have : D.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, ‹_›, hdim⟩
  let : (Limits.pullback a c).Over (Spec (.of k)) := ⟨Limits.pullback.snd a c ≫ D ↘ Spec (.of k)⟩
  have : (Limits.pullback.snd a c).IsOver (Spec (.of k)) := ⟨rfl⟩
  obtain ⟨I, hI, hIdom⟩ := exists_isCurveOver_subscheme_of_surjective (k := k)
    (Limits.pullback.snd a c)
  have : IsDominant (I.subschemeι ≫ Limits.pullback.snd a c) := hIdom
  exact ⟨I.subscheme, I.subschemeι ≫ Limits.pullback.fst a c,
    I.subschemeι ≫ Limits.pullback.snd a c, inferInstance, inferInstance,
    hI.topologicalKrullDim_eq_one, inferInstance, by simp [Limits.pullback.condition]⟩

end AlgebraicGeometry.Scheme.Hom
