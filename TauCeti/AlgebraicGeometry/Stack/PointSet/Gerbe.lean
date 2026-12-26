/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Gerbe.Over
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
import TauCeti.AlgebraicGeometry.Sites.Fppf.Points
import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj

/-!
# Gerbes are homeomorphisms on points

A morphism `p : X ⟶ Y` of stacks in groupoids which makes `X` a gerbe over `Y` induces a
homeomorphism `|X| ≃ₜ |Y|`. Objects and isomorphisms over the spectrum of a field `K` which lift
fppf-locally lift over some extension of `K`, because an fppf covering of `Spec K` has a point; this
gives bijectivity. Openness holds because fppf coverings are open maps.

In particular the classifying stack of a sheaf of groups, and any other gerbe over a scheme `S`, has
the same points as `S`.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsGerbeOver.pointSetMap_bijective`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsGerbeOver.isHomeomorph_pointSetMap`: a gerbe
  is a homeomorphism on points.

## References

* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Bicategory Opposite Topology
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry StackInGroupoids SchPseudofunctor

universe u

namespace StackInGroupoids.Hom.IsGerbeOver

variable {X Y : StackInGroupoids.{u}} {p : X.Hom Y}

/-- A gerbe is bijective on points. -/
theorem pointSetMap_bijective (hp : p.IsGerbeOver) : Function.Bijective (pointSetMap p) := by
  have := hp
  refine ⟨fun q q' h ↦ ?_, pointSetMap_surjective_of_isLocallyEssSurj
    Scheme.fppfTopology_le_fpqcTopology p⟩
  induction q using pointSetInductionOn with | _ x =>
  induction q' using pointSetInductionOn with | _ x' =>
  rw [pointSetMap_toPoint, pointSetMap_toPoint, FieldValuedObject.toPoint_eq_iff,
    FieldValuedObject.related_iff] at h
  obtain ⟨Ω, _, i, j, ⟨e⟩⟩ := h
  -- The images of `x` and `x'` are isomorphic over `Spec Ω`, and the isomorphism lifts over an
  -- extension `L` of `Ω`.
  obtain ⟨R, hR, h⟩ := hp.exists_covering_liftIso
    (p.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc x.obj ≪≫ e ≪≫
      (p.naturalityObjIso (Spec.map (CommRingCat.ofHom j)).op.toLoc x'.obj).symm)
  obtain ⟨L, _, k, hk⟩ := Scheme.exists_field_of_mem_fpqcTopology
    (Scheme.fppfTopology_le_fpqcTopology _ hR)
  obtain ⟨a, -⟩ := h _ hk
  have hx := FieldValuedObject.toPoint_restrict (X := X.toSchPseudofunctor) ⟨Ω, x.restrict i⟩ k
  have hx' := FieldValuedObject.toPoint_restrict (X := X.toSchPseudofunctor) ⟨Ω, x'.restrict j⟩ k
  rw [← x.toPoint_restrict i, ← x'.toPoint_restrict j, ← hx, ← hx']
  exact FieldValuedObject.toPoint_eq_of_iso a

/-- A gerbe is open on points. -/
theorem isOpenMap_pointSetMap (hp : p.IsGerbeOver) : IsOpenMap (pointSetMap p) := by
  have := hp
  refine fun S hS ↦ isOpen_pointSet_iff.2 fun T y ↦ isOpen_iff_forall_mem_open.2 fun t ht ↦ ?_
  -- Over some open `g : V ⟶ T` with `t` in its image, `y` lifts to an object `x` of `X`.
  obtain ⟨R, hR, h⟩ := hp.exists_covering_lift ((yonedaEquiv T Y).functor.obj y)
  obtain ⟨V, g, hg, hgR, v, rfl⟩ := Scheme.exists_isOpenMap_mem_range_of_mem_fppfTopology hR t
  obtain ⟨x, ⟨e⟩⟩ := h g hgR
  have key (w : V) : pointSetMap p (pointSetOfObj x w) = pointSetOfHom y (g w) := by
    rw [pointSetMap_pointSetOfObj, pointSetOfObj_eq_of_iso e, pointSetOfObj_map_obj,
      pointSetOfObj_def]
    exact congrFun (pointSetOfHom_eq_of_iso ((yonedaEquiv T Y).unitIso.app y).symm) (g w)
  refine ⟨g '' (pointSetOfObj x ⁻¹' S), ?_, hg _ (hS.preimage ?_), v, ?_, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hw, key w⟩
  · rw [pointSetOfObj_def]
    exact continuous_pointSetOfHom _
  · obtain ⟨q, hq, hqv⟩ := ht
    rw [Set.mem_preimage]
    rwa [← hp.pointSetMap_bijective.injective (hqv.trans (key v).symm)]

/-- **A gerbe is a homeomorphism on points.** -/
theorem isHomeomorph_pointSetMap (hp : p.IsGerbeOver) : IsHomeomorph (pointSetMap p) :=
  ⟨continuous_pointSetMap p, hp.isOpenMap_pointSetMap, hp.pointSetMap_bijective⟩

end StackInGroupoids.Hom.IsGerbeOver

end TauCeti.AlgebraicGeometry
