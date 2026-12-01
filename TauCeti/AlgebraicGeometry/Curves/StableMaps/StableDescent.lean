/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.FieldExtension
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed

/-!
# Descent of stability along surjective base change

Let `F : C ⟶ V` be a prestable map to a target `q : V ⟶ S` that is locally of finite type.
Stability of `F` (`TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap`) is a condition on the
geometric fibres of `F`, so it is stable under base change
(`TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap.pullback`). This file proves the converse
along a surjective morphism `g : T ⟶ S`: if the base change of `F` to `T` is stable, so is `F`.

The proof compares a geometric fibre of `F` with a geometric fibre of its base change. Over an
algebraically closed field `K`, extending scalars to a separably closed field `L` does not change
the marked dual graph of a pointed prestable curve
(`TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphPullbackIso`, from
`CategoryTheory.IsPullback.dualGraphIsoOfMarking`): its components correspond by preimage under
the induced map of blowups. When the target is locally of finite type over `K`, the map is
constant on a component exactly when it is constant on the corresponding component after the
extension: a contracted component is mapped to a closed point, which is a `K`-point of the target,
and the fibre of the base-changed target over a `K`-point is a single point. So being a stable
fibre is invariant under the extension
(`TauCeti.AlgebraicGeometry.PrestableMap.isStableFiber_pullback_iff`). A geometric point
`x : Spec Ω ⟶ S` lifts along `g` after passing to an algebraically closed extension `Ω'` of `Ω`:
the algebraic closure of the residue field of a point of `Spec Ω ×_S T`, which is nonempty since
`g` is surjective.

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphPullbackIso`: the isomorphism of the
  marked dual graphs of a pointed prestable curve over an algebraically closed field and of its
  extension of scalars to a separably closed field.

## Main results

In the namespace `TauCeti.AlgebraicGeometry.PrestableMap`:

* `isContractedVertex_pullback_iff`: extension of scalars from an algebraically closed field
  contracts the corresponding vertices.
* `isStableFiber_pullback_iff`: extension of scalars from an algebraically closed field to a
  separably closed field does not change being a stable fibre.
* `IsStableMap.of_pullback` and `isStableMap_pullback_iff`: stability descends along a surjective
  base change.

## References

* K. Behrend and Yu. Manin, *Stacks of stable maps and Gromov–Witten invariants*,
  Duke Math. J. 85 (1996), 1–60, Definition 2.1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace TauCeti.AlgebraicGeometry

universe u

section FieldExtension

variable {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsSepClosed L]
  {n : ℕ}

namespace PointedPrestableFamily

variable (L) (P : PointedPrestableFamily (Spec (.of K)) n)

omit [IsAlgClosed K] [IsSepClosed L] in
/-- The base change of a pointed prestable curve along `Spec L ⟶ Spec K` is a pullback square of
total spaces over the scalar extension. -/
theorem isPullback_pullback_scalarMap :
    IsPullback (P := (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).total)
      (Limits.pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap K L))))
      ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).total ↘ Spec (.of L))
      (P.total ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  IsPullback.of_hasPullback P.toBase _

omit [IsAlgClosed K] [IsSepClosed L] in
/-- The first projection carries the marked points of the base change to the marked points. -/
theorem pullback_fst_markingPoint (i : Fin n) :
    Limits.pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).markingPoint i).val =
      (P.markingPoint i).val := by
  rw [coe_markingPoint, coe_markingPoint]
  -- The total space of the base change is the chosen pullback only up to unfolding, so the
  -- composites are evaluated in term mode rather than with `rw`.
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans <|
    (congrArg (fun φ : Spec (.of L) ⟶ P.total ↦ φ default) (P.pullback_marking_fst _ i)).trans <|
      (Scheme.Hom.comp_apply _ _ _).trans (congrArg (P.marking i) (Subsingleton.elim _ _))

/-- **The marked dual graph is invariant under extension of an algebraically closed field.** The
base change of a pointed prestable curve over an algebraically closed field `K` to a separably
closed field `L` has the same marked dual graph: components correspond by preimage under the
induced map of blowups, nodes by image, and the markings by image. -/
def dualGraphPullbackIso :
    (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.Iso P.dualGraph :=
  (P.isPullback_pullback_scalarMap L).dualGraphIsoOfMarking _ _ fun i ↦
    P.pullback_fst_markingPoint L i

/-- The vertex map of `dualGraphPullbackIso` identifies components of the blowups by preimage
under the induced map of blowups. -/
theorem dualGraphPullbackIso_vertexEquiv_coe
    (w : (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.Vertex) :
    ((P.total.singularLocus K).blowupMapOfEq
        (Scheme.singularLocus_eq_comap_of_isPullback (P.isPullback_pullback_scalarMap L))) ⁻¹'
      (P.total.dualGraphVertexEquiv P.markingPoint
        ((P.dualGraphPullbackIso L).vertexEquiv w)).val =
        ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).total.dualGraphVertexEquiv
          (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).markingPoint w).val :=
  (P.isPullback_pullback_scalarMap L).dualGraphIsoOfMarking_vertexEquiv_coe _ _ _ w

end PointedPrestableFamily

namespace PrestableMap

variable (L) {V : Scheme.{u}} {q : V ⟶ Spec (.of K)} [LocallyOfFiniteType q]
  (F : PrestableMap q n)

/-- **Contraction of vertices is invariant under extension of an algebraically closed field.**
Over an algebraically closed field `K`, with the target locally of finite type over `K`, a vertex
of the dual graph of the source curve of the base change of `F` to a separably closed field `L` is
contracted exactly when the corresponding vertex of the dual graph of the source curve of `F` is.
-/
theorem isContractedVertex_pullback_iff
    (w : (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).curve.dualGraph.Vertex) :
    (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).IsContractedVertex w ↔
      F.IsContractedVertex ((F.curve.dualGraphPullbackIso L).vertexEquiv w) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let P := F.curve
  let H := P.isPullback_pullback_scalarMap L
  let gC : (P.pullback a).total ⟶ P.total := Limits.pullback.fst P.toBase a
  let νY := ((P.pullback a).total.singularLocus L).blowupToBase
  let νX := (P.total.singularLocus K).blowupToBase
  let b := (P.total.singularLocus K).blowupMapOfEq (Scheme.singularLocus_eq_comap_of_isPullback H)
  let W : Set ((P.pullback a).total.singularLocus L).blowup :=
    ((P.pullback a).total.dualGraphVertexEquiv (P.pullback a).markingPoint w).val
  let Z : Set (P.total.singularLocus K).blowup :=
    (P.total.dualGraphVertexEquiv P.markingPoint ((P.dualGraphPullbackIso L).vertexEquiv w)).val
  have hW : b ⁻¹' Z = W := P.dualGraphPullbackIso_vertexEquiv_coe L w
  have hcomm : b ≫ νX = νY ≫ gC := (P.total.singularLocus K).blowupMapOfEq_blowupToBase _
  rw [isContractedVertex_iff, isContractedVertex_iff]
  change ((νY ≫ (F.pullback a).map) '' W).Subsingleton ↔ ((νX ≫ F.map) '' Z).Subsingleton
  have hmap (y : ((P.pullback a).total.singularLocus L).blowup) :
      Limits.pullback.fst q a ((νY ≫ (F.pullback a).map) y) = (νX ≫ F.map) (b y) := by
    -- The source curve of the base change is `P.pullback a` only up to unfolding, so the
    -- composites are rearranged in term mode rather than with `rw`.
    have hm : (νY ≫ (F.pullback a).map) ≫ Limits.pullback.fst q a = b ≫ νX ≫ F.map :=
      (Category.assoc _ _ _).trans <| (congrArg (νY ≫ ·) (F.pullback_map_fst a)).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ F.map) hcomm.symm).trans <|
          Category.assoc _ _ _
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans <|
      (congrArg (fun φ ↦ φ y) hm).trans (Scheme.Hom.comp_apply _ _ _)
  constructor
  · -- The map of blowups is surjective, so `Z` is the image of `W`.
    intro h
    have : Flat a := by
      rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
      infer_instance
    have : Surjective a := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
    have : Flat gC := MorphismProperty.of_isPullback H.flip ‹_›
    have : Surjective gC := MorphismProperty.of_isPullback H.flip ‹_›
    have hB : IsPullback νY b gC νX :=
      (P.total.singularLocus K).isPullback_blowupMapOfEq_of_flat (g := gC)
        (Scheme.singularLocus_eq_comap_of_isPullback H)
    have : Surjective b := MorphismProperty.of_isPullback hB ‹_›
    refine (h.image (Limits.pullback.fst q a)).anti ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := b.surjective x
    exact ⟨_, ⟨y, hW ▸ hx, rfl⟩, hmap y⟩
  · -- The map is constant on the closed image `ν(Z)`, hence on its preimage after extension.
    intro h
    have := P.total.isFinite_blowupToBase_singularLocus
      (K := K) PrestableFamily.atWorstNodalOfRelativeDimensionOne
    have hZ : IsClosed (νX '' Z) :=
      νX.isClosedMap _ (isClosed_of_mem_irreducibleComponents _
        (P.total.dualGraphVertexEquiv P.markingPoint
          ((P.dualGraphPullbackIso L).vertexEquiv w)).property)
    rw [Scheme.Hom.image_comp] at h
    have h' := F.map.subsingleton_image_preimage_of_subsingleton_image q a gC
      (F.pullback a).map (F.pullback_map_fst a) hZ.isLocallyClosed h
    refine h'.anti ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨νY y, ⟨b y, (hW.symm ▸ hy : y ∈ b ⁻¹' Z), ?_⟩, rfl⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans <|
      (congrArg (fun φ ↦ φ y) hcomm).trans (Scheme.Hom.comp_apply _ _ _)

/-- **Being a stable fibre is invariant under extension of an algebraically closed field.** Over
an algebraically closed field `K`, with the target locally of finite type over `K`, the base change
of `F` to a separably closed field `L` is a stable fibre exactly when `F` is: the isomorphism of
dual graphs `PointedPrestableFamily.dualGraphPullbackIso` matches the contracted vertices and
their log-canonical degrees. -/
theorem isStableFiber_pullback_iff :
    (F.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).IsStableFiber ↔
      F.IsStableFiber := by
  let I := F.curve.dualGraphPullbackIso L
  rw [isStableFiber_iff, isStableFiber_iff]
  constructor
  · intro h v hv
    obtain ⟨w, rfl⟩ := I.vertexEquiv.surjective v
    have := h w ((F.isContractedVertex_pullback_iff L w).2 hv)
    exact this.trans_eq (DualGraph.Iso.logCanonicalDegree_vertexEquiv I w).symm
  · intro h w hw
    have := h _ ((F.isContractedVertex_pullback_iff L w).1 hw)
    exact this.trans_eq (DualGraph.Iso.logCanonicalDegree_vertexEquiv I w)

end PrestableMap

end FieldExtension

namespace PrestableMap

variable {V S T : Scheme.{u}} {q : V ⟶ S} [LocallyOfFiniteType q] {n : ℕ}

/-- **Stability descends along surjective base change.** For a target locally of finite type, if
the base change of a prestable map along a surjective morphism `g : T ⟶ S` is stable, so is the
map. A geometric point `x : Spec Ω ⟶ S` lifts to `T` after an extension `Ω ⟶ Ω'` of algebraically
closed fields, and the fibre of the map at `x` is a stable fibre exactly when its extension to
`Ω'`, the fibre of the base change at the lift, is. -/
theorem IsStableMap.of_pullback {F : PrestableMap q n} (g : T ⟶ S) [Surjective g]
    (hF : (F.pullback g).IsStableMap) : F.IsStableMap := by
  rw [isStableMap_iff] at hF ⊢
  intro Ω _ _ x
  -- A point of `Spec Ω ×_S T` and an algebraically closed field `Ω'` over its residue field.
  obtain ⟨z, -⟩ := (Limits.pullback.fst x g).surjective default
  let Ω' := AlgebraicClosure ((Limits.pullback x g).residueField z)
  let e : Spec (.of Ω') ⟶ Limits.pullback x g :=
    Spec.map (CommRingCat.ofHom (algebraMap ((Limits.pullback x g).residueField z) Ω')) ≫
      (Limits.pullback x g).fromSpecResidueField z
  let : Algebra Ω Ω' := (Spec.preimage (e ≫ Limits.pullback.fst x g)).hom.toAlgebra
  have ha : Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) = e ≫ Limits.pullback.fst x g :=
    Spec.map_preimage _
  have hcomm : Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) ≫ x =
      (e ≫ Limits.pullback.snd x g) ≫ g := by
    rw [ha]
    exact (Category.assoc _ _ _).trans <|
      (congrArg (e ≫ ·) Limits.pullback.condition).trans (Category.assoc _ _ _).symm
  rw [← isStableFiber_pullback_iff Ω' (F.pullback x),
    ← isStableFiber_postcomp_iff _ (pullbackLeftPullbackSndIso q x _).hom
      (pullbackLeftPullbackSndIso_hom_snd q x _)]
  refine IsStableFiber.of_iso (pullbackCompIso F x _).symm ?_
  -- The base change depends on the morphism through `HasPullback` instances, so the two
  -- composites to `S` are identified by generalizing rather than by `rw`.
  have key : ∀ m : Spec (.of Ω') ⟶ S, m = (e ≫ Limits.pullback.snd x g) ≫ g →
      (F.pullback m).IsStableFiber := by
    rintro _ rfl
    have h := hF Ω' (e ≫ Limits.pullback.snd x g)
    rw [← isStableFiber_postcomp_iff _ (pullbackLeftPullbackSndIso q g _).hom
      (pullbackLeftPullbackSndIso_hom_snd q g _)] at h
    exact h.of_iso (pullbackCompIso F g _)
  exact key _ hcomm

/-- For a target locally of finite type, a prestable map is stable exactly when its base change
along a surjective morphism is. -/
theorem isStableMap_pullback_iff {F : PrestableMap q n} (g : T ⟶ S) [Surjective g] :
    (F.pullback g).IsStableMap ↔ F.IsStableMap :=
  ⟨IsStableMap.of_pullback g, fun hF ↦ hF.pullback g⟩

end PrestableMap

end TauCeti.AlgebraicGeometry
