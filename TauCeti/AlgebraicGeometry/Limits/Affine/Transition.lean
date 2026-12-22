/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Points and geometry of cofiltered limits of schemes

Let `c` be a limit cone over a cofiltered diagram `D : I ⥤ Scheme`. A point of the limit
amounts to a compatible family of points in the members, with no condition on the transition
maps. The residue fields of such a family form a filtered diagram of fields.

If the transition maps are affine, the underlying space of the limit is the limit of the
underlying spaces (Stacks, Lemma 32.4.2 (0CUF)). Each projection is affine
(`TauCeti.AlgebraicGeometry.Scheme.isAffineHom_π_app`), so separatedness, quasi-separatedness,
affineness and quasi-affineness pass from any one member to the limit (Stacks, Lemmas 32.2.2
(01YX) and 29.11.2 (01S7)).
For quasi-compact quasi-separated members, the limit is affine (respectively quasi-affine)
if and only if some member is.

## Main declarations

### Arbitrary transition maps

* `TauCeti.AlgebraicGeometry.Scheme.residueFieldDiagram` and
  `TauCeti.AlgebraicGeometry.Scheme.fromSpecResidueFieldDiagram` assemble the residue fields
  and the maps `Spec κ(xᵢ) ⟶ Dᵢ` of a compatible family.
* `TauCeti.AlgebraicGeometry.Scheme.exists_π_app_eq_of_isLimit` and
  `TauCeti.AlgebraicGeometry.Scheme.isLimit_ext` give existence and uniqueness of a point
  with the prescribed projections.
* `TauCeti.AlgebraicGeometry.Scheme.preservesCofilteredLimits_forget` expresses this
  correspondence as preservation of cofiltered limits by the underlying set functor.

### Affine transition maps

* `TauCeti.AlgebraicGeometry.Scheme.isSeparated_of_isLimit` and
  `TauCeti.AlgebraicGeometry.Scheme.quasiSeparatedSpace_of_isLimit` transfer separation
  properties from a member to the limit.
* `TauCeti.AlgebraicGeometry.Scheme.isAffine_iff_exists_of_isLimit` and
  `TauCeti.AlgebraicGeometry.Scheme.isQuasiAffine_iff_exists_of_isLimit` characterize
  affineness and quasi-affineness for limits of quasi-compact quasi-separated schemes.
* `TauCeti.AlgebraicGeometry.Scheme.preservesLimit_forgetToTop` identifies the limit
  in topological spaces.
-/

public section

universe u v w

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry.Scheme

section ResidueFields

variable {I : Type v} [Category.{w} I] (D : I ⥤ Scheme.{u}) (x : ∀ i, D.obj i)
  (hx : ∀ {i j} (f : i ⟶ j), D.map f (x i) = x j)

/-- The residue fields `κ(xᵢ)` of a compatible family of points of a diagram of schemes, as a
diagram in `CommRingCatᵒᵖ` along the residue field maps of the transition maps. -/
@[expose, simps, implicit_reducible]
noncomputable def residueFieldDiagram : I ⥤ CommRingCat.{u}ᵒᵖ where
  obj i := op ((D.obj i).residueField (x i))
  map {i j} f := (((D.obj j).residueFieldCongr (hx f)).inv ≫ (D.map f).residueFieldMap (x i)).op
  map_id i := by
    -- Keep the identity morphism explicit in the equality transporting the residue field.
    rw [Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr (D.map_id i) (hx (𝟙 i))
        ((congrArg (fun φ ↦ φ (x i)) (D.map_id i)).symm.trans (hx (𝟙 i))),
      Scheme.residueFieldCongr_inv_residueFieldMap_id]
    simp
  map_comp {i j k} f g := by
    rw [← op_comp,
      Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr (D.map_comp f g) (hx (f ≫ g))
        (by rw [Scheme.Hom.comp_apply, hx f, hx g]),
      Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp (D.map f) (D.map g) (hx f) (hx g)]

/-- The morphisms `Spec κ(xᵢ) ⟶ Dᵢ` from the spectra of the residue fields of a compatible family
of points, as a natural transformation out of the spectrum of `residueFieldDiagram`. -/
@[expose, simps]
noncomputable def fromSpecResidueFieldDiagram :
    residueFieldDiagram D x hx ⋙ Scheme.Spec ⟶ D where
  app i := (D.obj i).fromSpecResidueField (x i)
  naturality {i j} f := by
    rw [Functor.comp_map, residueFieldDiagram_map, Scheme.Spec_map, Quiver.Hom.unop_op,
      Scheme.Hom.SpecMap_residueFieldCongr_inv_residueFieldMap_fromSpecResidueField]

variable {D x}

-- Every point above x factors through the limit of the spectra of its residue fields.
private theorem mem_range_lift_of_π_app_eq {c : Cone D} (hc : IsLimit c)
    {d : Cone (residueFieldDiagram D x hx ⋙ Scheme.Spec)} (hd : IsLimit d)
    {s : c.pt} (hs : ∀ i, c.π.app i s = x i) :
    s ∈ Set.range (hc.lift ((Cone.postcompose (fromSpecResidueFieldDiagram D x hx)).obj d)) := by
  let α := fromSpecResidueFieldDiagram D x hx
  let g (i : I) : Spec (c.pt.residueField s) ⟶ (residueFieldDiagram D x hx ⋙ Scheme.Spec).obj i :=
    Spec.map (((D.obj i).residueFieldCongr (hs i)).inv ≫ (c.π.app i).residueFieldMap s)
  have hg (i : I) : g i ≫ α.app i = c.pt.fromSpecResidueField s ≫ c.π.app i :=
    (c.π.app i).SpecMap_residueFieldCongr_inv_residueFieldMap_fromSpecResidueField (hs i)
  -- The component maps of α are monic, so the cone identities follow after composing.
  let e : Cone (residueFieldDiagram D x hx ⋙ Scheme.Spec) :=
    { pt := Spec (c.pt.residueField s)
      π :=
        { app := g
          naturality := by
            intro i j f
            have : Mono (α.app j) :=
              inferInstanceAs (Mono ((D.obj j).fromSpecResidueField (x j)))
            simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp]
            rw [← cancel_mono (α.app j), Category.assoc, α.naturality, ← Category.assoc,
              hg, hg, Category.assoc, c.w] } }
  have he : hd.lift e ≫ hc.lift ((Cone.postcompose α).obj d) = c.pt.fromSpecResidueField s := by
    apply hc.hom_ext
    intro i
    rw [Category.assoc, hc.fac, Cone.postcompose_obj_π, NatTrans.comp_app, ← Category.assoc, hd.fac]
    exact hg i
  obtain ⟨z⟩ : Nonempty (Spec (c.pt.residueField s)) := inferInstance
  refine ⟨hd.lift e z, ?_⟩
  rw [← Scheme.Hom.comp_apply, he, Scheme.fromSpecResidueField_apply]

end ResidueFields

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {c : Cone D}

section Points

local instance (F : I ⥤ CommRingCat.{u}ᵒᵖ) (i : I) : IsAffine ((F ⋙ Scheme.Spec).obj i) :=
  inferInstanceAs (IsAffine (Spec (F.obj i).unop))

/-- Every compatible family of points of a cofiltered (possibly empty) diagram of schemes
comes from a point of the limit. The transition maps are arbitrary. -/
theorem exists_π_app_eq_of_isLimit [IsCofilteredOrEmpty I] (x : ∀ i, D.obj i)
    (hx : ∀ {i j} (f : i ⟶ j), D.map f (x i) = x j) (hc : IsLimit c) :
    ∃ s : c.pt, ∀ i, c.π.app i s = x i := by
  let F := residueFieldDiagram D x hx
  have (i : I) : Nonempty ((F ⋙ Scheme.Spec).obj i) :=
    inferInstanceAs (Nonempty (Spec ((D.obj i).residueField (x i))))
  -- The spectrum of the residue field colimit has a point above the whole family.
  obtain ⟨e⟩ := Scheme.nonempty_of_isLimit _ _ (isLimitOfPreserves Scheme.Spec (limit.isLimit F))
  refine ⟨hc.lift ((Cone.postcompose (fromSpecResidueFieldDiagram D x hx)).obj
    (Scheme.Spec.mapCone (limit.cone F))) e, fun i ↦ ?_⟩
  rw [← Scheme.Hom.comp_apply, hc.fac]
  exact (D.obj i).fromSpecResidueField_apply (x i) _

/-- Points of the limit of a cofiltered diagram of schemes are determined by their images
in the members. The transition maps are arbitrary. -/
theorem isLimit_ext [IsCofiltered I] (hc : IsLimit c) {s t : c.pt}
    (h : ∀ i, c.π.app i s = c.π.app i t) : s = t := by
  let x (i : I) := c.π.app i t
  have hx {i j : I} (f : i ⟶ j) : D.map f (x i) = x j := by
    simp only [x, ← Scheme.Hom.comp_apply, c.w]
  let F := residueFieldDiagram D x hx
  let d := Scheme.Spec.mapCone (limit.cone F)
  let hd : IsLimit d := isLimitOfPreserves Scheme.Spec (limit.isLimit F)
  obtain ⟨a, ha⟩ := mem_range_lift_of_π_app_eq hx hc hd h
  obtain ⟨b, hb⟩ := mem_range_lift_of_π_app_eq hx hc hd (s := t) (fun _ ↦ rfl)
  -- The spectra are singletons, so their affine limit has at most one point.
  have hab : a = b := by
    apply (TopologicalSpace.IsTopologicalBasis.eq_iff (isBasis_preimage_isAffineOpen _ _ hd)).mpr
    rintro _ ⟨_, ⟨i, V, -, rfl⟩, rfl⟩
    have : Subsingleton ((F ⋙ Scheme.Spec).obj i) :=
      inferInstanceAs (Subsingleton (Spec ((D.obj i).residueField (x i))))
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Subsingleton.elim (d.π.app i a) (d.π.app i b)]
  exact ha.symm.trans (hab ▸ hb)

/-- The underlying set functor preserves small cofiltered limits of schemes with arbitrary
transition maps. -/
instance preservesCofilteredLimits_forget : PreservesCofilteredLimits Scheme.forget.{u} where
  preserves_cofiltered_limits _ _ _ := by
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    rw [Types.isLimit_iff]
    intro x hx
    obtain ⟨s, hs⟩ := exists_π_app_eq_of_isLimit x hx hc
    exact ⟨s, hs, fun t ht ↦ isLimit_ext hc fun i ↦ (ht i).trans (hs i).symm⟩

end Points

variable [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]

section Projections

variable [IsCofilteredOrEmpty I] (hc : IsLimit c)
include hc

/-- Each projection from the limit of a cofiltered diagram with affine transition maps is
affine. The chosen index witnesses nonemptiness. Stacks, Lemma 32.2.2 (01YX). -/
theorem isAffineHom_π_app (i : I) : IsAffineHom (c.π.app i) :=
  have : IsCofiltered I := .mk (nonempty := ⟨i⟩)
  AlgebraicGeometry.isAffineHom_π_app D c hc i

/-- The limit of a cofiltered diagram of schemes with affine transition maps is separated as soon
as one member is. Stacks, Lemma 32.2.2 (01YX). -/
theorem isSeparated_of_isLimit (i : I) [(D.obj i).IsSeparated] : c.pt.IsSeparated := by
  have := isAffineHom_π_app hc i
  have : IsSeparated (c.π.app i) := .of_isAffineHom _
  refine ⟨?_⟩
  rw [terminal.hom_ext (terminal.from c.pt) (c.π.app i ≫ terminal.from (D.obj i))]
  infer_instance

/-- The limit of a cofiltered diagram of schemes with affine transition maps is quasi-separated as
soon as one member is. Stacks, Lemma 32.2.2 (01YX). -/
theorem quasiSeparatedSpace_of_isLimit (i : I) [QuasiSeparatedSpace (D.obj i)] :
    QuasiSeparatedSpace c.pt := by
  have := isAffineHom_π_app hc i
  have : IsSeparated (c.π.app i) := .of_isAffineHom _
  exact quasiSeparatedSpace_of_quasiSeparated (c.π.app i)

/-- The limit of a cofiltered diagram of schemes with affine transition maps is affine as soon as
one member is. Compare Mathlib's `AlgebraicGeometry.Scheme.isAffine_of_isLimit`, which needs every
member to be affine but no condition on the transition maps. -/
theorem isAffine_of_isLimit_of_isAffineHom (i : I) [IsAffine (D.obj i)] : IsAffine c.pt :=
  have := isAffineHom_π_app hc i
  isAffine_of_isAffineHom (c.π.app i)

/-- The limit of a cofiltered diagram of schemes with affine transition maps is quasi-affine as
soon as one member is. -/
theorem isQuasiAffine_of_isLimit_of_isAffineHom (i : I) [(D.obj i).IsQuasiAffine] :
    c.pt.IsQuasiAffine :=
  have := isAffineHom_π_app hc i
  .of_isAffineHom (c.π.app i)

end Projections

variable [IsCofiltered I]

section Affineness

variable [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] (hc : IsLimit c)
include hc

/-- The limit of a cofiltered diagram of quasi-compact quasi-separated schemes with affine
transition maps is affine if and only if some member is. Stacks, Tag 01Z6. -/
theorem isAffine_iff_exists_of_isLimit :
    IsAffine c.pt ↔ ∃ i, IsAffine (D.obj i) :=
  ⟨fun _ ↦ Scheme.exists_isAffine_of_isLimit D c hc,
    fun ⟨i, _⟩ ↦ isAffine_of_isLimit_of_isAffineHom hc i⟩

/-- The limit of a cofiltered diagram of quasi-compact quasi-separated schemes with affine
transition maps is quasi-affine if and only if some member is. Stacks, Tag 01Z5. -/
theorem isQuasiAffine_iff_exists_of_isLimit :
    c.pt.IsQuasiAffine ↔ ∃ i, (D.obj i).IsQuasiAffine :=
  ⟨fun _ ↦ Scheme.exists_isQuasiAffine_of_isLimit D c hc,
    fun ⟨i, _⟩ ↦ isQuasiAffine_of_isLimit_of_isAffineHom hc i⟩

end Affineness

/-- The topology of the limit of a cofiltered diagram of schemes with affine transition maps is
induced by the projections to the members. -/
theorem topologicalSpace_eq_iInf_induced_of_isLimit (hc : IsLimit c) :
    (inferInstance : TopologicalSpace c.pt) =
      ⨅ i, TopologicalSpace.induced (c.π.app i) inferInstance := by
  refine le_antisymm (le_iInf fun i ↦ (c.π.app i).continuous.le_induced) ?_
  rw [TopologicalSpace.IsTopologicalBasis.eq_generateFrom (isBasis_preimage_isAffineOpen D c hc)]
  refine le_generateFrom ?_
  rintro _ ⟨_, ⟨i, V, -, rfl⟩, rfl⟩
  exact TopologicalSpace.le_def.mp (iInf_le _ i) _ (isOpen_induced V.isOpen)

/-- The underlying topological space of the limit of a cofiltered diagram of schemes with affine
transition maps is the limit of the underlying spaces. Stacks, Lemma 32.4.2 (0CUF). -/
instance preservesLimit_forgetToTop : PreservesLimit D Scheme.forgetToTop where
  preserves {c} hc :=
    -- Forgetting the topology of this cone gives the cone mapped by Scheme.forget.
    (TopCat.nonempty_isLimit_iff_eq_induced (Scheme.forgetToTop.mapCone c)
      (isLimitOfPreserves Scheme.forget hc)).mpr (topologicalSpace_eq_iInf_induced_of_isLimit hc)

end TauCeti.AlgebraicGeometry.Scheme
