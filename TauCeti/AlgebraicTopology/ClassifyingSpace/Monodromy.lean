/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Trivialization
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation

/-!
# Monodromy of the local system on a classifying space

The local system associated to `A : Rep k G` has monodromy `A.ρ` under the fixed
identification `π₁(BG) ≃ G`. The fibre is identified with `A` using the distinguished
sheet `(0, 1)` of Milnor's cover. A loop corresponding to `g` lifts to a path ending
at `(0, g⁻¹)`, whereas the associated-system sheet coordinates use the inverse action;
the two inversions cancel.

`TauCeti.classifyingSpaceLocalSystem_map_comp_basepointIso` pins this normalization
as an equality of actual transport maps. It ensures that local-system-valued cochains
on the classifying space use the prescribed coefficient representation, rather than
its inverse or a dual.

Since this transport determines the system, it is the local system of `A` viewed as a
representation of `π₁(BG)` through that identification
(`TauCeti.classifyingSpaceLocalSystemIsoOfRepresentation`), by an isomorphism which is the
basepoint fibre identification at the basepoint. This identification is natural in `A`: it carries
the morphism of local systems induced by a morphism of representations to the morphism which is
that map on every fibre
(`TauCeti.classifyingSpaceLocalSystemIsoOfRepresentation_hom_naturality`).

## References

* K. S. Brown, *Cohomology of Groups*, Springer, 1982, Sections II.4 and III.1.
* A. Hatcher, *Algebraic Topology*, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

variable (k : Type u) [CommRing k] {G : Type u} [Group G] (A : Rep.{u} k G)

/-- Identify the basepoint fibre of the associated local system with its coefficient
module using the distinguished sheet of Milnor's cover. -/
def classifyingSpaceLocalSystemBasepointIso :
    (classifyingSpaceLocalSystem k A).obj
        (FundamentalGroupoid.mk (classifyingSpaceBasepoint G)) ≅ ModuleCat.of k A :=
  (isQuotientCoveringMap_classifyingSpaceProj G).associatedLocalSystemFiberIso k A
    ⟨universalGSpaceBasepoint G, classifyingSpaceProj_universalGSpaceBasepoint G⟩

/-- The basepoint identification is the sheet-coordinate isomorphism at the distinguished
sheet, so its forward and inverse coordinate formulas are those of
`IsQuotientCoveringMap.associatedLocalSystemFiberIso`. -/
theorem classifyingSpaceLocalSystemBasepointIso_def :
    classifyingSpaceLocalSystemBasepointIso k A =
      IsQuotientCoveringMap.associatedLocalSystemFiberIso
        (E := TopCat.of (universalGSpace G))
        (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
        (isQuotientCoveringMap_classifyingSpaceProj G) k A
        ⟨universalGSpaceBasepoint G, classifyingSpaceProj_universalGSpaceBasepoint G⟩ :=
  (rfl)

/-- Under the basepoint fibre identification, transport around a loop is the action of
its image in `G` under `classifyingSpaceFundamentalGroupMulEquiv`. -/
@[reassoc]
theorem classifyingSpaceLocalSystem_map_comp_basepointIso
    (γ : FundamentalGroup (classifyingSpace G) (classifyingSpaceBasepoint G)) :
    (classifyingSpaceLocalSystem k A).map γ.asHom ≫
        (classifyingSpaceLocalSystemBasepointIso k A).hom =
      (classifyingSpaceLocalSystemBasepointIso k A).hom ≫
        ModuleCat.ofHom (A.ρ (classifyingSpaceFundamentalGroupMulEquiv G γ)) := by
  let hG := isQuotientCoveringMap_classifyingSpaceProj G
  let e : classifyingSpaceProj G ⁻¹' {classifyingSpaceBasepoint G} :=
    ⟨universalGSpaceBasepoint G, classifyingSpaceProj_universalGSpaceBasepoint G⟩
  have hg : hG.fiberEquivGroup e (hG.isCoveringMap.monodromy γ.asHom e) =
      (classifyingSpaceFundamentalGroupMulEquiv G γ)⁻¹ := by
    apply (hG.fiberEquivGroup_eq_iff _ _ _).2
    exact (classifyingSpaceFundamentalGroupMulEquiv_apply_eq_iff.mp rfl).trans
      (smul_universalGSpaceBasepoint _).symm
  apply (cancel_epi (classifyingSpaceLocalSystemBasepointIso k A).inv).1
  rw [classifyingSpaceLocalSystemBasepointIso_def]
  rw [← Category.assoc, hG.associatedLocalSystemFiberIso_inv_map,
    hG.associatedLocalSystemFiberIso_inv_comp_hom, hg]
  simp

/-- The basepoint fibre identification commutes with morphisms of representations. -/
@[reassoc]
theorem classifyingSpaceLocalSystemBasepointIso_hom_naturality {A A' : Rep.{u} k G}
    (f : A ⟶ A') :
    (classifyingSpaceLocalSystemMap f).app
        (FundamentalGroupoid.mk (classifyingSpaceBasepoint G)) ≫
        (classifyingSpaceLocalSystemBasepointIso k A').hom =
      (classifyingSpaceLocalSystemBasepointIso k A).hom ≫
        (forget₂ (Rep k G) (ModuleCat k)).map f := by
  simp only [classifyingSpaceLocalSystemBasepointIso_def]
  exact IsQuotientCoveringMap.associatedLocalSystemFiberIso_hom_naturality
    (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k f
    ⟨universalGSpaceBasepoint G, classifyingSpaceProj_universalGSpaceBasepoint G⟩

open LocalCoefficientSystem in
/-- **The local system of `A` on the classifying space is the local system of a representation of
the fundamental group**: it is the local system of `A` viewed as a representation of
`π₁(BG, b₀)` through `classifyingSpaceFundamentalGroupMulEquiv`, by the isomorphism which is
`classifyingSpaceLocalSystemBasepointIso` at the basepoint
(`classifyingSpaceLocalSystemIsoOfRepresentation_app_basepoint`). -/
def classifyingSpaceLocalSystemIsoOfRepresentation :
    classifyingSpaceLocalSystem k A ≅
      ofRepresentation (X := TopCat.of (classifyingSpace G)) (classifyingSpaceBasepoint G)
        (A.ρ.comp (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom) :=
  Groupoid.natIsoOfEnd (FundamentalGroupoid.nonempty_hom (FundamentalGroupoid.mk _))
    (classifyingSpaceLocalSystemBasepointIso k A) fun g ↦ by
      ext a
      -- Transport around the loop `g` acts on `A` through its image in `G` on both sides: by
      -- `classifyingSpaceLocalSystem_map_comp_basepointIso` on the left, and on the right because
      -- a loop acts on the fiber of `ofRepresentation` by the given representation.
      exact (congrArg (fun φ ↦ φ.hom a) (classifyingSpaceLocalSystem_map_comp_basepointIso k A
        (FundamentalGroup.fromArrow g))).trans
        (ofRepresentation_map_asHom_apply (X := TopCat.of (classifyingSpace G)) _
          (A.ρ.comp (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom)
          (FundamentalGroup.fromArrow g) ((classifyingSpaceLocalSystemBasepointIso k A).hom a)).symm

open LocalCoefficientSystem in
/-- At the basepoint, `classifyingSpaceLocalSystemIsoOfRepresentation` is the basepoint fibre
identification `classifyingSpaceLocalSystemBasepointIso`. -/
@[simp]
theorem classifyingSpaceLocalSystemIsoOfRepresentation_app_basepoint :
    (classifyingSpaceLocalSystemIsoOfRepresentation k A).app
        (FundamentalGroupoid.mk (classifyingSpaceBasepoint G)) =
      classifyingSpaceLocalSystemBasepointIso k A :=
  Groupoid.natIsoOfEnd_app_self _ _ _

open LocalCoefficientSystem in
/-- **The identification of the local system of `A` with that of a representation of `π₁(BG)` is
natural in `A`**: for a morphism of representations `f : A ⟶ A'`, the isomorphisms
`classifyingSpaceLocalSystemIsoOfRepresentation` carry `classifyingSpaceLocalSystemMap f` to the
morphism of local systems which is `f` on every fibre. -/
@[reassoc]
theorem classifyingSpaceLocalSystemIsoOfRepresentation_hom_naturality {A A' : Rep.{u} k G}
    (f : A ⟶ A') :
    classifyingSpaceLocalSystemMap f ≫ (classifyingSpaceLocalSystemIsoOfRepresentation k A').hom =
      (classifyingSpaceLocalSystemIsoOfRepresentation k A).hom ≫
        ofRepresentationMap (X := TopCat.of (classifyingSpace G)) (classifyingSpaceBasepoint G)
          (Rep.resMap (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom f).hom := by
  refine Groupoid.natTrans_ext (FundamentalGroupoid.nonempty_hom
    (FundamentalGroupoid.mk (classifyingSpaceBasepoint G))) ?_
  have h (B : Rep.{u} k G) :
      (classifyingSpaceLocalSystemIsoOfRepresentation k B).hom.app
          (FundamentalGroupoid.mk (classifyingSpaceBasepoint G)) =
        (classifyingSpaceLocalSystemBasepointIso k B).hom := by
    rw [← Iso.app_hom, classifyingSpaceLocalSystemIsoOfRepresentation_app_basepoint]
  rw [NatTrans.comp_app, NatTrans.comp_app, h, h]
  -- The fibres of `ofRepresentation` are the module of `A'` only by unfolding, so the basepoint
  -- naturality is applied by `Eq.trans`; both second factors are the linear map of `f`.
  refine (classifyingSpaceLocalSystemBasepointIso_hom_naturality k f).trans ?_
  ext a
  exact (ofRepresentationMap_app_apply (X := TopCat.of (classifyingSpace G))
    (classifyingSpaceBasepoint G)
    (Rep.resMap (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom f).hom _ _).symm

open LocalCoefficientSystem in
/-- The inverse identifications `classifyingSpaceLocalSystemIsoOfRepresentation` carry the
morphism of local systems which is `f` on every fibre to `classifyingSpaceLocalSystemMap f`. -/
@[reassoc]
theorem classifyingSpaceLocalSystemIsoOfRepresentation_inv_naturality {A A' : Rep.{u} k G}
    (f : A ⟶ A') :
    ofRepresentationMap (X := TopCat.of (classifyingSpace G)) (classifyingSpaceBasepoint G)
          (Rep.resMap (classifyingSpaceFundamentalGroupMulEquiv G).toMonoidHom f).hom ≫
        (classifyingSpaceLocalSystemIsoOfRepresentation k A').inv =
      (classifyingSpaceLocalSystemIsoOfRepresentation k A).inv ≫
        classifyingSpaceLocalSystemMap f := by
  rw [Iso.comp_inv_eq, Category.assoc,
    classifyingSpaceLocalSystemIsoOfRepresentation_hom_naturality, Iso.inv_hom_id_assoc]

end TauCeti

namespace MonoidHom

open TauCeti

variable {k : Type u} [CommRing k] {G H : Type u} [Group G] [Group H]
  {A : Rep.{u} k G} {D : Rep.{u} k H}

private theorem app_eq_fiberIso (D : Rep.{u} k H) {z : classifyingSpace H}
    (hz : z = classifyingSpaceBasepoint H) :
    (classifyingSpaceLocalSystemIsoOfRepresentation k D).app (FundamentalGroupoid.mk z) =
      IsQuotientCoveringMap.associatedLocalSystemFiberIso
        (E := TopCat.of (universalGSpace H))
        (p := TopCat.ofHom ⟨classifyingSpaceProj H, continuous_classifyingSpaceProj H⟩)
        (isQuotientCoveringMap_classifyingSpaceProj H) k D (x := FundamentalGroupoid.mk z)
        ⟨universalGSpaceBasepoint H,
          (classifyingSpaceProj_universalGSpaceBasepoint H).trans hz.symm⟩ := by
  subst z
  rw [classifyingSpaceLocalSystemIsoOfRepresentation_app_basepoint,
    classifyingSpaceLocalSystemBasepointIso_def]

/-- In the coordinates of the distinguished sheets the map of Milnor local systems over
`Bφ` acts on the base fibre by `ξ`. -/
@[reassoc]
theorem classifyingSpaceLocalSystemIsoOfRepresentation_inv_app_mapOver
    (φ : G →* H) (ξ : A ⟶ Rep.res φ D) :
    (classifyingSpaceLocalSystemIsoOfRepresentation k A).inv.app
        (FundamentalGroupoid.mk (classifyingSpaceBasepoint G)) ≫
      (φ.classifyingSpaceLocalSystemMapOver k ξ).app
        (FundamentalGroupoid.mk (classifyingSpaceBasepoint G)) =
    ModuleCat.ofHom ξ.hom.toLinearMap ≫ (classifyingSpaceLocalSystemIsoOfRepresentation k D).inv.app
      (FundamentalGroupoid.mk (φ.classifyingSpaceMap (classifyingSpaceBasepoint G))) := by
  rw [← Iso.app_inv, ← Iso.app_inv, app_eq_fiberIso A rfl,
    app_eq_fiberIso D φ.classifyingSpaceMap_basepoint]
  apply (Iso.inv_comp_eq _).2
  -- The fibre of the pullback is definitionally the fibre at the image point.
  erw [← Category.assoc]
  apply (Iso.eq_comp_inv _).2
  exact IsQuotientCoveringMap.associatedLocalSystemMapOver_app_comp_fiberIso_hom
    (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (F := TopCat.of (universalGSpace H))
    (q := TopCat.ofHom ⟨classifyingSpaceProj H, continuous_classifyingSpaceProj H⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k
    (isQuotientCoveringMap_classifyingSpaceProj H) (TopCat.ofHom φ.universalGSpaceMap)
    (fun g x ↦ φ.universalGSpaceMap_smul g x) (TopCat.ofHom φ.classifyingSpaceMap)
    (ConcreteCategory.hom_ext _ _ fun x ↦ φ.classifyingSpaceMap_proj x) ξ
    (x := FundamentalGroupoid.mk (classifyingSpaceBasepoint G)) _ _ φ.universalGSpaceMap_basepoint

end MonoidHom
