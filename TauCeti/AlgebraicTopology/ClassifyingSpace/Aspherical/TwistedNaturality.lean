/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.TwistedGroupHomology
public import TauCeti.AlgebraicTopology.LocalCoefficient.ChangeOfGroup
import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Square

/-!
# Naturality of the twisted comparisons for aspherical spaces

Let a pointed map `f : X → Y` induce `φ : G →* H` under identifications of the fundamental
groups. Given representations `A` of `G` and `D` of `H`, a map `ξ : A ⟶ Rep.res φ D` gives a
map of local systems over `f`. For aspherical spaces with chosen pointed comparisons to
Milnor's models and a Hausdorff CW source, the induced maps on twisted homology and
cohomology correspond to change of group by `φ` and coefficient change by `ξ`
(`TauCeti.IsAspherical.twistedHomologyIsoGroupHomology_hom_naturality_over` and
`TauCeti.IsAspherical.twistedCohomologyIsoGroupCohomology_hom_naturality_over`).

Taking the identity map with two different comparisons shows that each isomorphism
depends only on the identification of the fundamental group. In particular, on Milnor's
model we recover the isomorphisms from the orbit cover via
`TauCeti.classifyingSpaceLocalSystemIsoOfRepresentation`.

The square of spaces commutes up to pointed homotopy by the classification of pointed
maps to aspherical spaces (Hatcher, *Algebraic Topology*, Proposition 1B.9). Transport
along that homotopy identifies the two composite coefficient maps because both act by
`ξ` on the base fibre in the coordinates given by the distinguished sheets. The resulting
chain homotopy reduces both comparisons to naturality for Milnor's models from
`TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients`.
-/

public section

open CategoryTheory TauCeti TauCeti.LocalCoefficientSystem

universe u

variable {k : Type u} [CommRing k] {G H : Type u} [Group G] [Group H]
  {A : Rep.{u} k G} {D : Rep.{u} k H}

namespace MonoidHom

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

namespace TauCeti

open _root_.FundamentalGroup

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [PathConnectedSpace X] [PathConnectedSpace Y] {x : X} {y : Y}
  (hX : IsAspherical X x) (hY : IsAspherical Y y)
  (Ψ : FundamentalGroup X x ≃* G) (Ψ' : FundamentalGroup Y y ≃* H)
  {c : C(X, classifyingSpace G)} {d : C(Y, classifyingSpace H)}
  (hc : c x = classifyingSpaceBasepoint G)
  (hcΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c hc a) = Ψ a)
  (hd : d y = classifyingSpaceBasepoint H)
  (hdΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv H (mapOfEq d hd a) = Ψ' a)
  {f : C(X, Y)} (hf : f x = y) {φ : G →* H} (hφ : ∀ a, Ψ' (mapOfEq f hf a) = φ (Ψ a))
  (ξ : A ⟶ Rep.res φ D)

private theorem mapOver_comp_constant_path {z : classifyingSpace G}
    (hz : z = classifyingSpaceBasepoint G)
    {w : classifyingSpace H} (p : Path (φ.classifyingSpaceMap z) w) (hp : ∀ t, p t = p 0) :
    ((classifyingSpaceLocalSystemIsoOfRepresentation k A).inv.app (FundamentalGroupoid.mk z) ≫
      (φ.classifyingSpaceLocalSystemMapOver k ξ).app (FundamentalGroupoid.mk z)) ≫
      (classifyingSpaceLocalSystem k D).map
        (⟦p⟧ : FundamentalGroupoid.mk (φ.classifyingSpaceMap z) ⟶ FundamentalGroupoid.mk w) =
    ModuleCat.ofHom ξ.hom.toLinearMap ≫
      (classifyingSpaceLocalSystemIsoOfRepresentation k D).inv.app (FundamentalGroupoid.mk w) := by
  subst z
  obtain rfl := p.source.symm.trans ((hp 1).symm.trans p.target)
  erw [map_mk_eq_eqToHom (classifyingSpaceLocalSystem k D) p hp, eqToHom_refl, Category.comp_id]
  exact φ.classifyingSpaceLocalSystemIsoOfRepresentation_inv_app_mapOver ξ

/-- Transport along any pointed homotopy between the composites `Bφ ∘ c` and `d ∘ f`
identifies the two ways to map the local system on `X` into the pullback from `BH`. -/
theorem ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality_over
    (K : (φ.classifyingSpaceMap.comp c).HomotopyRel (d.comp f) {x}) :
    ((ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom ≫
        (pullback (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G)) c).map
          (φ.classifyingSpaceLocalSystemMapOver k ξ) ≫
        (pullbackCompIso (X := TopCat.of X) (Y := TopCat.of (classifyingSpace G))
          (Z := TopCat.of (classifyingSpace H)) c φ.classifyingSpaceMap).inv.app
          (classifyingSpaceLocalSystem k D)) ≫
      (pullbackHomotopyIso (X := TopCat.of X) (Y := TopCat.of (classifyingSpace H))
        K.toHomotopy).hom.app
        (classifyingSpaceLocalSystem k D) =
    φ.ofRepresentationMapOver (X := TopCat.of X) (Y := TopCat.of Y)
        Ψ.toMonoidHom Ψ'.toMonoidHom hf hφ ξ ≫
      (pullback (X := TopCat.of X) (Y := TopCat.of Y) f).map
        (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ' hd hdΨ D).hom ≫
      (pullbackCompIso (X := TopCat.of X) (Y := TopCat.of Y)
        (Z := TopCat.of (classifyingSpace H)) f d).inv.app
        (classifyingSpaceLocalSystem k D) := by
  refine Groupoid.natTrans_ext (FundamentalGroupoid.nonempty_hom
    (X := TopCat.of X) (FundamentalGroupoid.mk x)) ?_
  simp only [NatTrans.comp_app, pullback_map_app, pullbackCompIso_inv_app_app,
    pullbackHomotopyIso_hom_app_app]
  subst y
  -- The image of the base point in each groupoid is definitionally the point of the
  -- image space, and the iterated pullback fibres are definitionally those image fibres.
  erw [Category.comp_id, Category.comp_id,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk Ψ hc hcΨ A,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk Ψ' hd hdΨ D,
    MonoidHom.ofRepresentationMapOver_app_mk (X := TopCat.of X) (Y := TopCat.of Y)
      φ Ψ.toMonoidHom Ψ'.toMonoidHom rfl hφ ξ]
  exact mapOver_comp_constant_path ξ hc (K.toHomotopy.evalAt x)
    fun t ↦ (K.eq_fst t rfl).trans (K.eq_fst 0 rfl).symm

variable [T2Space X] [Topology.CWComplex (Set.univ : Set X)]

/-- The two routes from the twisted chains of `X` to those of `BH` are chain homotopic. -/
theorem nonempty_twistedChainComplexHomotopy_classifyingSpaceMap :
    Nonempty (Homotopy
      (twistedChainComplexCoefficientMap
          (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ hc hcΨ A).hom ≫
        twistedChainComplexMap (TopCat.ofHom c) (classifyingSpaceLocalSystem k A) ≫
        twistedChainComplexCoefficientMap (φ.classifyingSpaceLocalSystemMapOver k ξ) ≫
        twistedChainComplexMap (TopCat.ofHom φ.classifyingSpaceMap)
          (classifyingSpaceLocalSystem k D))
      (twistedChainComplexCoefficientMap
          (φ.ofRepresentationMapOver (X := TopCat.of X) (Y := TopCat.of Y)
            Ψ.toMonoidHom Ψ'.toMonoidHom hf hφ ξ) ≫
        twistedChainComplexMap (TopCat.ofHom f)
          (ofRepresentation (X := TopCat.of Y) y (D.ρ.comp Ψ'.toMonoidHom)) ≫
        twistedChainComplexCoefficientMap
          (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem Ψ' hd hdΨ D).hom ≫
        twistedChainComplexMap (TopCat.ofHom d) (classifyingSpaceLocalSystem k D))) := by
  have h : (φ.classifyingSpaceMap.comp c).HomotopicRel (d.comp f) {x} := by
    refine homotopicRel_of_classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_eq
      (by rw [ContinuousMap.comp_apply, hc, φ.classifyingSpaceMap_basepoint])
      (by rw [ContinuousMap.comp_apply, hf, hd]) fun a ↦ ?_
    rw [← mapOfEq_comp _ _ hc φ.classifyingSpaceMap_basepoint, ← mapOfEq_comp _ _ hf hd,
      MonoidHom.classifyingSpaceFundamentalGroupMulEquiv_mapOfEq, hcΨ, hdΨ, hφ]
  obtain ⟨K⟩ := h
  exact TopCat.Homotopy.nonempty_twistedChainComplexHomotopy_square
    (a := TopCat.ofHom c) (b := TopCat.ofHom φ.classifyingSpaceMap)
    (c := TopCat.ofHom f) (d := TopCat.ofHom d) K.toHomotopy _ _ _ _
    (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_naturality_over
      Ψ Ψ' hc hcΨ hd hdΨ hf hφ ξ K)

namespace IsAspherical

/-- The twisted homology comparisons carry pushforward along a pointed map with coefficient
map `ξ` to the change of group and coefficients `groupHomology.map φ ξ`. -/
@[reassoc]
theorem twistedHomologyIsoGroupHomology_hom_naturality_over (n : ℕ) :
    twistedHomologyCoefficientMap
        (φ.ofRepresentationMapOver (X := TopCat.of X) (Y := TopCat.of Y)
          Ψ.toMonoidHom Ψ'.toMonoidHom hf hφ ξ) n ≫
      twistedHomologyMap (TopCat.ofHom f)
        (ofRepresentation (X := TopCat.of Y) y (D.ρ.comp Ψ'.toMonoidHom)) n ≫
      (hY.twistedHomologyIsoGroupHomology Ψ' hd hdΨ D n).hom =
    (hX.twistedHomologyIsoGroupHomology Ψ hc hcΨ A n).hom ≫ groupHomology.map φ ξ n := by
  obtain ⟨K⟩ := nonempty_twistedChainComplexHomotopy_classifyingSpaceMap
    Ψ Ψ' hc hcΨ hd hdΨ hf hφ ξ
  have h := K.homologyMap_eq n
  simp only [HomologicalComplex.homologyMap_comp] at h
  rw [twistedHomologyIsoGroupHomology_hom, twistedHomologyIsoGroupHomology_hom,
    Category.assoc, Category.assoc,
    ← φ.classifyingSpaceTwistedHomologyIsoGroupHomology_hom_naturality,
    MonoidHom.classifyingSpaceTwistedHomologyMap_def]
  -- Coefficient change and pushforward are the homology maps of the corresponding chain maps.
  exact (reassoc_of% h.symm) _

/-- The inverse homology comparisons carry the change of group and coefficients to
the map induced by `f` and `ξ`. -/
@[reassoc]
theorem twistedHomologyIsoGroupHomology_inv_naturality_over (n : ℕ) :
    groupHomology.map φ ξ n ≫ (hY.twistedHomologyIsoGroupHomology Ψ' hd hdΨ D n).inv =
      (hX.twistedHomologyIsoGroupHomology Ψ hc hcΨ A n).inv ≫
        twistedHomologyCoefficientMap
          (φ.ofRepresentationMapOver (X := TopCat.of X) (Y := TopCat.of Y)
            Ψ.toMonoidHom Ψ'.toMonoidHom hf hφ ξ) n ≫
        twistedHomologyMap (TopCat.ofHom f)
          (ofRepresentation (X := TopCat.of Y) y (D.ρ.comp Ψ'.toMonoidHom)) n := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc,
    hX.twistedHomologyIsoGroupHomology_hom_naturality_over hY Ψ Ψ' hc hcΨ hd hdΨ hf hφ ξ,
    Iso.inv_hom_id_assoc]

variable (N : Type u) [AddCommGroup N] [Module k N]

/-- The inverse twisted cohomology comparisons carry change of group and precomposition
with `ξ` to pullback along the pointed map with that coefficient map. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_inv_naturality_over (n : ℕ) :
    groupCohomology.map φ (φ.ihomTrivialPrecomp N ξ) n ≫
        (hX.twistedCohomologyIsoGroupCohomology Ψ hc hcΨ A N n).inv =
      (hY.twistedCohomologyIsoGroupCohomology Ψ' hd hdΨ D N n).inv ≫
        twistedCohomologyMap k (ModuleCat.of k N) (TopCat.ofHom f)
          (ofRepresentation (X := TopCat.of Y) y (D.ρ.comp Ψ'.toMonoidHom)) n ≫
        twistedCohomologyCoefficientMap k (ModuleCat.of k N)
          (φ.ofRepresentationMapOver (X := TopCat.of X) (Y := TopCat.of Y)
            Ψ.toMonoidHom Ψ'.toMonoidHom hf hφ ξ) n := by
  obtain ⟨K⟩ := nonempty_twistedChainComplexHomotopy_classifyingSpaceMap
    Ψ Ψ' hc hcΨ hd hdΨ hf hφ ξ
  have h := (K.linearYonedaFunctorMap k (ModuleCat.of k N)).homologyMap_eq n
  simp only [op_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp, Category.assoc] at h
  rw [twistedCohomologyIsoGroupCohomology_inv, twistedCohomologyIsoGroupCohomology_inv,
    MonoidHom.classifyingSpaceTwistedCohomologyIsoGroupCohomology_inv_naturality_assoc,
    MonoidHom.classifyingSpaceTwistedCohomologyMap_def]
  simp only [Category.assoc]
  -- Twisted cohomology maps are induced by applying linear Yoneda to the chain maps.
  exact congrArg (_ ≫ ·) h

/-- Pullback and coefficient change on twisted cohomology correspond to restriction
and precomposition on group cohomology. -/
@[reassoc]
theorem twistedCohomologyIsoGroupCohomology_hom_naturality_over (n : ℕ) :
    twistedCohomologyMap k (ModuleCat.of k N) (TopCat.ofHom f)
        (ofRepresentation (X := TopCat.of Y) y (D.ρ.comp Ψ'.toMonoidHom)) n ≫
      twistedCohomologyCoefficientMap k (ModuleCat.of k N)
        (φ.ofRepresentationMapOver (X := TopCat.of X) (Y := TopCat.of Y)
          Ψ.toMonoidHom Ψ'.toMonoidHom hf hφ ξ) n ≫
      (hX.twistedCohomologyIsoGroupCohomology Ψ hc hcΨ A N n).hom =
    (hY.twistedCohomologyIsoGroupCohomology Ψ' hd hdΨ D N n).hom ≫
      groupCohomology.map φ (φ.ihomTrivialPrecomp N ξ) n := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv,
    Category.assoc]
  exact (hX.twistedCohomologyIsoGroupCohomology_inv_naturality_over hY Ψ Ψ' hc hcΨ hd hdΨ
    hf hφ ξ N n).symm

variable {c' : C(X, classifyingSpace G)} (hc' : c' x = classifyingSpaceBasepoint G)
  (hc'Ψ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c' hc' a) = Ψ a)
  (A : Rep.{u} k G)

/-- For a fixed identification of the fundamental group the twisted homology comparison
is independent of the pointed map to Milnor's model. -/
theorem twistedHomologyIsoGroupHomology_eq (n : ℕ) :
    hX.twistedHomologyIsoGroupHomology Ψ hc hcΨ A n =
      hX.twistedHomologyIsoGroupHomology Ψ hc' hc'Ψ A n := by
  have h := hX.twistedHomologyIsoGroupHomology_hom_naturality_over hX Ψ Ψ hc hcΨ hc' hc'Ψ
    (f := ContinuousMap.id X) rfl (φ := MonoidHom.id G) (D := A)
    (fun a ↦ congrArg Ψ (mapOfEq_id rfl a)) (𝟙 A) n
  rw [groupHomology.map_id, Category.comp_id, MonoidHom.ofRepresentationMapOver_id] at h
  -- TopCat.ofHom of the identity is definitionally the categorical identity.
  erw [twistedHomologyMap_id, ← twistedHomologyCoefficientMap_comp_assoc] at h
  erw [Iso.inv_hom_id_app, twistedHomologyCoefficientMap_id, Category.id_comp] at h
  exact Iso.ext h.symm

/-- For a fixed identification of the fundamental group the twisted cohomology comparison
is independent of the pointed map to Milnor's model. -/
theorem twistedCohomologyIsoGroupCohomology_eq (n : ℕ) :
    hX.twistedCohomologyIsoGroupCohomology Ψ hc hcΨ A N n =
      hX.twistedCohomologyIsoGroupCohomology Ψ hc' hc'Ψ A N n := by
  have h := hX.twistedCohomologyIsoGroupCohomology_hom_naturality_over hX Ψ Ψ hc hcΨ hc' hc'Ψ
    (f := ContinuousMap.id X) rfl (φ := MonoidHom.id G) (D := A)
    (fun a ↦ congrArg Ψ (mapOfEq_id rfl a)) (𝟙 A) N n
  rw [MonoidHom.ihomTrivialPrecomp_id, groupCohomology.map_id, Category.comp_id,
    MonoidHom.ofRepresentationMapOver_id] at h
  -- TopCat.ofHom of the identity is definitionally the categorical identity.
  erw [twistedCohomologyMap_id, ← twistedCohomologyCoefficientMap_comp_assoc] at h
  erw [Iso.inv_hom_id_app, twistedCohomologyCoefficientMap_id, Category.id_comp] at h
  exact Iso.ext h

end IsAspherical

section Milnor

variable (h : IsAspherical (classifyingSpace G) (classifyingSpaceBasepoint G))
  (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N]
  {e : C(classifyingSpace G, classifyingSpace G)}
  (he : e (classifyingSpaceBasepoint G) = classifyingSpaceBasepoint G)
  (heΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq e he a) =
    classifyingSpaceFundamentalGroupMulEquiv G a)

/-- For the identity comparison of Milnor's model the map to the pulled-back system is
the inverse of the monodromy identification, up to the identity pullback isomorphism. -/
@[simp, reassoc]
theorem ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_id_comp :
    (ofRepresentationIsoPullbackClassifyingSpaceLocalSystem
        (classifyingSpaceFundamentalGroupMulEquiv G) (c := ContinuousMap.id _)
        (ContinuousMap.id_apply _) (fun a ↦ by rw [mapOfEq_id]) A).hom ≫
      (pullbackIdIso (TopCat.of (classifyingSpace G))).hom.app (classifyingSpaceLocalSystem k A) =
    (classifyingSpaceLocalSystemIsoOfRepresentation k A).inv := by
  refine Groupoid.natTrans_ext (FundamentalGroupoid.nonempty_hom
    (X := TopCat.of (classifyingSpace G)) (FundamentalGroupoid.mk (classifyingSpaceBasepoint G))) ?_
  rw [NatTrans.comp_app, pullbackIdIso_hom_app_app]
  -- The identity pullback has the same fibre at the base point.
  erw [Category.comp_id, ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_app_mk]
  rfl

namespace IsAspherical

/-- On Milnor's model the twisted homology comparison agrees with the comparison from
the orbit cover after identifying the representation system with the associated system. -/
@[simp]
theorem twistedHomologyIsoGroupHomology_classifyingSpace (n : ℕ) :
    h.twistedHomologyIsoGroupHomology (classifyingSpaceFundamentalGroupMulEquiv G) he heΨ A n =
      (twistedHomologyCoefficientIso (classifyingSpaceLocalSystemIsoOfRepresentation k A) n).symm ≪≫
        classifyingSpaceTwistedHomologyIsoGroupHomology k A n := by
  rw [h.twistedHomologyIsoGroupHomology_eq _ he heΨ (c' := ContinuousMap.id _)
    (ContinuousMap.id_apply _) (fun a ↦ by rw [mapOfEq_id])]
  ext1
  rw [twistedHomologyIsoGroupHomology_hom, Iso.trans_hom, Iso.symm_hom,
    twistedHomologyCoefficientIso_inv]
  -- The map of the identity has source bundled using TopCat.ofHom.
  erw [twistedHomologyMap_id, ← twistedHomologyCoefficientMap_comp_assoc,
    ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_id_comp]

/-- On Milnor's model the twisted cohomology comparison agrees with the comparison from
the orbit cover after identifying the representation system with the associated system. -/
@[simp]
theorem twistedCohomologyIsoGroupCohomology_classifyingSpace (n : ℕ) :
    h.twistedCohomologyIsoGroupCohomology (classifyingSpaceFundamentalGroupMulEquiv G)
        he heΨ A N n =
      twistedCohomologyCoefficientIso k (ModuleCat.of k N)
        (classifyingSpaceLocalSystemIsoOfRepresentation k A) n ≪≫
        classifyingSpaceTwistedCohomologyIsoGroupCohomology k A N n := by
  rw [h.twistedCohomologyIsoGroupCohomology_eq _ he heΨ N (c' := ContinuousMap.id _)
    (ContinuousMap.id_apply _) (fun a ↦ by rw [mapOfEq_id])]
  apply Iso.ext_inv
  rw [twistedCohomologyIsoGroupCohomology_inv, Iso.trans_inv,
    twistedCohomologyCoefficientIso_inv]
  rw [← ofRepresentationIsoPullbackClassifyingSpaceLocalSystem_hom_id_comp A,
    twistedCohomologyCoefficientMap_comp]
  -- The map of the identity has source bundled using TopCat.ofHom.
  erw [twistedCohomologyMap_id k (ModuleCat.of k N) (classifyingSpaceLocalSystem k A)]

end IsAspherical

end Milnor

end TauCeti
