/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Separated
public import TauCeti.AlgebraicGeometry.Sites.Etale.Rigid.GeometricallyPointed
public import TauCeti.AlgebraicGeometry.Sites.Etale.Rigid.Neighborhood

/-!
# Rigid étale covers

A rigid cover of a scheme with a family of geometric points `xᵢ : Spec Ωᵢ ⟶ X` consists of a rigid
neighbourhood `Uᵢ` of each `xᵢ`: a connected scheme, étale and separated over `X`, with a chosen
lift of `xᵢ` (`TauCeti.AlgebraicGeometry.RigidCover`). Its total space is the disjoint union
`∐ᵢ Uᵢ`, which is étale and separated over `X`, and surjective as soon as the geometric points
meet every point of `X`. No finiteness is asked of the family, and the total space has one
connected component for each geometric point
(`TauCeti.AlgebraicGeometry.RigidCover.connectedComponentsTotalEquiv`), even when several pieces
have the same underlying scheme.

Rigid covers are the building blocks of the étale topological type because their maps are unique.
Over a morphism `F` of schemes with families of geometric points there is at most one map between
two rigid covers (`TauCeti.AlgebraicGeometry.RigidCover.HomOver`). On connected components of the
total spaces it is the map of indices of `F`. Over a locally Noetherian scheme:

* the rigid covers form a cofiltered preorder, as a product of the cofiltered preorders of rigid
  neighbourhoods;
* rigid covers pull back along `F`, one geometric point of the source at a time
  (`TauCeti.AlgebraicGeometry.RigidCover.pullback`), with the universal property
  `TauCeti.AlgebraicGeometry.RigidCover.pullbackHomEquiv` and compatibly with identities and
  composition (`TauCeti.AlgebraicGeometry.RigidCover.pullbackId`,
  `TauCeti.AlgebraicGeometry.RigidCover.pullbackComp`).

Replacing the fields of the geometric points by larger separably closed fields does not change the
category of rigid covers (`TauCeti.AlgebraicGeometry.RigidCover.extendEquivalence`).

The rigid pullback differs from the base change of the total space. It is indexed by the geometric
points of the source, and may repeat a component of the base change.

## References

* D. C. Isaksen, *Étale realization on the 𝔸¹-homotopy theory of schemes*, Adv. Math. 184
  (2004), Definitions 5.1 and 5.3 and Proposition 5.5.
* E. M. Friedlander, *Étale homotopy of simplicial schemes*, Annals of Mathematics Studies 104
  (1982), Chapter 4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : GeometricallyPointedScheme.{u}}

/-- A rigid étale cover of a scheme with a family of geometric points: a rigid neighbourhood of
each geometric point of the family. Morphisms are families of point-preserving maps over the
scheme. -/
abbrev RigidCover (X : GeometricallyPointedScheme.{u}) : Type (u + 1) :=
  ∀ i, RigidNeighborhood (X.point i)

namespace RigidCover

/-- The category of rigid covers is a preorder. -/
instance : Quiver.IsThin (RigidCover X) := fun U V ↦
  inferInstanceAs (Subsingleton (∀ i, U i ⟶ V i))

/-! ### Maps over a morphism of the bases -/

/-- A map of rigid covers over a morphism `F : X ⟶ Y`: for each geometric point `xᵢ` of `X`, a
point-preserving map from the piece at `xᵢ` to the piece at the geometric point of `Y`
corresponding to it. -/
@[expose]
def HomOver (F : X ⟶ Y) (U : RigidCover X) (V : RigidCover Y) : Type u :=
  ∀ i, (U i).HomOver F.base (F.field i) (V (F.index i))

namespace HomOver

variable {F : X ⟶ Y} {G : Y ⟶ Z} {U : RigidCover X} {V : RigidCover Y} {W : RigidCover Z}

/-- **Rigidity.** There is at most one map of rigid covers over a given morphism. -/
instance : Subsingleton (HomOver F U V) :=
  inferInstanceAs (Subsingleton (∀ i, (U i).HomOver F.base (F.field i) (V (F.index i))))

/-- Composition of maps of rigid covers, over the composite of the morphisms of the bases. -/
noncomputable def comp (a : HomOver F U V) (b : HomOver G V W) : HomOver (F ≫ G) U W :=
  fun i ↦ (a i).comp (b (F.index i))

@[simp]
theorem comp_apply (a : HomOver F U V) (b : HomOver G V W) (i : X.ι) :
    a.comp b i = (a i).comp (b (F.index i)) :=
  (rfl)

/-- A morphism of rigid covers of `X`, as a map over the identity of `X`. -/
noncomputable def ofHom {U V : RigidCover X} (a : U ⟶ V) : HomOver (𝟙 X) U V :=
  fun i ↦ a i

@[simp]
theorem ofHom_apply_left {U V : RigidCover X} (a : U ⟶ V) (i : X.ι) :
    (ofHom a i).left = (a i).left :=
  (rfl)

end HomOver

/-! ### The total space -/

section Total

variable (U : RigidCover X)

/-- The total space of a rigid cover, the disjoint union of its pieces. -/
noncomputable def total : Scheme.{u} :=
  ∐ fun i ↦ (U i).left

/-- The inclusion of a piece of a rigid cover into the total space. -/
noncomputable def ι (i : X.ι) : (U i).left ⟶ U.total :=
  Sigma.ι (fun i ↦ (U i).left) i

instance (i : X.ι) : IsOpenImmersion (U.ι i) :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun i ↦ (U i).left) i))

/-- If there is at most one geometric point, the total space of a rigid cover is the piece at any
geometric point. -/
instance isIso_ι [Subsingleton X.ι] (i : X.ι) : IsIso (U.ι i) := by
  have := uniqueOfSubsingleton i
  obtain rfl := Subsingleton.elim i default
  rw [ι, ← coproductUniqueIso_inv]
  exact Iso.isIso_inv _

variable {U} in
/-- The morphism out of the total space of a rigid cover given by a morphism out of each piece. -/
noncomputable def totalDesc {T : Scheme.{u}} (f : ∀ i, (U i).left ⟶ T) : U.total ⟶ T :=
  Sigma.desc f

variable {U} in
@[reassoc (attr := simp)]
theorem ι_totalDesc {T : Scheme.{u}} (f : ∀ i, (U i).left ⟶ T) (i : X.ι) :
    U.ι i ≫ totalDesc f = f i :=
  Sigma.ι_comp_desc _ _

/-- The structure morphism of the total space of a rigid cover. -/
noncomputable def totalHom : U.total ⟶ X.scheme :=
  totalDesc fun i ↦ (U i).hom

@[reassoc (attr := simp)]
theorem ι_totalHom (i : X.ι) : U.ι i ≫ U.totalHom = (U i).hom :=
  ι_totalDesc _ _

variable {U} in
/-- Morphisms out of the total space are determined on the pieces. -/
@[ext]
theorem total_hom_ext {T : Scheme.{u}} {f g : U.total ⟶ T} (h : ∀ i, U.ι i ≫ f = U.ι i ≫ g) :
    f = g :=
  Sigma.hom_ext _ _ h

/-- Every point of the total space lies in some piece. -/
theorem exists_ι_apply_eq (x : U.total) : ∃ i y, U.ι i y = x :=
  sigmaι_jointly_surjective _ x

instance etale_totalHom : Etale U.totalHom :=
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance

instance isSeparated_totalHom : IsSeparated U.totalHom :=
  isSeparated_sigmaDesc fun i ↦ (U i).hom

/-- If the geometric points of `X` meet every point, the images of the pieces of a rigid cover
cover `X`. -/
theorem iUnion_range_hom (hX : X.PointsSurjective) : ⋃ i, Set.range (U i).hom = Set.univ := by
  refine Set.iUnion_eq_univ_iff.mpr fun x ↦ ?_
  obtain ⟨i, hi⟩ := GeometricallyPointedScheme.pointsSurjective_iff.mp hX x
  exact ⟨i, (U i).lift default, (congr($((U i).lift_hom) default)).trans hi⟩

/-- **A rigid cover is a covering.** If the geometric points of `X` meet every point, the pieces of
a rigid cover generate a covering sieve of `X` for the small étale topology. -/
theorem ofArrows_mem_smallEtaleTopology (hX : X.PointsSurjective) :
    Sieve.ofArrows (fun i ↦ Scheme.Etale.mk (U i).hom)
      (fun i ↦ (MorphismProperty.Over.homMk (U i).hom (Category.comp_id _) :
        Scheme.Etale.mk (U i).hom ⟶ Scheme.Etale.mk (𝟙 X.scheme))) ∈
      Scheme.smallEtaleTopology X.scheme (Scheme.Etale.mk (𝟙 X.scheme)) :=
  (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr (U.iUnion_range_hom hX)

/-- If the geometric points of `X` meet every point, the total space of a rigid cover maps onto
`X`. -/
theorem surjective_totalHom (hX : X.PointsSurjective) : Surjective U.totalHom :=
  Surjective.sigmaDesc_of_union_range_eq_univ (U.iUnion_range_hom hX)

/-- **A rigid cover has one connected component for each geometric point.** -/
noncomputable def connectedComponentsTotalEquiv : ConnectedComponents U.total ≃ X.ι :=
  connectedComponentsSigmaEquiv fun i ↦ (U i).left

@[simp]
theorem connectedComponentsTotalEquiv_mk_ι (i : X.ι) (x : (U i).left) :
    U.connectedComponentsTotalEquiv (.mk (U.ι i x)) = i :=
  connectedComponentsSigmaEquiv_mk_ι (fun i ↦ (U i).left) i x

namespace HomOver

variable {U} {F : X ⟶ Y} {G : Y ⟶ Z} {V : RigidCover Y} {W : RigidCover Z}

/-- The morphism of total spaces induced by a map of rigid covers. -/
noncomputable def total (a : HomOver F U V) : U.total ⟶ V.total :=
  Sigma.map' F.index fun i ↦ (a i).left

@[reassoc (attr := simp)]
theorem ι_total (a : HomOver F U V) (i : X.ι) :
    U.ι i ≫ a.total = (a i).left ≫ V.ι (F.index i) :=
  Sigma.ι_comp_map' _ _ _

@[reassoc (attr := simp)]
theorem total_totalHom (a : HomOver F U V) : a.total ≫ V.totalHom = U.totalHom ≫ F.base := by
  ext1 i
  simp

@[simp]
theorem total_ofHom_id (U : RigidCover X) : (ofHom (𝟙 U)).total = 𝟙 U.total :=
  (congrArg (Sigma.map' id) (funext fun i ↦ RigidNeighborhood.id_left (U i))).trans
    Sigma.map'_id_id

@[simp, reassoc]
theorem total_ofHom_comp {U V W : RigidCover X} (a : U ⟶ V) (b : V ⟶ W) :
    (ofHom (a ≫ b)).total = (ofHom a).total ≫ (ofHom b).total := by
  unfold total RigidCover.total
  rw [Sigma.map'_comp_map']
  exact congrArg (Sigma.map' id) (funext fun i ↦ RigidNeighborhood.comp_left (a i) (b i))

@[simp, reassoc]
theorem total_comp (a : HomOver F U V) (b : HomOver G V W) :
    (a.comp b).total = a.total ≫ b.total := by
  unfold total RigidCover.total
  rw [Sigma.map'_comp_map']
  exact congrArg (Sigma.map' (G.index ∘ F.index))
    (funext fun i ↦ RigidNeighborhood.HomOver.comp_left (a i) (b (F.index i)))

/-- On connected components of the total spaces, a map of rigid covers is the map of indices of
geometric points. -/
@[simp]
theorem connectedComponentsTotalEquiv_mk_total (a : HomOver F U V) (x : U.total) :
    V.connectedComponentsTotalEquiv (.mk (a.total x)) =
      F.index (U.connectedComponentsTotalEquiv (.mk x)) := by
  obtain ⟨i, y, rfl⟩ := U.exists_ι_apply_eq x
  rw [← Scheme.Hom.comp_apply, ι_total, Scheme.Hom.comp_apply,
    connectedComponentsTotalEquiv_mk_ι, connectedComponentsTotalEquiv_mk_ι]

end HomOver

end Total

/-! ### Rigid pullback -/

section Pullback

variable [IsLocallyNoetherian X.scheme]

/-- **Rigid pullback.** The rigid pullback of a rigid cover of `Y` along `F : X ⟶ Y`. Its piece at
the geometric point `xᵢ` of `X` is the component of `U_{F(i)} ×_Y X` through the pair of the chosen
lift and `xᵢ`. -/
@[expose]
noncomputable def pullback (F : X ⟶ Y) : RigidCover Y ⥤ RigidCover X :=
  Functor.pi' fun i ↦ Pi.eval _ (F.index i) ⋙
    RigidNeighborhood.pullbackFunctor F.base (F.field i) (F.w i)

@[simp]
theorem pullback_obj_apply (F : X ⟶ Y) (U : RigidCover Y) (i : X.ι) :
    (pullback F).obj U i = (U (F.index i)).pullback F.base (F.field i) (F.w i) :=
  (rfl)

@[simp]
theorem pullback_map_apply (F : X ⟶ Y) {U V : RigidCover Y} (a : U ⟶ V) (i : X.ι) :
    (pullback F).map a i =
      (RigidNeighborhood.pullbackFunctor F.base (F.field i) (F.w i)).map (a (F.index i)) :=
  (rfl)

/-- The projection from the rigid pullback of a rigid cover to the cover. -/
noncomputable def pullbackProj (F : X ⟶ Y) (U : RigidCover Y) :
    HomOver F ((pullback F).obj U) U :=
  fun i ↦ (U (F.index i)).pullbackProj F.base (F.field i) (F.w i)

@[simp]
theorem pullbackProj_apply (F : X ⟶ Y) (U : RigidCover Y) (i : X.ι) :
    pullbackProj F U i = (U (F.index i)).pullbackProj F.base (F.field i) (F.w i) :=
  (rfl)

/-- The projections from the total spaces of rigid pullbacks are natural in the rigid cover. -/
@[reassoc (attr := simp)]
theorem total_pullback_map_pullbackProj (F : X ⟶ Y) {U V : RigidCover Y} (a : U ⟶ V) :
    (HomOver.ofHom ((pullback F).map a)).total ≫ (pullbackProj F V).total =
      (pullbackProj F U).total ≫ (HomOver.ofHom a).total := by
  ext1 i
  simp only [HomOver.ι_total_assoc, HomOver.ι_total, HomOver.ofHom_apply_left, pullback_map_apply,
    pullbackProj_apply]
  exact RigidNeighborhood.pullbackFunctor_map_left_pullbackProj_assoc F.base (F.field i) (F.w i)
    (a (F.index i)) (V.ι (F.index i))

/-- **Universal property of the rigid pullback.** For `G : Z ⟶ X` and `F : X ⟶ Y`, maps of rigid
covers `V ⟶ U` over `G ≫ F` are the maps from `V` to the rigid pullback of `U` over `G`. -/
noncomputable def pullbackHomEquiv (F : X ⟶ Y) (G : Z ⟶ X) (V : RigidCover Z) (U : RigidCover Y) :
    HomOver G V ((pullback F).obj U) ≃ HomOver (G ≫ F) V U :=
  Equiv.piCongrRight fun i ↦ (U (F.index (G.index i))).pullbackHomEquiv F.base
    (F.field (G.index i)) (F.w (G.index i)) (G.w i)

@[simp]
theorem pullbackHomEquiv_apply (F : X ⟶ Y) (G : Z ⟶ X) (V : RigidCover Z) (U : RigidCover Y)
    (a : HomOver G V ((pullback F).obj U)) :
    pullbackHomEquiv F G V U a = a.comp (pullbackProj F U) :=
  Subsingleton.elim _ _

@[simp]
theorem pullbackHomEquiv_symm_apply (F : X ⟶ Y) (G : Z ⟶ X) (V : RigidCover Z) (U : RigidCover Y)
    (b : HomOver (G ≫ F) V U) (i : Z.ι) :
    (pullbackHomEquiv F G V U).symm b i =
      ((U (F.index (G.index i))).pullbackHomEquiv F.base (F.field (G.index i)) (F.w (G.index i))
        (G.w i)).symm (b i) :=
  (rfl)

/-- On total spaces, the map to a rigid pullback given by the universal property is a lift along
the projection. -/
@[reassoc (attr := simp)]
theorem total_pullbackHomEquiv_symm_pullbackProj (F : X ⟶ Y) (G : Z ⟶ X) (V : RigidCover Z)
    (U : RigidCover Y) (b : HomOver (G ≫ F) V U) :
    ((pullbackHomEquiv F G V U).symm b).total ≫ (pullbackProj F U).total = b.total := by
  rw [← HomOver.total_comp, ← pullbackHomEquiv_apply, Equiv.apply_symm_apply]

/-- Rigid pullback along the identity is the identity. -/
noncomputable def pullbackId : pullback (𝟙 X) ≅ 𝟭 (RigidCover X) :=
  NatIso.ofComponents
    (fun U ↦ Pi.isoMk fun i ↦ RigidNeighborhood.pullbackId.app (U i))
    (by intros; exact Subsingleton.elim _ _)

@[simp]
theorem pullbackId_hom_app_apply (U : RigidCover X) (i : X.ι) :
    pullbackId.hom.app U i = RigidNeighborhood.pullbackId.hom.app (U i) :=
  (rfl)

@[simp]
theorem pullbackId_inv_app_apply (U : RigidCover X) (i : X.ι) :
    pullbackId.inv.app U i = RigidNeighborhood.pullbackId.inv.app (U i) :=
  (rfl)

/-- On total spaces, the comparison of the rigid pullback along the identity with the identity is
the projection. -/
@[simp]
theorem total_pullbackId_hom_app (U : RigidCover X) :
    (HomOver.ofHom (pullbackId.hom.app U)).total = (pullbackProj (𝟙 X) U).total :=
  congrArg HomOver.total (Subsingleton.elim _ _)

/-- On total spaces, the inverse comparison for the identity is a section of the projection. -/
@[reassoc (attr := simp)]
theorem total_pullbackId_inv_app_pullbackProj (U : RigidCover X) :
    (HomOver.ofHom (pullbackId.inv.app U)).total ≫ (pullbackProj (𝟙 X) U).total = 𝟙 U.total := by
  rw [← total_pullbackId_hom_app, ← HomOver.total_ofHom_comp, Iso.inv_hom_id_app]
  exact HomOver.total_ofHom_id U

/-- **Iterated rigid pullback.** Rigid pullback along a composite is the composite of the rigid
pullbacks. -/
noncomputable def pullbackComp [IsLocallyNoetherian Z.scheme] (G : Z ⟶ X) (F : X ⟶ Y) :
    pullback (G ≫ F) ≅ pullback F ⋙ pullback G :=
  let e (i : Z.ι) := RigidNeighborhood.pullbackComp F.base (F.field (G.index i)) (F.w (G.index i))
    G.base (G.field i) (G.w i)
  NatIso.ofComponents
    (fun U ↦ Pi.isoMk fun i ↦ (e i).app (U (F.index (G.index i))))
    (by intros; exact Subsingleton.elim _ _)

@[simp]
theorem pullbackComp_hom_app_apply [IsLocallyNoetherian Z.scheme] (G : Z ⟶ X) (F : X ⟶ Y)
    (U : RigidCover Y) (i : Z.ι) :
    (pullbackComp G F).hom.app U i =
      (RigidNeighborhood.pullbackComp F.base (F.field (G.index i)) (F.w (G.index i))
        G.base (G.field i) (G.w i)).hom.app (U (F.index (G.index i))) :=
  (rfl)

@[simp]
theorem pullbackComp_inv_app_apply [IsLocallyNoetherian Z.scheme] (G : Z ⟶ X) (F : X ⟶ Y)
    (U : RigidCover Y) (i : Z.ι) :
    (pullbackComp G F).inv.app U i =
      (RigidNeighborhood.pullbackComp F.base (F.field (G.index i)) (F.w (G.index i))
        G.base (G.field i) (G.w i)).inv.app (U (F.index (G.index i))) :=
  (rfl)

/-- On total spaces, the comparison of the rigid pullback along a composite with the iterated rigid
pullback, followed by the two projections, is the projection. -/
@[reassoc (attr := simp)]
theorem total_pullbackComp_hom_app_pullbackProj [IsLocallyNoetherian Z.scheme] (G : Z ⟶ X)
    (F : X ⟶ Y) (U : RigidCover Y) :
    (HomOver.ofHom ((pullbackComp G F).hom.app U)).total ≫
        (pullbackProj G ((pullback F).obj U)).total ≫ (pullbackProj F U).total =
      (pullbackProj (G ≫ F) U).total := by
  ext1 i
  simp only [HomOver.ι_total_assoc, HomOver.ι_total, HomOver.ofHom_apply_left,
    pullbackComp_hom_app_apply, pullbackProj_apply]
  exact RigidNeighborhood.pullbackComp_hom_app_left_pullbackProj_assoc F.base _ _ G.base _ _
    (U (F.index (G.index i))) (U.ι _)

/-- On total spaces, the inverse comparison for a composite, followed by the projection, is the
composite of the two projections. -/
@[reassoc (attr := simp)]
theorem total_pullbackComp_inv_app_pullbackProj [IsLocallyNoetherian Z.scheme] (G : Z ⟶ X)
    (F : X ⟶ Y) (U : RigidCover Y) :
    (HomOver.ofHom ((pullbackComp G F).inv.app U)).total ≫ (pullbackProj (G ≫ F) U).total =
      (pullbackProj G ((pullback F).obj U)).total ≫ (pullbackProj F U).total := by
  rw [← total_pullbackComp_hom_app_pullbackProj, ← HomOver.total_ofHom_comp_assoc,
    Iso.inv_hom_id_app]
  exact (congrArg (· ≫ _) (HomOver.total_ofHom_id _)).trans (Category.id_comp _)

end Pullback

/-- **Rigid covers do not depend on the fields of the geometric points.** Replacing each geometric
point by its extension to a larger separably closed field gives an equivalent category of rigid
covers. -/
noncomputable def extendEquivalence (x : X.ι → Scheme.GeometricPoint X.scheme)
    (φ : ∀ i, x i ⟶ X.point i) :
    RigidCover X ≌ RigidCover { scheme := X.scheme, ι := X.ι, point := x } :=
  Equivalence.pi fun i ↦ RigidNeighborhood.extendEquivalence (φ i)

@[simp]
theorem extendEquivalence_functor (x : X.ι → Scheme.GeometricPoint X.scheme)
    (φ : ∀ i, x i ⟶ X.point i) :
    (extendEquivalence x φ).functor = Functor.pi fun i ↦ RigidNeighborhood.extend (φ i) := by
  simp only [extendEquivalence, Equivalence.pi_functor,
    RigidNeighborhood.extendEquivalence_functor]

end RigidCover

end TauCeti.AlgebraicGeometry
