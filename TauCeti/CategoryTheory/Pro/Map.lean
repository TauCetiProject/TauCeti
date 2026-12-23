/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Pro.Hom

/-!
# Prolongation of functors to pro-objects

A functor `G : C ⥤ D` prolongs to a functor `G.mapPro : Pro C ⥤ Pro D` between the
pro-categories, computed levelwise: the pro-object presented by a small cofiltered diagram
`F : I ⥤ C` goes to the pro-object presented by `F ⋙ G`
(`CategoryTheory.Functor.limCompMapProIso`), and constant pro-objects go to constant pro-objects
(`CategoryTheory.Functor.constCompMapProIso`). On morphisms, `G.mapPro` applies `G` to stage
representatives: by the double-limit formula a morphism `mk Y ⟶ mk Z` is a compatible family of
germs of stage maps `Y.obj i ⟶ Z.obj j`, and its image is the family of germs of their images
under `G`. The two comparison isomorphisms are compatible with the stage projections
(`CategoryTheory.Functor.limCompMapProIso_hom_app_π`), which determines `limCompMapProIso` from
`constCompMapProIso`. In particular `G.mapPro` inverts every levelwise map of diagrams whose
components `G` inverts (`CategoryTheory.Functor.isIso_mapPro_map_lim_map`).

This is how levelwise invariants of pro-objects are formed: applying the path-component functor
or a homotopy-group functor to every stage of a pro-simplicial set gives a pro-set or a pro-group,
functorially in morphisms of pro-objects, and a constant pro-object has the constant invariant.

The prolongation is functorial in `G` (`CategoryTheory.Functor.mapProIdIso`,
`CategoryTheory.Functor.mapProCompIso`), and it is faithful, full, or fully faithful when `G` is
faithful, full and faithful, or fully faithful.

The pro-category of `C` is formed with index categories in the universe of the morphisms of `C`,
so `C` and `D` share that universe here.

## Main definitions

* `CategoryTheory.Functor.mapPro G`: the prolongation `Pro C ⥤ Pro D` of `G : C ⥤ D`.
* `CategoryTheory.Functor.constCompMapProIso G`: `Pro.const ⋙ G.mapPro ≅ G ⋙ Pro.const`.
* `CategoryTheory.Functor.limCompMapProIso G`: `Pro.lim ⋙ G.mapPro ≅ (G ∘ -) ⋙ Pro.lim`.
* `CategoryTheory.Functor.mapProIdIso`, `CategoryTheory.Functor.mapProCompIso`: functoriality
  in the functor.
* `CategoryTheory.Functor.FullyFaithful.mapPro`: the prolongation of a fully faithful functor.

## References

* M. Artin and B. Mazur, *Étale homotopy*, Lecture Notes in Math. 100, Appendix, §§1–2.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, §6.1, by duality.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' u''

namespace TauCeti.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
  {E : Type u''} [Category.{v} E] (G : C ⥤ D)
  {I : Type v} [SmallCategory I] [IsCofiltered I] {J : Type v} [SmallCategory J] [IsCofiltered J]
  {K : Type v} [SmallCategory K] [IsCofiltered K] {K' : Type v} [SmallCategory K'] [IsCofiltered K']

/-! ### Prolongation on presented pro-objects -/

section Presented

variable {Y : I ⥤ C} {Z : J ⥤ C} {W : K ⥤ C} {A B : C}

/-- The image under `G` of a morphism to a constant pro-object: the stage representative
`g : Y.obj i ⟶ A` goes to `G.map g`. -/
private def mapConst (f : mk Y ⟶ const.obj A) : mk (Y ⋙ G) ⟶ const.obj (G.obj A) :=
  (homConstEquiv (Y ⋙ G) (G.obj A)).symm
    (colimMap (Functor.whiskerLeft Y.op (yonedaMap G A) :
      Y.op ⋙ yoneda.obj A ⟶ (Y ⋙ G).op ⋙ yoneda.obj (G.obj A)) (homConstEquiv Y A f))

private theorem mapConst_π_comp_const_map {i : I} (g : Y.obj i ⟶ A) :
    mapConst G (π Y i ≫ const.map g) = π (Y ⋙ G) i ≫ const.map (G.map g) := by
  rw [mapConst, homConstEquiv_π_comp_const_map, ← ConcreteCategory.comp_apply, ι_colimMap]
  -- The stage component of `whiskerLeft Y.op (yonedaMap G A)` is `G.map`.
  exact homConstEquiv_symm_ι (Y ⋙ G) (G.map g)

private theorem mapConst_comp_const_map (f : mk Y ⟶ const.obj A) (h : A ⟶ B) :
    mapConst G (f ≫ const.map h) = mapConst G f ≫ const.map (G.map h) := by
  obtain ⟨i, g, rfl⟩ := exists_π_comp_const_map_eq Y f
  rw [Category.assoc, ← const.map_comp, mapConst_π_comp_const_map, mapConst_π_comp_const_map,
    G.map_comp, const.map_comp, Category.assoc]

/-- The image under `G` of a morphism of presented pro-objects, assembled from the images of its
stages `f ≫ π Z j`. -/
private def mapHom (f : mk Y ⟶ mk Z) : mk (Y ⋙ G) ⟶ mk (Z ⋙ G) :=
  lift (F := Z ⋙ G)
    { pt := mk (Y ⋙ G)
      π :=
        { app j := mapConst G (f ≫ π Z j)
          naturality j j' b := by
            simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
              Category.id_comp, Functor.comp_map]
            rw [← mapConst_comp_const_map, Category.assoc, π_naturality] } }

private theorem mapHom_π (f : mk Y ⟶ mk Z) (j : J) :
    mapHom G f ≫ π (Z ⋙ G) j = mapConst G (f ≫ π Z j) :=
  lift_π _ j

private theorem mapConst_comp (f : mk Y ⟶ mk Z) (h : mk Z ⟶ const.obj A) :
    mapConst G (f ≫ h) = mapHom G f ≫ mapConst G h := by
  obtain ⟨j, g, rfl⟩ := exists_π_comp_const_map_eq Z h
  rw [← Category.assoc, mapConst_comp_const_map, mapConst_π_comp_const_map, ← mapHom_π,
    Category.assoc]

private theorem mapHom_id : mapHom G (𝟙 (mk Y)) = 𝟙 (mk (Y ⋙ G)) := by
  refine hom_ext fun i ↦ ?_
  rw [mapHom_π, Category.id_comp, Category.id_comp, ← Category.comp_id (π Y i),
    ← (const (C := C)).map_id, mapConst_π_comp_const_map]
  simp

private theorem mapHom_comp (f : mk Y ⟶ mk Z) (f' : mk Z ⟶ mk W) :
    mapHom G (f ≫ f') = mapHom G f ≫ mapHom G f' := by
  refine hom_ext fun k ↦ ?_
  rw [mapHom_π, Category.assoc, Category.assoc, mapHom_π, mapConst_comp]

private theorem mapHom_comp_π_of_comp_π_eq {f : mk Y ⟶ mk Z} {i : I} {j : J}
    {g : Y.obj i ⟶ Z.obj j} (h : f ≫ π Z j = π Y i ≫ const.map g) :
    mapHom G f ≫ π (Z ⋙ G) j = π (Y ⋙ G) i ≫ const.map (G.map g) := by
  rw [mapHom_π, h, mapConst_π_comp_const_map]

private theorem mapHom_lim_map {Y' : I ⥤ C} (α : Y ⟶ Y') :
    mapHom G (lim.map α) = lim.map (Functor.whiskerRight α G) := by
  refine hom_ext fun i ↦ ?_
  rw [mapHom_comp_π_of_comp_π_eq G (lim_map_π α i), lim_map_π, Functor.whiskerRight_app]

/-- The isomorphism of presented pro-objects induced by an isomorphism `e`. -/
private def mapHomIso (e : mk Y ≅ mk Z) : mk (Y ⋙ G) ≅ mk (Z ⋙ G) where
  hom := mapHom G e.hom
  inv := mapHom G e.inv
  hom_inv_id := by rw [← mapHom_comp, e.hom_inv_id, mapHom_id]
  inv_hom_id := by rw [← mapHom_comp, e.inv_hom_id, mapHom_id]

private theorem mapHomIso_hom (e : mk Y ≅ mk Z) : (mapHomIso G e).hom = mapHom G e.hom := rfl

private theorem isIso_mapConst (f : mk Y ⟶ const.obj A) [IsIso f] : IsIso (mapConst G f) := by
  let i : I := Classical.choice IsCofiltered.nonempty
  -- Present `const.obj A` by the constant diagram on `I`; then `mapConst G f` is the composite of
  -- the isomorphism induced by `f` with the comparisons for the constant diagrams.
  have h : mapConst G f = (mapHomIso G (asIso f ≪≫ (mkConstIso (I := I) A).symm)).hom ≫
      lim.map (Functor.constComp I A G).hom ≫ (mkConstIso (G.obj A)).hom := by
    rw [← π_const _ i, lim_map_π, mapHomIso_hom, reassoc_of% mapHom_π]
    simp
  rw [h]
  infer_instance

/-- The isomorphism to a constant pro-object induced by an isomorphism `e`. -/
private def mapConstIso (e : mk Y ≅ const.obj A) : mk (Y ⋙ G) ≅ const.obj (G.obj A) :=
  have := isIso_mapConst G e.hom
  asIso (mapConst G e.hom)

private theorem mapConstIso_hom (e : mk Y ≅ const.obj A) :
    (mapConstIso G e).hom = mapConst G e.hom := (rfl)

private theorem mapHom_mapHom (H : D ⥤ E) (f : mk Y ⟶ mk Z) :
    mapHom H (mapHom G f) = mapHom (G ⋙ H) f := by
  refine hom_ext fun j ↦ ?_
  obtain ⟨i, g, h⟩ := exists_π_comp_const_map_eq Y (f ≫ π Z j)
  rw [mapHom_comp_π_of_comp_π_eq H (mapHom_comp_π_of_comp_π_eq G h.symm)]
  -- `(Z ⋙ G) ⋙ H` and `Z ⋙ G ⋙ H` are the same diagram, so both sides have the same type.
  exact (mapHom_comp_π_of_comp_π_eq (G ⋙ H) h.symm).symm

/-- The naturality square of the compatibility of prolongation with composition, for arbitrary
presentations `e`, `e'` of the images under `G`. -/
private theorem mapHom_comp_mapHom_inv {Y' : K ⥤ D} {Z' : K' ⥤ D} (H : D ⥤ E)
    (f : mk Y ⟶ mk Z) (e : mk Y' ≅ mk (Y ⋙ G)) (e' : mk Z' ≅ mk (Z ⋙ G)) :
    mapHom (G ⋙ H) f ≫ mapHom H e'.inv =
      mapHom H e.inv ≫ mapHom H (e.hom ≫ mapHom G f ≫ e'.inv) := by
  rw [← mapHom_mapHom, ← mapHom_comp, ← mapHom_comp, e.inv_hom_id_assoc]

/-- The component of the compatibility of prolongation with composition, for arbitrary
presentations `e₁`, `e₂` of the images under `G`. -/
private theorem mapHom_inv_eq {Y' : K ⥤ D} {Z' : K' ⥤ D} (H : D ⥤ E) (e : mk Y ≅ mk Z)
    (e₁ : mk Y' ≅ mk (Y ⋙ G)) (e₂ : mk Z' ≅ mk (Z ⋙ G)) :
    mapHom H e₁.inv =
      mapHom (G ⋙ H) e.hom ≫ mapHom H e₂.inv ≫ mapHom H (e₂.hom ≫ mapHom G e.inv ≫ e₁.inv) := by
  rw [← mapHom_comp H e₂.inv, e₂.inv_hom_id_assoc, ← mapHom_mapHom, ← mapHom_comp,
    ← Category.assoc, ← mapHom_comp, e.hom_inv_id, mapHom_id, Category.id_comp]

private theorem mapHom_id_functor (f : mk Y ⟶ mk Z) : mapHom (𝟭 C) f = f := by
  refine hom_ext fun j ↦ ?_
  obtain ⟨i, g, h⟩ := exists_π_comp_const_map_eq Y (f ≫ π Z j)
  rw [mapHom_comp_π_of_comp_π_eq (𝟭 C) h.symm]
  -- `Y ⋙ 𝟭 C` is the diagram `Y`, and `(𝟭 C).map g` is `g`.
  exact h

end Presented

section Faithful

variable {Y : I ⥤ C} {Z : J ⥤ C} {A : C}

private theorem mapConst_injective [G.Faithful] :
    Function.Injective (mapConst G : (mk Y ⟶ const.obj A) → _) := by
  intro f f' h
  obtain ⟨i, g, rfl⟩ := exists_π_comp_const_map_eq Y f
  obtain ⟨i', g', rfl⟩ := exists_π_comp_const_map_eq Y f'
  rw [mapConst_π_comp_const_map, mapConst_π_comp_const_map, π_comp_const_map_eq_iff] at h
  obtain ⟨k, a, b, hab⟩ := h
  refine (π_comp_const_map_eq_iff Y g g').2 ⟨k, a, b, G.map_injective ?_⟩
  simpa using hab

private theorem mapHom_injective [G.Faithful] :
    Function.Injective (mapHom G : (mk Y ⟶ mk Z) → _) := by
  intro f f' h
  refine hom_ext fun j ↦ mapConst_injective G ?_
  rw [← mapHom_π, ← mapHom_π, h]

private theorem mapConst_surjective [G.Full] :
    Function.Surjective (mapConst G : (mk Y ⟶ const.obj A) → _) := by
  intro φ
  obtain ⟨i, h, rfl⟩ := exists_π_comp_const_map_eq (Y ⋙ G) φ
  refine ⟨π Y i ≫ const.map (G.preimage h), ?_⟩
  rw [mapConst_π_comp_const_map, G.map_preimage]

private theorem mapHom_surjective [G.Full] [G.Faithful] :
    Function.Surjective (mapHom G : (mk Y ⟶ mk Z) → _) := by
  intro φ
  choose ψ hψ using fun j ↦ mapConst_surjective G (Y := Y) (φ ≫ π (Z ⋙ G) j)
  -- The preimages `ψ j` of the stages of `φ` are compatible, because `mapConst G` is injective.
  let c : Cone (Z ⋙ const) :=
    { pt := mk Y
      π :=
        { app := ψ
          naturality j j' b := mapConst_injective G (by
            simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
              Category.id_comp, Functor.comp_map]
            rw [mapConst_comp_const_map, hψ, hψ, Category.assoc]
            exact (congrArg (φ ≫ ·) (π_naturality (Z ⋙ G) b)).symm) } }
  refine ⟨lift c, hom_ext fun j ↦ ?_⟩
  rw [mapHom_π, lift_π]
  exact hψ j

end Faithful

end TauCeti.Pro

namespace CategoryTheory.Functor

open TauCeti TauCeti.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
  {E : Type u''} [Category.{v} E] (G : C ⥤ D) {I : Type v} [SmallCategory I] [IsCofiltered I]
  {J : Type v} [SmallCategory J] [IsCofiltered J]

/-- The prolongation of a functor `G : C ⥤ D` to pro-objects. It sends the pro-object presented
by a cofiltered diagram `F` to the pro-object presented by `F ⋙ G`
(`CategoryTheory.Functor.limCompMapProIso`), and acts on stage representatives of morphisms by
`G`. -/
def mapPro : Pro C ⥤ Pro D where
  obj X := Pro.mk (X.diagram ⋙ G)
  map {X X'} f := mapHom G (X.mkDiagramIso.hom ≫ f ≫ X'.mkDiagramIso.inv)
  map_id X := by simp [mapHom_id]
  map_comp f f' := by simp [← mapHom_comp]

/-- The prolongation of `G` sends a pro-object to the pro-object presented by the image under `G`
of its chosen diagram. -/
theorem mapPro_obj (X : Pro C) : G.mapPro.obj X = Pro.mk (X.diagram ⋙ G) := (rfl)

-- `mapPro` is not exposed, so the public `mapPro_obj` cannot be a `dsimp` lemma; this copy is, and
-- rewrites the objects in the types of composites inside this file.
private theorem mapPro_obj_eq (X : Pro C) : G.mapPro.obj X = Pro.mk (X.diagram ⋙ G) := rfl

private theorem mapPro_map {X X' : Pro C} (f : X ⟶ X') :
    G.mapPro.map f = mapHom G (X.mkDiagramIso.hom ≫ f ≫ X'.mkDiagramIso.inv) := rfl

/-- The prolongation of `G` sends constant pro-objects to constant pro-objects. -/
def constCompMapProIso : Pro.const ⋙ G.mapPro ≅ G ⋙ Pro.const :=
  NatIso.ofComponents (fun A ↦ mapConstIso G (Pro.const.obj A).mkDiagramIso) fun h ↦ by
    dsimp only [comp_obj, comp_map, mapPro_obj_eq, mapPro_map]
    rw [mapConstIso_hom, mapConstIso_hom, ← mapConst_comp, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, mapConst_comp_const_map]

private theorem constCompMapProIso_hom_app (A : C) :
    G.constCompMapProIso.hom.app A = mapConst G (Pro.const.obj A).mkDiagramIso.hom := (rfl)

/-- The prolongation of `G` is computed levelwise: it sends the pro-object presented by a
cofiltered diagram `F` to the pro-object presented by `F ⋙ G`, naturally in `F`. -/
def limCompMapProIso :
    (Pro.lim : (I ⥤ C) ⥤ Pro C) ⋙ G.mapPro ≅ (whiskeringRight I C D).obj G ⋙ Pro.lim :=
  NatIso.ofComponents (fun F ↦ mapHomIso G (Pro.mk F).mkDiagramIso) fun α ↦ by
    dsimp only [comp_obj, comp_map, mapPro_obj_eq, mapPro_map, whiskeringRight_obj_obj,
      whiskeringRight_obj_map]
    rw [mapHomIso_hom, mapHomIso_hom, ← mapHom_lim_map, ← mapHom_comp, ← mapHom_comp,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem limCompMapProIso_hom_app (F : I ⥤ C) :
    G.limCompMapProIso.hom.app F = mapHom G (Pro.mk F).mkDiagramIso.hom := (rfl)

/-- The levelwise comparison `limCompMapProIso` is compatible with the stage projections: the
image under `G.mapPro` of the projection of `Pro.mk F` to its stage `i` is, after composing with
`limCompMapProIso` and `constCompMapProIso`, the projection of `Pro.mk (F ⋙ G)` to its stage `i`. -/
@[reassoc (attr := simp)]
theorem limCompMapProIso_hom_app_π (F : I ⥤ C) (i : I) :
    (G.limCompMapProIso.hom.app F : G.mapPro.obj (Pro.mk F) ⟶ Pro.mk (F ⋙ G)) ≫
        Pro.π (F ⋙ G) i =
      G.mapPro.map (Pro.π F i) ≫ G.constCompMapProIso.hom.app (F.obj i) := by
  dsimp only [comp_obj, mapPro_obj_eq, mapPro_map]
  rw [limCompMapProIso_hom_app, mapHom_π, constCompMapProIso_hom_app,
    ← mapConst_comp, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse of `limCompMapProIso`, followed by the image of a stage projection, is the stage
projection of `Pro.mk (F ⋙ G)`. -/
@[reassoc (attr := simp)]
theorem limCompMapProIso_inv_app_mapPro_map_π (F : I ⥤ C) (i : I) :
    (G.limCompMapProIso.inv.app F : Pro.mk (F ⋙ G) ⟶ G.mapPro.obj (Pro.mk F)) ≫
        G.mapPro.map (Pro.π F i) ≫ G.constCompMapProIso.hom.app (F.obj i) =
      Pro.π (F ⋙ G) i := by
  rw [← limCompMapProIso_hom_app_π, Iso.inv_hom_id_app_assoc]

/-- **The prolongation acts on stage representatives by `G`.** If `g : Y.obj i ⟶ Z.obj j`
represents the morphism `f : Pro.mk Y ⟶ Pro.mk Z` at the stage `j` of `Z`, then `G.map g`
represents `G.mapPro.map f`, read through `limCompMapProIso`, at the stage `j` of `Z ⋙ G`. -/
@[reassoc]
theorem mapPro_map_limCompMapProIso_hom_app_π {Y : I ⥤ C} {Z : J ⥤ C}
    {f : Pro.mk Y ⟶ Pro.mk Z} {i : I} {j : J} {g : Y.obj i ⟶ Z.obj j}
    (h : f ≫ Pro.π Z j = Pro.π Y i ≫ Pro.const.map g) :
    G.mapPro.map f ≫ (G.limCompMapProIso.hom.app Z : _ ⟶ Pro.mk (Z ⋙ G)) ≫
        Pro.π (Z ⋙ G) j =
      (G.limCompMapProIso.hom.app Y : _ ⟶ Pro.mk (Y ⋙ G)) ≫ Pro.π (Y ⋙ G) i ≫
        Pro.const.map (G.map g) := by
  have hn := G.constCompMapProIso.hom.naturality g
  dsimp only [comp_obj, comp_map] at hn
  rw [limCompMapProIso_hom_app_π, limCompMapProIso_hom_app_π_assoc, ← G.mapPro.map_comp_assoc,
    h, G.mapPro.map_comp_assoc, hn]

/-- The prolongation of `G` inverts a levelwise map of cofiltered diagrams whose components `G`
sends to isomorphisms. -/
theorem isIso_mapPro_map_lim_map {F F' : I ⥤ C} (a : F ⟶ F') [∀ i, IsIso (G.map (a.app i))] :
    IsIso (G.mapPro.map (Pro.lim.map a)) := by
  have (i : I) : IsIso ((Functor.whiskerRight a G).app i) :=
    inferInstanceAs (IsIso (G.map (a.app i)))
  have : IsIso (Functor.whiskerRight a G) := NatIso.isIso_of_isIso_app _
  exact (NatIso.isIso_map_iff G.limCompMapProIso a).2
    (inferInstanceAs (IsIso (Pro.lim.map (Functor.whiskerRight a G))))

/-- The prolongation of the identity functor is the identity. -/
def mapProIdIso : (𝟭 C).mapPro ≅ 𝟭 (Pro C) :=
  -- `(𝟭 C).mapPro.obj X` is `Pro.mk (X.diagram ⋙ 𝟭 C)`, and `X.diagram ⋙ 𝟭 C` is `X.diagram` by
  -- definition (`Functor.comp_id` holds by `rfl`).
  NatIso.ofComponents (fun X ↦ (X.mkDiagramIso : (𝟭 C).mapPro.obj X ≅ X)) fun {X X'} f ↦ by
    dsimp only [id_obj, id_map, mapPro_obj_eq, mapPro_map]
    rw [mapHom_id_functor, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On a presented pro-object, the identification of the prolongation of the identity functor
with the identity is the levelwise comparison `limCompMapProIso`. -/
@[reassoc, simp]
theorem mapProIdIso_hom_app_mk (F : I ⥤ C) :
    (mapProIdIso.hom.app (Pro.mk F) : (𝟭 C).mapPro.obj (Pro.mk F) ⟶ Pro.mk F) =
      (𝟭 C).limCompMapProIso.hom.app F := by
  rw [limCompMapProIso_hom_app, mapHom_id_functor]
  rfl

/-- Prolongation to pro-objects is compatible with composition of functors. -/
def mapProCompIso (H : D ⥤ E) : (G ⋙ H).mapPro ≅ G.mapPro ⋙ H.mapPro :=
  -- `(G ⋙ H).mapPro.obj X` is `Pro.mk (X.diagram ⋙ G ⋙ H)`, and `(X.diagram ⋙ G) ⋙ H` is
  -- `X.diagram ⋙ G ⋙ H` by definition (`Functor.assoc` holds by `rfl`).
  NatIso.ofComponents (fun X ↦ (mapHomIso H (G.mapPro.obj X).mkDiagramIso.symm :
      (G ⋙ H).mapPro.obj X ≅ H.mapPro.obj (G.mapPro.obj X))) fun {X X'} f ↦ by
    dsimp only [comp_obj, comp_map, mapPro_obj_eq, mapPro_map]
    -- The components are stated for `(X.diagram ⋙ G) ⋙ H`, which is `X.diagram ⋙ G ⋙ H` only by
    -- definition, so the square is closed by the general identity rather than by rewriting.
    exact mapHom_comp_mapHom_inv G H _ (G.mapPro.obj X).mkDiagramIso
      (G.mapPro.obj X').mkDiagramIso

/-- On a presented pro-object, the compatibility of prolongation with composition is determined
by the levelwise comparisons `limCompMapProIso` of `G`, `H` and `G ⋙ H`. -/
@[reassoc, simp]
theorem mapProCompIso_hom_app_mk (H : D ⥤ E) (F : I ⥤ C) :
    (G.mapProCompIso H).hom.app (Pro.mk F) =
      ((G ⋙ H).limCompMapProIso.hom.app F : _ ⟶ Pro.mk (F ⋙ G ⋙ H)) ≫
        (H.limCompMapProIso.inv.app (F ⋙ G) : Pro.mk ((F ⋙ G) ⋙ H) ⟶ _) ≫
        H.mapPro.map (G.limCompMapProIso.inv.app F) :=
  -- Unfolding the comparison isomorphisms and `mapPro`, both sides are those of `mapHom_inv_eq`.
  mapHom_inv_eq G H (Pro.mk F).mkDiagramIso (G.mapPro.obj (Pro.mk F)).mkDiagramIso
    (Pro.mk (F ⋙ G)).mkDiagramIso

/-- The prolongation of a faithful functor is faithful. -/
protected instance Faithful.mapPro [G.Faithful] : G.mapPro.Faithful where
  map_injective {X X'} f f' h := by
    rw [mapPro_map, mapPro_map] at h
    simpa using mapHom_injective G h

/-- The prolongation of a full and faithful functor is full. -/
protected instance Full.mapPro [G.Full] [G.Faithful] : G.mapPro.Full where
  map_surjective {X X'} φ := by
    obtain ⟨k, rfl⟩ := mapHom_surjective G φ
    exact ⟨X.mkDiagramIso.inv ≫ k ≫ X'.mkDiagramIso.hom, by
      rw [mapPro_map, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Iso.hom_inv_id_assoc]⟩

variable {G} in
/-- The prolongation of a fully faithful functor is fully faithful. -/
protected def FullyFaithful.mapPro (hG : G.FullyFaithful) : G.mapPro.FullyFaithful :=
  have := hG.full
  have := hG.faithful
  .ofFullyFaithful _

end CategoryTheory.Functor
