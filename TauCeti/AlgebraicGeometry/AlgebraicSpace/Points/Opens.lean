/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.Topology.Sets.Opens
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Open subspaces of an algebraic space

An open subspace of an algebraic space `F` is a subfunctor `G` of `F` whose inclusion is
representable by open immersions of schemes. This file proves that open subspaces of `F` correspond
to the open subsets of its topological space `|F| = Spaces.pointSet F` (Stacks, Lemma 66.4.8
(03BZ)). The open subspace of `W ⊆ |F|` has as sections over a scheme `T` those `x ∈ F(T)` for which
the map `T → |F|` induced by `x` lands in `W`; its base change along `x : h_T ⟶ F` is the open
subscheme of `T` which is the inverse image of `W`. The open subset of an open subspace `G` is the
image of `|G| → |F|`.

The correspondence holds for every presheaf `F` on schemes. If `F` is an algebraic space, then so
are its open subspaces.

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.opensSubfunctor W`: the open subspace of `F` with set of points
  `W`.
* `TauCeti.AlgebraicGeometry.Spaces.opensEquiv F`: the order isomorphism between the open subsets of
  `|F|` and the open subspaces of `F`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.opensSubfunctor_comap`: the open subspace of an inverse image
  `|G| → |F|` of `W` is the inverse image of the open subspace of `W`.
* `TauCeti.AlgebraicGeometry.Spaces.exists_isPullback_opensSubfunctor`: the base change of the open
  subspace of `W` along a morphism from a scheme `T` is the inverse image of `W` in `T`.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.opensSubfunctor`: open subspaces of an
  algebraic space are algebraic spaces.
* `TauCeti.AlgebraicGeometry.Spaces.exists_iso_opensSubfunctor`: every morphism to `F` that is
  representable by open immersions is isomorphic to the inclusion of the open subspace of its image.
* `TauCeti.AlgebraicGeometry.Spaces.exists_comp_eq_iff_range_map_subset`: a morphism factors through
  an open subspace exactly when it does so on points.

## References

* [Stacks Project, Lemma 66.4.8](https://stacks.math.columbia.edu/tag/03BZ)
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G : SchemePresheaf.{u}}

/-- The open subspace of `F` attached to an open subset `W` of `|F|`: its sections over `T` are the
`x ∈ F(T)` whose associated map `T → |F|` has image in `W`. -/
def opensSubfunctor (W : Opens (pointSet F)) : Subfunctor F where
  obj T := {x | ∀ t : T.unop, pointSet.ofHom (yonedaEquiv.symm x) t ∈ W}
  map {T T'} i x hx t := by
    have h := hx (i.unop t)
    rw [← pointSet.ofHom_yoneda_map_comp, yonedaEquiv_symm_naturality_left] at h
    exact h

theorem mem_opensSubfunctor_iff {W : Opens (pointSet F)} {T : Scheme.{u}ᵒᵖ} {x : F.obj T} :
    x ∈ (opensSubfunctor W).obj T ↔ ∀ t : T.unop, pointSet.ofHom (yonedaEquiv.symm x) t ∈ W :=
  Iff.rfl

/-- A morphism `a : h_T ⟶ F` factors through the open subspace of `W` exactly when the induced map
`T → |F|` lands in `W`. -/
theorem yonedaEquiv_mem_opensSubfunctor_iff {W : Opens (pointSet F)} {T : Scheme.{u}}
    {a : yoneda.obj T ⟶ F} :
    yonedaEquiv a ∈ (opensSubfunctor W).obj (op T) ↔ ∀ t, pointSet.ofHom a t ∈ W := by
  rw [mem_opensSubfunctor_iff, Equiv.symm_apply_apply]

/-- A morphism from the spectrum of a field lies in the open subspace of `W` exactly when the point
it represents lies in `W`. -/
@[simp]
theorem mem_opensSubfunctor_iff_mk_mem {W : Opens (pointSet F)} {K : Type u} [Field K]
    {x : F.obj (op (Spec (.of K)))} :
    x ∈ (opensSubfunctor W).obj (op (Spec (.of K))) ↔ pointSet.mk x ∈ W := by
  simp only [mem_opensSubfunctor_iff, pointSet.ofHom_yonedaEquiv_symm, forall_const]

@[simp]
theorem opensSubfunctor_le_iff {W W' : Opens (pointSet F)} :
    opensSubfunctor W ≤ opensSubfunctor W' ↔ W ≤ W' := by
  refine ⟨fun h p hp ↦ ?_, fun h T x hx t ↦ h (hx t)⟩
  induction p with | mk K x =>
  exact mem_opensSubfunctor_iff_mk_mem.1 (h _ (mem_opensSubfunctor_iff_mk_mem.2 hp))

@[simp]
theorem opensSubfunctor_inj {W W' : Opens (pointSet F)} :
    opensSubfunctor W = opensSubfunctor W' ↔ W = W' := by
  simp only [le_antisymm_iff, opensSubfunctor_le_iff]

/-- The open subspace attached to the whole of `|F|` is `F`. -/
@[simp]
theorem opensSubfunctor_top : opensSubfunctor (⊤ : Opens (pointSet F)) = ⊤ := by
  ext T x
  simp [mem_opensSubfunctor_iff]

/-- The open subspace attached to the inverse image of `W` under `|G| → |F|` is the inverse image of
the open subspace of `W`: the correspondence between open subsets and open subspaces is natural. -/
theorem opensSubfunctor_comap (f : G ⟶ F) (W : Opens (pointSet F)) :
    opensSubfunctor (W.comap ⟨pointSet.map f, pointSet.continuous_map f⟩) =
      (opensSubfunctor W).preimage f := by
  ext T x
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_opensSubfunctor_iff, mem_opensSubfunctor_iff,
    ← yonedaEquiv_symm_naturality_right]
  simp only [Opens.mem_comap, ContinuousMap.coe_mk, pointSet.map_ofHom]

/-- The base change of the open subspace of `W` along `a : h_T ⟶ F` is the open subscheme of `T`
which is the inverse image of `W`. -/
theorem exists_isPullback_opensSubfunctor (W : Opens (pointSet F)) {T : Scheme.{u}}
    (a : yoneda.obj T ⟶ F) (V : T.Opens) (hV : (V : Set T) = pointSet.ofHom a ⁻¹' W) :
    ∃ fst : yoneda.obj V.toScheme ⟶ (opensSubfunctor W).toFunctor,
      IsPullback fst (yoneda.map V.ι) (opensSubfunctor W).ι a := by
  have hmem (S : Scheme.{u}) (g : S ⟶ T) :
      a.app (op S) g ∈ (opensSubfunctor W).obj (op S) ↔ Set.range g ⊆ V := by
    have : a.app (op S) g = yonedaEquiv (yoneda.map g ≫ a) := by
      simp [yonedaEquiv_apply]
    rw [this, yonedaEquiv_mem_opensSubfunctor_iff, hV, Set.range_subset_iff]
    simp
  have hr : (opensSubfunctor W).preimage a = Subfunctor.range (yoneda.map V.ι) := by
    ext S g
    refine (hmem S.unop g).trans ⟨fun hg ↦ ?_, ?_⟩
    · exact ⟨IsOpenImmersion.lift V.ι g (by simpa using hg), IsOpenImmersion.lift_fac _ _ _⟩
    · rintro ⟨g', rfl⟩ _ ⟨s, rfl⟩
      let g'' : S.unop ⟶ V.toScheme := g'
      exact (g'' s).property
  refine ⟨Subfunctor.lift (yoneda.map V.ι ≫ a) ?_, NatTrans.isPullback_of_preimage_range _ _ _ _
    (Subfunctor.lift_ι _ _) (by rw [Subfunctor.range_ι, hr])⟩
  rw [Subfunctor.range_comp, Subfunctor.image_le_iff, hr]

/-- The inclusion of the open subspace of `W` is representable by open immersions. -/
theorem presheaf_isOpenImmersion_opensSubfunctor_ι (W : Opens (pointSet F)) :
    MorphismProperty.presheaf @IsOpenImmersion (opensSubfunctor W).ι :=
  .of_exists fun T a ↦ by
    let V : T.Opens := ⟨pointSet.ofHom a ⁻¹' W, W.isOpen.preimage (pointSet.continuous_ofHom a)⟩
    obtain ⟨fst, h⟩ := exists_isPullback_opensSubfunctor W a V rfl
    exact ⟨V.toScheme, fst, V.ι, h, inferInstance⟩

/-- The set of points of the open subspace of `W` is `W`. -/
@[simp]
theorem range_map_opensSubfunctor_ι (W : Opens (pointSet F)) :
    Set.range (pointSet.map (opensSubfunctor W).ι) = W := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    induction q with | mk K x =>
    rw [pointSet.map_mk]
    exact mem_opensSubfunctor_iff_mk_mem.1 x.property
  · induction p with | mk K x =>
    exact fun h ↦ ⟨pointSet.mk ⟨x, mem_opensSubfunctor_iff_mk_mem.2 h⟩, pointSet.map_mk _ _⟩

/-- An open subspace `G` of `F` is determined by its points: a morphism `h_T ⟶ F` factors through
`G` exactly when the image of `T` in `|F|` lies in that of `|G|`. -/
theorem mem_obj_iff_of_isOpenImmersion {G : Subfunctor F}
    (hG : MorphismProperty.presheaf @IsOpenImmersion G.ι) {T : Scheme.{u}ᵒᵖ} {x : F.obj T} :
    x ∈ G.obj T ↔ ∀ t : T.unop,
      pointSet.ofHom (yonedaEquiv.symm x) t ∈ Set.range (pointSet.map G.ι) := by
  refine ⟨fun hx t ↦ ?_, fun h ↦ ?_⟩
  · let y : G.toFunctor.obj T := ⟨x, hx⟩
    have hy : G.ι.app T y = x := rfl
    exact ⟨pointSet.ofHom (yonedaEquiv.symm y) t, by
      rw [pointSet.map_ofHom, yonedaEquiv_symm_naturality_right, hy]⟩
  · -- The base change of `G` along `x` is a surjective open immersion, hence an isomorphism.
    let a : yoneda.obj T.unop ⟶ F := yonedaEquiv.symm x
    have := hG.property_snd a
    have : IsIso (hG.rep.snd a) := by
      refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (eq_top_iff.2 fun t _ ↦ ?_)
      obtain ⟨q, hq⟩ := h t
      obtain ⟨w, -, hw⟩ := pointSet.exists_ofHom_eq_apply_eq (hG.rep.isPullback a) hq
      exact ⟨w, hw⟩
    have ha : a = (yoneda.map (inv (hG.rep.snd a)) ≫ hG.rep.fst a) ≫ G.ι := by
      rw [Category.assoc, hG.rep.w a, ← Functor.map_comp_assoc]
      simp
    rw [show x = yonedaEquiv a from (Equiv.apply_symm_apply _ _).symm, ha, yonedaEquiv_comp]
    exact Subtype.property _

/-- **Open subspaces are open subsets** (Stacks, Lemma 66.4.8 (03BZ)): the open subsets of `|F|`
correspond to the open subspaces of `F`, the subfunctors whose inclusion is representable by open
immersions of schemes. An open subspace `G` corresponds to the image of `|G|` in `|F|`. -/
def opensEquiv (F : SchemePresheaf.{u}) :
    Opens (pointSet F) ≃o
      {G : Subfunctor F // MorphismProperty.presheaf @IsOpenImmersion G.ι} where
  toFun W := ⟨opensSubfunctor W, presheaf_isOpenImmersion_opensSubfunctor_ι W⟩
  invFun G := ⟨Set.range (pointSet.map G.val.ι),
    (pointSet.isOpenEmbedding_map G.property).isOpen_range⟩
  left_inv W := Opens.ext (range_map_opensSubfunctor_ι W)
  right_inv G := Subtype.ext (Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦
    (mem_obj_iff_of_isOpenImmersion G.property).symm))
  map_rel_iff' := opensSubfunctor_le_iff

@[simp]
theorem coe_opensEquiv_apply (W : Opens (pointSet F)) :
    (opensEquiv F W : Subfunctor F) = opensSubfunctor W :=
  (rfl)

@[simp]
theorem coe_opensEquiv_symm_apply
    (G : {G : Subfunctor F // MorphismProperty.presheaf @IsOpenImmersion G.ι}) :
    ((opensEquiv F).symm G : Set (pointSet F)) = Set.range (pointSet.map G.val.ι) :=
  (rfl)

/-- Every morphism `j : G ⟶ F` representable by open immersions is isomorphic, over `F`, to the
inclusion of the open subspace whose set of points is the image of `|G|`. -/
theorem exists_iso_opensSubfunctor {j : G ⟶ F}
    (hj : MorphismProperty.presheaf @IsOpenImmersion j) :
    ∃ (W : Opens (pointSet F)) (e : G ≅ (opensSubfunctor W).toFunctor),
      (W : Set (pointSet F)) = Set.range (pointSet.map j) ∧ e.hom ≫ (opensSubfunctor W).ι = j := by
  have := hj.mono_of_le IsOpenImmersion.le_monomorphisms
  have hr : MorphismProperty.presheaf @IsOpenImmersion (Subfunctor.range j).ι := by
    rwa [← Subfunctor.toRange_ι j, (MorphismProperty.presheaf
      @IsOpenImmersion.{u}).cancel_left_of_respectsIso (Subfunctor.toRange j)] at hj
  refine ⟨(opensEquiv F).symm ⟨Subfunctor.range j, hr⟩, ?_⟩
  rw [← coe_opensEquiv_apply, OrderIso.apply_symm_apply, coe_opensEquiv_symm_apply]
  refine ⟨asIso (Subfunctor.toRange j), ?_, Subfunctor.toRange_ι j⟩
  conv_rhs => rw [← Subfunctor.toRange_ι j, pointSet.map_comp]
  exact ((pointSet.map_bijective_of_isIso _).surjective.range_comp _).symm

/-- The inclusion of an open subspace in a larger one is representable by open immersions. -/
theorem presheaf_isOpenImmersion_homOfLe_opensSubfunctor {W W' : Opens (pointSet F)}
    (h : W ≤ W') : MorphismProperty.presheaf @IsOpenImmersion
      (Subfunctor.homOfLe (opensSubfunctor_le_iff.2 h)) :=
  -- Mathlib's `relative_isStableUnderBaseChange` is a lemma rather than an instance.
  have : (MorphismProperty.presheaf @IsOpenImmersion.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms.of_postcomp _
    (opensSubfunctor W').ι (MorphismProperty.monomorphisms.infer_property _) <| by
      rw [Subfunctor.homOfLe_ι]
      exact presheaf_isOpenImmersion_opensSubfunctor_ι W

/-- **Factoring through an open subspace is a condition on points**: a morphism `f : H ⟶ F` factors
through a morphism `j : G ⟶ F` representable by open immersions exactly when the image of `|H|` in
`|F|` lies in that of `|G|`. The factorization is unique, since `j` is a monomorphism. -/
theorem exists_comp_eq_iff_range_map_subset {H : SchemePresheaf.{u}} {j : G ⟶ F}
    (hj : MorphismProperty.presheaf @IsOpenImmersion j) {f : H ⟶ F} :
    (∃ g : H ⟶ G, g ≫ j = f) ↔ Set.range (pointSet.map f) ⊆ Set.range (pointSet.map j) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [pointSet.map_comp]
    exact Set.range_comp_subset_range _ _
  · intro h
    obtain ⟨W, e, hW, he⟩ := exists_iso_opensSubfunctor hj
    have hf : Subfunctor.range f ≤ opensSubfunctor W := by
      rintro T _ ⟨x, rfl⟩
      refine mem_opensSubfunctor_iff.2 fun t ↦ ?_
      rw [← yonedaEquiv_symm_naturality_right, ← pointSet.map_ofHom, ← SetLike.mem_coe, hW]
      exact h ⟨_, rfl⟩
    exact ⟨Subfunctor.lift f hf ≫ e.inv, by rw [Category.assoc, ← he, e.inv_hom_id_assoc,
      Subfunctor.lift_ι]⟩

/-- **Open subspaces of an algebraic space are algebraic spaces.** -/
theorem IsAlgebraicSpace.opensSubfunctor (hF : IsAlgebraicSpace F) (W : Opens (pointSet F)) :
    IsAlgebraicSpace (Spaces.opensSubfunctor W).toFunctor := by
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  let V : U.Opens := ⟨pointSet.ofHom a ⁻¹' W, W.isOpen.preimage (pointSet.continuous_ofHom a)⟩
  obtain ⟨fst, h⟩ := exists_isPullback_opensSubfunctor W a V rfl
  refine .of_isPullback_etaleAtlas ?_ ha h.flip (.yoneda_obj _)
  -- Membership in the open subspace is checked on points, hence on a cover.
  have hF' := (isSheaf_iff_isSheaf_of_type _ _).1 hF.isSheaf
  refine (isSheaf_iff_isSheaf_of_type _ _).2 ((Subfunctor.isSheaf_iff _ hF').2 fun T x hx t ↦ ?_)
  obtain ⟨S, f, hf, s, rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hx t
  have hi := hf s
  rw [← pointSet.ofHom_yoneda_map_comp, yonedaEquiv_symm_naturality_left]
  exact hi

end TauCeti.AlgebraicGeometry.Spaces
