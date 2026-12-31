/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.OpenImmersion

/-!
# Open subspaces of complex analytic spaces

An open subset `V` of a complex analytic space `X`, with the restriction of the structure sheaf,
is again a complex analytic space (`TauCeti.ComplexAnalyticSpace.restrict`), and its inclusion is
an open immersion. More generally, the source of an open immersion over `Spec (ULift ℂ)` into a
complex analytic space is a complex analytic space
(`TauCeti.IsComplexAnalyticSpace.of_isOpenImmersion`). Open restrictions are the first of the
operations on complex analytic spaces from which open gluing, and so the analytification of
schemes, is built.

The key point is that an open subset `O` of a local model `V(J) ⊆ U` is a local model
(`TauCeti.closedAnalyticSubspace.exists_isOpenImmersion_toOver_range_eq`): it is `V(J) ∩ U'` for
an open subset `U' ⊆ U` of `ℂⁿ`, and the inclusion `U' → U` induces an open immersion onto `O` of
the local model cut out by the restriction of `J` to `U'`
(`TauCeti.closedAnalyticSubspace.isOpenImmersion_map`). The local-model condition, read through
open immersions (`TauCeti.isComplexAnalyticSpace_iff_exists_isOpenImmersion`), then passes to the
source of an open immersion. Nilpotents are kept: the structure sheaf of the open subspace is the
restriction of that of `X`, not its reduction.

## Main definitions

* `TauCeti.ComplexAnalyticSpace.ofOpenImmersion o`: the source of an open immersion `o` of locally
  ringed spaces into a complex analytic space, as a complex analytic space, with the morphism
  `TauCeti.ComplexAnalyticSpace.ofOpenImmersionHom o` of complex analytic spaces given by `o`.
  A morphism of complex analytic spaces is a monomorphism as soon as its underlying morphism of
  locally ringed spaces is one (`TauCeti.ComplexAnalyticSpace.mono_of_mono_hom_left`), for
  instance if it is an open immersion.
* `TauCeti.ComplexAnalyticSpace.restrict X V`: the open subspace of `X` on an open subset `V`.
* `TauCeti.ComplexAnalyticSpace.ofRestrict X V`: its inclusion into `X`, an open immersion
  (`TauCeti.ComplexAnalyticSpace.isOpenImmersion_ofRestrict`) with image `V`
  (`TauCeti.ComplexAnalyticSpace.range_ofRestrict_hom_left_base`). The open subspace over the
  preimage of an open subset `W` under a morphism `φ` maps into `W` under `φ`
  (`TauCeti.ComplexAnalyticSpace.range_ofRestrict_comp_subset`).
* `TauCeti.ComplexAnalyticSpace.restrictLift g hg`: the factorisation through `X.restrict V` of a
  morphism `g` into `X` whose image lies in `V`
  (`TauCeti.ComplexAnalyticSpace.restrictLift_comp_ofRestrict`), unique by
  `TauCeti.ComplexAnalyticSpace.eq_restrictLift`. When `g` is an open immersion with image exactly
  `V`, the lift is an isomorphism (`TauCeti.ComplexAnalyticSpace.isIso_restrictLift`).
* `TauCeti.ComplexAnalyticSpace.restrictMap f h`: the morphism `Y.restrict W ⟶ X.restrict V`
  induced by a morphism `f : Y ⟶ X`, for open subsets with `W ≤ f⁻¹(V)`. It is compatible with
  identities and composition (`TauCeti.ComplexAnalyticSpace.restrictMap_id`,
  `TauCeti.ComplexAnalyticSpace.restrictMap_comp_restrictMap`).

## References

* Gerd Fischer, *Complex Analytic Geometry*, Lecture Notes in Mathematics 538, Springer, 1976,
  Chapter 0 (open subspaces of complex spaces).
* Eberhard Freitag, *Complex Spaces*, lecture notes, 2017, Chapter II, Definitions 2.1–2.3 and
  Remark 2.4.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Open subsets of local models -/

namespace closedAnalyticSubspace

variable {n : ℕ} {U : Opens (Fin n → ℂ)}
  (J : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) U).presheaf.obj (op ⊤)))

/-- **Open subsets of local models are local models.** Every open subset `O` of the local model
cut out by a finitely generated ideal `J` on `U ⊆ ℂⁿ` is the image of an open immersion over
`Spec (ULift ℂ)` of the local model cut out by some finitely generated ideal `K` on some open
subset `U'` of `ℂⁿ`. -/
theorem exists_isOpenImmersion_toOver_range_eq (hJ : J.FG) (O : Opens (toOver.{u} J).left) :
    ∃ (U' : Opens (Fin n → ℂ))
      (K : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) U').presheaf.obj (op ⊤))), K.FG ∧
      ∃ m : toOver.{u} K ⟶ toOver.{u} J, LocallyRingedSpace.IsOpenImmersion m.left ∧
        Set.range m.left.base = (O : Set (toOver.{u} J).left) := by
  -- The trace of `O` on `V(J)` is cut out by an open subset `S` of `U`, whose image in `ℂⁿ` is
  -- the open subset `U' ⊆ U`. Then `K` is the restriction of `J` to `U'`, and `O = V(J) ∩ U'`.
  obtain ⟨S, hS, hSO⟩ := isOpen_induced_iff.mp
    (O.isOpen.preimage (continuous_uliftUp : Continuous (ULift.up.{u} : zeroLocus J → _)))
  let U' : Opens (Fin n → ℂ) := ⟨Subtype.val '' S, U.isOpen.isOpenMap_subtypeVal S hS⟩
  have hU' : U' ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have hrange : Set.range (Opens.inclusion hU') = S :=
    (Set.range_inclusion hU').trans (Subtype.val_injective.preimage_image S)
  refine ⟨U', J.map (holomorphicStructureSheaf.precompTop _ _ _ (contMDiff_inclusion hU')),
    hJ.map _, mapOver (contMDiff_inclusion hU') le_rfl, ?_, ?_⟩
  · have : LocallyRingedSpace.IsOpenImmersion (map (J := J) (contMDiff_inclusion hU') le_rfl) :=
      isOpenImmersion_map rfl
    rw [mapOver_left]
    -- The local models are only definitionally the universe lifts of the closed subspaces.
    exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (LocallyRingedSpace.uliftMap.{u} (map (J := J) (contMDiff_inclusion hU') le_rfl)))
  · rw [mapOver_left]
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨w', rfl⟩
      have hmem : ((map _ le_rfl).base w'.down).val ∈ Set.range (Opens.inclusion hU') :=
        ⟨w'.down.val, rfl⟩
      rw [hrange] at hmem
      -- On points, the universe lift is `ULift.map`.
      exact (LocallyRingedSpace.uliftMap_base_apply (map _ le_rfl) w'.down).symm ▸
        (Set.ext_iff.mp hSO ((map _ le_rfl).base w'.down)).mp hmem
    · have hw' : w.down.val ∈ Set.range (Opens.inclusion hU') := by
        rw [hrange]
        exact (Set.ext_iff.mp hSO w.down).mpr hw
      obtain ⟨z, hz⟩ := (range_map_base (hf := contMDiff_inclusion hU') rfl).ge hw'
      exact ⟨ULift.up z,
        (LocallyRingedSpace.uliftMap_base_apply (map _ le_rfl) z).trans (congrArg ULift.up hz)⟩

end closedAnalyticSubspace

/-! ### Open immersions and open subspaces -/

/-- **Open immersions into complex analytic spaces.** The source of a morphism over
`Spec (ULift ℂ)` which is an open immersion into a complex analytic space is a complex analytic
space. -/
theorem IsComplexAnalyticSpace.of_isOpenImmersion
    {X Y : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace}
    (hX : IsComplexAnalyticSpace X) (f : Y ⟶ X) [LocallyRingedSpace.IsOpenImmersion f.left] :
    IsComplexAnalyticSpace Y := by
  refine (isComplexAnalyticSpace_iff_exists_isOpenImmersion Y).mpr fun y ↦ ?_
  obtain ⟨n, U, J, hJ, g, hg, ⟨z, hz⟩⟩ :=
    (isComplexAnalyticSpace_iff_exists_isOpenImmersion X).mp hX (f.left.base y)
  -- The preimage under the chart `g` of the image of `f` is an open subset of the local model,
  -- hence itself a local model; the chart restricted to it lifts through `f`.
  let O : Opens (closedAnalyticSubspace.toOver.{u} J).left :=
    ⟨g.left.base ⁻¹' Set.range f.left.base,
      (inferInstance : LocallyRingedSpace.IsOpenImmersion f.left).base_open.isOpen_range.preimage
        g.left.base.hom.continuous⟩
  obtain ⟨U', K, hK, m, hm, hmO⟩ :=
    closedAnalyticSubspace.exists_isOpenImmersion_toOver_range_eq J hJ O
  have hsub : Set.range (m ≫ g).left.base ⊆ Set.range f.left.base := by
    rintro _ ⟨w, rfl⟩
    exact (Set.ext_iff.mp hmO (m.left.base w)).mp ⟨w, rfl⟩
  have : LocallyRingedSpace.IsOpenImmersion (m ≫ g).left :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (m.left ≫ g.left))
  let l := LocallyRingedSpace.IsOpenImmersion.lift f.left (m ≫ g).left hsub
  have hl : l ≫ f.left = (m ≫ g).left := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hlw : l ≫ Y.hom = (closedAnalyticSubspace.toOver.{u} K).hom := by
    rw [← Over.w f, ← Category.assoc, hl, Over.w (m ≫ g)]
  obtain ⟨w, hw⟩ : z ∈ Set.range m.left.base := by
    rw [hmO]
    exact ⟨y, hz.symm⟩
  -- `f` sends both `l w` and `y` to `g z`, and is injective on points.
  have hfl : f.left.base (l.base w) = f.left.base y := by
    rw [← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base, hl]
    exact (congrArg g.left.base hw).trans hz
  exact ⟨n, U', K, hK, Over.homMk l hlw, inferInstanceAs (LocallyRingedSpace.IsOpenImmersion l),
    w, (inferInstance : LocallyRingedSpace.IsOpenImmersion f.left).base_open.injective hfl⟩

namespace ComplexAnalyticSpace

section OfOpenImmersion

variable {T : ComplexAnalyticSpace.{u}} {Q : LocallyRingedSpace.{u}} (o : Q ⟶ T.obj.left)
  [LocallyRingedSpace.IsOpenImmersion o]

/-- **The source of an open immersion into a complex analytic space.** For an open immersion
`o : Q ⟶ T` of locally ringed spaces into a complex analytic space `T`, this is `Q` as a complex
analytic space over `Spec (ULift ℂ)` through `T`.

The body is exposed so that the underlying locally ringed space of `ofOpenImmersion o` is
definitionally `Q` (`ofOpenImmersion_obj_left`), as the type of `ofOpenImmersionHom` requires. -/
@[expose] def ofOpenImmersion : ComplexAnalyticSpace.{u} :=
  ⟨Over.mk (o ≫ T.obj.hom),
    have : LocallyRingedSpace.IsOpenImmersion
        (Over.homMk (U := Over.mk (o ≫ T.obj.hom)) (V := T.obj) o rfl).left :=
      inferInstanceAs (LocallyRingedSpace.IsOpenImmersion o)
    T.property.of_isOpenImmersion (Over.homMk o rfl)⟩

/-- The underlying locally ringed space of `ofOpenImmersion o` is the source of `o`. -/
@[simp]
theorem ofOpenImmersion_obj_left : (ofOpenImmersion o).obj.left = Q :=
  (rfl)

/-- The structure morphism of `ofOpenImmersion o` is `o` followed by the structure morphism of
`T`. -/
@[simp]
theorem ofOpenImmersion_obj_hom : (ofOpenImmersion o).obj.hom = o ≫ T.obj.hom :=
  (rfl)

/-- An open immersion `o` of locally ringed spaces into a complex analytic space `T`, as a morphism
of complex analytic spaces. -/
def ofOpenImmersionHom : ofOpenImmersion o ⟶ T :=
  ObjectProperty.homMk (Over.homMk o rfl)

/-- The underlying morphism of locally ringed spaces of `ofOpenImmersionHom o` is `o`. -/
@[simp]
theorem ofOpenImmersionHom_hom_left : (ofOpenImmersionHom o).hom.left = o :=
  (rfl)

/-- The morphism `ofOpenImmersionHom o` is an open immersion. -/
instance isOpenImmersion_ofOpenImmersionHom :
    LocallyRingedSpace.IsOpenImmersion (ofOpenImmersionHom o).hom.left :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion o)

end OfOpenImmersion

/-- A morphism of complex analytic spaces whose underlying morphism of locally ringed spaces is a
monomorphism, for instance an open or a closed immersion, is a monomorphism. -/
instance mono_of_mono_hom_left {X Y : ComplexAnalyticSpace.{u}} {f : Y ⟶ X} [Mono f.hom.left] :
    Mono f :=
  (IsComplexAnalyticSpace.ι ⋙ Over.forget _).mono_of_mono_map ‹_›

variable (X : ComplexAnalyticSpace.{u}) (V : Opens X.obj.left)

/-- **Open subspaces of complex analytic spaces.** The restriction of a complex analytic space `X`
to an open subset `V`, with the restricted structure sheaf, over `Spec (ULift ℂ)` through `X`.

The body is exposed so that the underlying locally ringed space of `X.restrict V` is
definitionally the restriction of that of `X` (`restrict_obj_left`), as the type of its inclusion
`ofRestrict` requires. -/
@[expose] def restrict : ComplexAnalyticSpace.{u} :=
  ofOpenImmersion (X.obj.left.ofRestrict V.isOpenEmbedding)

/-- The underlying locally ringed space of the open subspace `X.restrict V` is the restriction of
the underlying locally ringed space of `X` to `V`. -/
@[simp]
theorem restrict_obj_left :
    (X.restrict V).obj.left = X.obj.left.restrict V.isOpenEmbedding :=
  (rfl)

/-- The structure morphism of the open subspace `X.restrict V` is the inclusion of `V` followed by
the structure morphism of `X`. -/
@[simp]
theorem restrict_obj_hom :
    (X.restrict V).obj.hom = X.obj.left.ofRestrict V.isOpenEmbedding ≫ X.obj.hom :=
  (rfl)

/-- **The inclusion of an open subspace.** The morphism of complex analytic spaces
`X.restrict V ⟶ X` given by the inclusion of `V`. -/
def ofRestrict : X.restrict V ⟶ X :=
  ofOpenImmersionHom (X.obj.left.ofRestrict V.isOpenEmbedding)

/-- The underlying morphism of locally ringed spaces of the inclusion of an open subspace is the
inclusion of the restriction. -/
@[simp]
theorem ofRestrict_hom_left :
    (X.ofRestrict V).hom.left = X.obj.left.ofRestrict V.isOpenEmbedding :=
  (rfl)

/-- The inclusion of an open subspace is an open immersion. -/
instance isOpenImmersion_ofRestrict :
    LocallyRingedSpace.IsOpenImmersion (X.ofRestrict V).hom.left :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (X.obj.left.ofRestrict V.isOpenEmbedding))

/-- The image of the inclusion of an open subspace on `V` is `V`. -/
theorem range_ofRestrict_hom_left_base :
    Set.range (X.ofRestrict V).hom.left.base = (V : Set X.obj.left) :=
  Subtype.range_coe

variable {X V} in
/-- If `V ≤ φ⁻¹(W)`, then `φ : X ⟶ S` maps the open subspace of `X` on `V` into `W`. -/
theorem range_ofRestrict_comp_subset_of_le
    {S : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace} (φ : X.obj ⟶ S)
    {W : Opens S.left} (h : V ≤ (Opens.map φ.left.base).obj W) :
    Set.range ((X.ofRestrict V).hom ≫ φ).left.base ⊆ (W : Set S.left) := by
  rw [Over.comp_left, ← LocallyRingedSpace.range_base_subset_preimage_iff]
  exact (range_ofRestrict_hom_left_base X V).le.trans h

variable {X} in
/-- The open subspace of `X` over the preimage of an open subset `W` under `φ : X ⟶ S` maps into
`W` under `φ`. -/
theorem range_ofRestrict_comp_subset
    {S : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace} (φ : X.obj ⟶ S)
    (W : Opens S.left) :
    Set.range ((X.ofRestrict ((Opens.map φ.left.base).obj W)).hom ≫ φ).left.base ⊆
      (W : Set S.left) :=
  range_ofRestrict_comp_subset_of_le φ le_rfl

variable {X V} {Y : ComplexAnalyticSpace.{u}} (g : Y ⟶ X)
  (hg : Set.range g.hom.left.base ⊆ (V : Set X.obj.left))

/-- **Morphisms into an open subspace.** A morphism `g : Y ⟶ X` of complex analytic spaces whose
image lies in the open subset `V` factors through the open subspace `X.restrict V`. -/
def restrictLift : Y ⟶ X.restrict V :=
  ObjectProperty.homMk <| LocallyRingedSpace.IsOpenImmersion.liftOver (X.ofRestrict V).hom g.hom
    (hg.trans (range_ofRestrict_hom_left_base X V).ge)

/-- The underlying morphism of locally ringed spaces of the lift of `g` through an open subspace
is the lift of the underlying morphism of `g` through the open immersion `X.ofRestrict V`. -/
@[simp]
theorem restrictLift_hom_left :
    (restrictLift g hg).hom.left = LocallyRingedSpace.IsOpenImmersion.lift
      (X.ofRestrict V).hom.left g.hom.left (hg.trans (range_ofRestrict_hom_left_base X V).ge) :=
  LocallyRingedSpace.IsOpenImmersion.liftOver_left _ _ _

/-- The lift of `g` through an open subspace, followed by the inclusion, is `g`. -/
@[reassoc (attr := simp)]
theorem restrictLift_comp_ofRestrict : restrictLift g hg ≫ X.ofRestrict V = g :=
  ObjectProperty.hom_ext _ <| LocallyRingedSpace.IsOpenImmersion.liftOver_fac _ _
    (hg.trans (range_ofRestrict_hom_left_base X V).ge)

/-- **Uniqueness of the lift through an open subspace.** A morphism into `X.restrict V` is
determined by its composite with the inclusion `X.ofRestrict V`. -/
theorem eq_restrictLift (l : Y ⟶ X.restrict V) (hl : l ≫ X.ofRestrict V = g) :
    l = restrictLift g hg :=
  ObjectProperty.hom_ext _ <| LocallyRingedSpace.IsOpenImmersion.liftOver_uniq _ _
    (hg.trans (range_ofRestrict_hom_left_base X V).ge) _ <| congrArg (fun φ : Y ⟶ X ↦ φ.hom) hl

/-- **Open immersions onto an open subset.** If `g : Y ⟶ X` is an open immersion whose image is
exactly the open subset `V`, its lift through the open subspace `X.restrict V` is an isomorphism:
`Y` is the open subspace of `X` on `V`. -/
theorem isIso_restrictLift [LocallyRingedSpace.IsOpenImmersion g.hom.left]
    (hV : Set.range g.hom.left.base = (V : Set X.obj.left)) : IsIso (restrictLift g hV.le) := by
  -- The lift is an open immersion of locally ringed spaces which is surjective on points, hence
  -- an isomorphism; isomorphisms are reflected by `Over.forget` and by the full subcategory.
  have : LocallyRingedSpace.IsOpenImmersion (restrictLift g hV.le).hom.left := by
    rw [restrictLift_hom_left]
    infer_instance
  have : Epi (restrictLift g hV.le).hom.left.base := by
    rw [TopCat.epi_iff_surjective, ← Set.range_eq_univ, restrictLift_hom_left,
      LocallyRingedSpace.IsOpenImmersion.lift_range, hV, ← range_ofRestrict_hom_left_base X V,
      Set.preimage_range]
  have : IsIso ((Over.forget _).map (restrictLift g hV.le).hom) := by
    rw [Over.forget_map]
    exact LocallyRingedSpace.IsOpenImmersion.to_iso _
  have : IsIso (restrictLift g hV.le).hom := isIso_of_reflects_iso _ (Over.forget _)
  exact (ObjectProperty.isIso_hom_iff _).mp this

section RestrictMap

variable {X Y Z : ComplexAnalyticSpace.{u}}

/-- **Restriction of a morphism to open subspaces.** The morphism `Y.restrict W ⟶ X.restrict V`
induced by `f : Y ⟶ X`, for open subsets with `W ≤ f⁻¹(V)`. -/
def restrictMap (f : Y ⟶ X) {W : Opens Y.obj.left} {V : Opens X.obj.left}
    (h : W ≤ (Opens.map f.hom.left.base).obj V) : Y.restrict W ⟶ X.restrict V :=
  restrictLift (Y.ofRestrict W ≫ f) (range_ofRestrict_comp_subset_of_le f.hom h)

/-- The restriction of `f` to open subspaces commutes with the inclusions. -/
@[reassoc (attr := simp)]
theorem restrictMap_comp_ofRestrict (f : Y ⟶ X) {W : Opens Y.obj.left} {V : Opens X.obj.left}
    (h : W ≤ (Opens.map f.hom.left.base).obj V) :
    restrictMap f h ≫ X.ofRestrict V = Y.ofRestrict W ≫ f :=
  restrictLift_comp_ofRestrict _ _

/-- The identity of `X` restricts to the identity of the open subspace on `V`. -/
@[simp]
theorem restrictMap_id (V : Opens X.obj.left)
    (h : V ≤ (Opens.map (𝟙 X : X ⟶ X).hom.left.base).obj V) :
    restrictMap (𝟙 X) h = 𝟙 (X.restrict V) := by
  rw [← cancel_mono (X.ofRestrict V), restrictMap_comp_ofRestrict, Category.comp_id,
    Category.id_comp]

/-- Restriction of morphisms to open subspaces is compatible with composition. -/
@[reassoc]
theorem restrictMap_comp_restrictMap (g : Z ⟶ Y) (f : Y ⟶ X) {T : Opens Z.obj.left}
    {W : Opens Y.obj.left} {V : Opens X.obj.left}
    (hg : T ≤ (Opens.map g.hom.left.base).obj W) (hf : W ≤ (Opens.map f.hom.left.base).obj V) :
    restrictMap g hg ≫ restrictMap f hf =
      restrictMap (g ≫ f) (hg.trans fun _ hx ↦ hf hx) := by
  simp [← cancel_mono (X.ofRestrict V)]

end RestrictMap

end ComplexAnalyticSpace

end TauCeti
