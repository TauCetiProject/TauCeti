/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints

/-!
# The zero section of a total space and the vanishing of sections

Let `E` be a finite locally free sheaf on a scheme `X`, with geometric total space
`𝕍(E) = Spec_X (Sym E^∨)` and projection `𝕍(E) ⟶ X`. A global section `s` of `E` is a morphism
`X ⟶ 𝕍(E)` splitting the projection (`totalSpaceSection`), and the section `0` is the zero section
(`totalSpaceZeroSection`), a closed immersion. This file reads the vanishing of sections off these
morphisms of schemes.

* Along `f : Y ⟶ X`, the section `s` agrees with the zero section exactly when `f^* s = 0`
  (`comp_totalSpaceSection_eq_comp_totalSpaceZeroSection_iff`).
* The section `s` maps a point `x` into the zero section exactly when `s` is zero in the fibre of
  `E` at `x`
  (`totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff_pullbackSections_eq_zero`).
  For a line bundle this means that `x` lies outside the nonvanishing locus of `s`
  (`totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff`).
* If `H¹(X, E ⊗ I) = 0`, every morphism `V(I) ⟶ 𝕍(E)` over `X` is the restriction of a global
  section (`exists_subschemeι_comp_totalSpaceSection_eq`).
* The projection `𝕍(f^* E) ⟶ 𝕍(E)` is compatible with zero sections and with global sections
  (`totalSpaceZeroSection_comp_totalSpacePullbackFst_left`,
  `totalSpaceSection_comp_totalSpacePullbackFst_left`).
* If the line bundle `K` on `Y` is isomorphic to `f^* L`, then `𝕍(K)` is the base change of `𝕍(L)`
  along `f`, compatibly with the zero sections (`exists_isPullback_totalSpaceProj_of_mk_eq`). So
  global sections of `K` correspond to morphisms `Y ⟶ 𝕍(L)` over `f`, with the same vanishing
  (`exists_totalSpace_lift_of_section`, `exists_section_of_totalSpace_lift`).

Morphisms to a total space compose strictly, whereas sections of iterated pullbacks of `E` can be
compared only through the coherence isomorphisms of pullback. This makes total spaces convenient
for gluing sections.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique II*, 1.7.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AddMonObj Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)

/-- The zero section `X ⟶ 𝕍(E)` of the total space of a vector bundle, as a morphism of schemes. -/
def totalSpaceZeroSection : X ⟶ ((totalSpaceScheme X).obj E).left :=
  (ζ : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)).left

/-- `totalSpaceZeroSection E` is the underlying morphism of the zero of the group scheme `𝕍(E)`. -/
lemma totalSpaceZeroSection_def :
    totalSpaceZeroSection E = (ζ : 𝟙_ (Over X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)).left :=
  (rfl)

/-- The zero section is a section of the projection. -/
@[reassoc (attr := simp)]
lemma totalSpaceZeroSection_comp_totalSpaceProj :
    totalSpaceZeroSection E ≫ totalSpaceProj E = 𝟙 X :=
  -- The structure morphism of `𝟙_ (Over X)` is `𝟙 X` (`Over.tensorUnit_hom`).
  Over.w (ζ : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))

/-- The zero point of the group scheme `𝕍(E)` over a scheme `T` over `X` is the structure morphism
`T ⟶ X` followed by the zero section. -/
-- Not a `simp` lemma: `Over.comp_left` already simplifies its left-hand side.
lemma toUnit_comp_zero_left_eq_comp_totalSpaceZeroSection (T : Over X) :
    (toUnit T ≫ (ζ : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj E))).left = T.hom ≫ totalSpaceZeroSection E := by
  rw [Over.comp_left, Over.toUnit_left, totalSpaceZeroSection_def]

/-- The zero section of the total space of a vector bundle is a closed immersion. -/
instance isClosedImmersion_totalSpaceZeroSection : IsClosedImmersion (totalSpaceZeroSection E) := by
  have : IsClosedImmersion (totalSpaceZeroSection E ≫ totalSpaceProj E) := by
    rw [totalSpaceZeroSection_comp_totalSpaceProj]; infer_instance
  exact .of_comp (totalSpaceZeroSection E) (totalSpaceProj E)

/-- The morphism `X ⟶ 𝕍(E)` of a global section of `E`. -/
def totalSpaceSection (s : Γ(E.obj, ⊤)) : X ⟶ ((totalSpaceScheme X).obj E).left :=
  ((totalSpaceSectionEquiv E).symm (E.obj.unitHomEquivTop.symm s)).left

/-- `totalSpaceSection E s` is the underlying morphism of the point of `𝕍(E)` which
`totalSpaceSectionEquiv` assigns to the morphism `𝒪_X ⟶ E` of `s`. -/
lemma totalSpaceSection_def (s : Γ(E.obj, ⊤)) :
    totalSpaceSection E s =
      ((totalSpaceSectionEquiv E).symm (E.obj.unitHomEquivTop.symm s)).left :=
  (rfl)

/-- The morphism `X ⟶ 𝕍(E)` of a global section is a section of the projection. -/
@[reassoc (attr := simp)]
lemma totalSpaceSection_comp_totalSpaceProj (s : Γ(E.obj, ⊤)) :
    totalSpaceSection E s ≫ totalSpaceProj E = 𝟙 X :=
  -- `totalSpaceSectionEquiv` gives a morphism from `Over.mk (𝟙 X)` (`Over.mk_hom`).
  Over.w ((totalSpaceSectionEquiv E).symm (E.obj.unitHomEquivTop.symm s))

/-- A point `t : Y ⟶ 𝕍(E)` over `f : Y ⟶ X` is the restriction along `f` of the morphism of a global
section `s` exactly when the section of `f^* E` corresponding to `t` is the pullback of `s`. -/
lemma left_eq_comp_totalSpaceSection_iff (f : Y ⟶ X) (s : Γ(E.obj, ⊤))
    (t : Over.mk f ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    t.left = f ≫ totalSpaceSection E s ↔
      totalSpaceHomEquiv E (Over.mk f) t =
        (Scheme.Modules.unitHomEquivTop _).symm (f.pullbackSections E.obj ⊤ s) := by
  let g : Over.mk f ⟶ Over.mk (𝟙 X) := Over.homMk f
  let v : 𝟙_ X.Modules ⟶ E.obj := E.obj.unitHomEquivTop.symm s
  have hv : (Scheme.Modules.pullback f).map (v ≫ (Scheme.Modules.pullbackId X).inv.app E.obj) ≫
      (Scheme.Modules.pullbackComp f (𝟙 X)).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app E.obj =
      (Scheme.Modules.pullback f).map v := by
    rw [Scheme.Modules.pullbackComp_id_hom, ← Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_app]
    exact congrArg _ (Category.comp_id v)
  have ht : totalSpaceHomEquiv E (Over.mk f) (g ≫ (totalSpaceSectionEquiv E).symm v) =
      (Scheme.Modules.unitHomEquivTop _).symm (f.pullbackSections E.obj ⊤ s) := by
    rw [totalSpaceSectionEquiv_symm_apply, comp_totalSpaceHomEquiv_symm_apply,
      Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_symm_pullbackSections]
    -- `hv` is stated for `f`, which is the underlying morphism of `g` (`Over.homMk_left`).
    exact congrArg (_ ≫ ·) hv
  rw [← ht, (totalSpaceHomEquiv E _).apply_eq_iff_eq, totalSpaceSection_def]
  -- The underlying morphism of `g ≫ _` is `f ≫ _` (`Over.comp_left`).
  exact ⟨fun h ↦ Over.OverMorphism.ext h, fun h ↦ congrArg (·.left) h⟩

/-- A global section of `E` is determined by its morphism `X ⟶ 𝕍(E)`. -/
lemma totalSpaceSection_injective : Function.Injective (totalSpaceSection E) := fun s s' h ↦ by
  rw [totalSpaceSection_def, totalSpaceSection_def] at h
  exact E.obj.unitHomEquivTop.symm.injective
    ((totalSpaceSectionEquiv E).symm.injective (Over.OverMorphism.ext h))

/-- Two global sections of `E` are equal exactly when their morphisms `X ⟶ 𝕍(E)` are. -/
@[simp]
lemma totalSpaceSection_inj {s s' : Γ(E.obj, ⊤)} :
    totalSpaceSection E s = totalSpaceSection E s' ↔ s = s' :=
  (totalSpaceSection_injective E).eq_iff

/-- Every section `X ⟶ 𝕍(E)` of the projection is the morphism of a global section of `E`. -/
lemma exists_totalSpaceSection_eq (t : X ⟶ ((totalSpaceScheme X).obj E).left)
    (ht : t ≫ totalSpaceProj E = 𝟙 X) : ∃ s, totalSpaceSection E s = t := by
  obtain ⟨v, hv⟩ := (totalSpaceSectionEquiv E).symm.surjective (Over.homMk t ht)
  obtain ⟨s, rfl⟩ := E.obj.unitHomEquivTop.symm.surjective v
  -- The underlying morphism of `Over.homMk t ht` is `t` (`Over.homMk_left`).
  exact ⟨s, (totalSpaceSection_def E s).trans (congrArg (·.left) hv)⟩

/-- Along `f : Y ⟶ X`, the morphism `X ⟶ 𝕍(E)` of a global section `s` agrees with the zero section
exactly when the pullback of `s` along `f` is zero. -/
lemma comp_totalSpaceSection_eq_comp_totalSpaceZeroSection_iff (f : Y ⟶ X) (s : Γ(E.obj, ⊤)) :
    f ≫ totalSpaceSection E s = f ≫ totalSpaceZeroSection E ↔ f.pullbackSections E.obj ⊤ s = 0 := by
  have h := left_eq_comp_totalSpaceSection_iff E f s (toUnit (Over.mk f) ≫ ζ)
  rw [toUnit_comp_zero_left_eq_comp_totalSpaceZeroSection, totalSpaceHomEquiv_toUnit_comp_zero] at h
  -- `rw` cannot continue: the zero in `h` is a morphism of `Y.Modules`, whereas `unitHomEquivTop`
  -- is stated for the underlying sheaves of modules.
  exact eq_comm.trans (h.trans (eq_comm.trans ((Equiv.symm_apply_eq _).trans
    (Eq.congr_right (Scheme.Modules.unitHomEquivTop_zero _)))))

/-- The morphism `X ⟶ 𝕍(E)` of the zero section of `E` is the zero section of the total space. -/
@[simp]
lemma totalSpaceSection_zero : totalSpaceSection E 0 = totalSpaceZeroSection E := by
  simpa using (comp_totalSpaceSection_eq_comp_totalSpaceZeroSection_iff E (𝟙 X) 0).mpr
    (map_zero _)

/-- **Vanishing of a section of a vector bundle at a point.** The morphism `X ⟶ 𝕍(E)` of a global
section `s` maps `x` into the zero section exactly when `s` is zero in the fibre of `E` at `x`. -/
theorem totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff_pullbackSections_eq_zero
    (s : Γ(E.obj, ⊤)) (x : X) :
    totalSpaceSection E s x ∈ Set.range (totalSpaceZeroSection E) ↔
      (X.fromSpecResidueField x).pullbackSections E.obj ⊤ s = 0 := by
  rw [← comp_totalSpaceSection_eq_comp_totalSpaceZeroSection_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨x, ?_⟩⟩
  · obtain ⟨r, hr⟩ := Scheme.Hom.exists_comp_eq_of_isImmersion_of_range_subset
      (X.fromSpecResidueField x ≫ totalSpaceSection E s) (totalSpaceZeroSection E) (by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        exact h)
    have hr' : r = X.fromSpecResidueField x := by
      simpa using congr($hr ≫ totalSpaceProj E)
    rw [← hr, hr']
  · obtain ⟨y⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
    simpa [Scheme.fromSpecResidueField_apply] using congr($h y).symm

/-- **Vanishing read off the total space.** The morphism `X ⟶ 𝕍(L)` of a global section `s` of a
line bundle maps `x` into the zero section exactly when `x` is outside the nonvanishing locus of
`s`. -/
theorem totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (x : X) :
    totalSpaceSection ((InvertibleSheaf.toFiniteLocallyFree X).obj L) s x ∈
        Set.range (totalSpaceZeroSection ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) ↔
      x ∉ L.obj.nonvanishingLocus s := by
  rw [Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero s (by trivial), not_not,
    Scheme.Hom.pullbackSectionsLE_top]
  exact totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff_pullbackSections_eq_zero
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) s x

/-- **Lifting points of the total space from a closed subscheme.** If `H¹(X, E ⊗ I) = 0`, every
morphism `V(I) ⟶ 𝕍(E)` over `X` is the restriction of the morphism of a global section of `E`. -/
theorem exists_subschemeι_comp_totalSpaceSection_eq (I : X.IdealSheafData)
    (h : Subsingleton (Scheme.Modules.Cohomology (E.obj ⊗ I.sheaf) 1))
    (t : I.subscheme ⟶ ((totalSpaceScheme X).obj E).left)
    (ht : t ≫ totalSpaceProj E = I.subschemeι) :
    ∃ s : Γ(E.obj, ⊤), I.subschemeι ≫ totalSpaceSection E s = t := by
  let t' : Over.mk I.subschemeι ⟶
    (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) := Over.homMk t ht
  obtain ⟨s, hs⟩ := I.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one E h
    (Scheme.Modules.unitHomEquivTop _ (totalSpaceHomEquiv E _ t'))
  -- The underlying morphism of `t'` is `t` (`Over.homMk_left`).
  refine ⟨s, ((left_eq_comp_totalSpaceSection_iff E _ s t').mpr ?_).symm⟩
  exact (Equiv.eq_symm_apply _).mpr
    (hs.symm.trans (Scheme.Hom.pullbackSectionsLE_top _ _ s))

/-- The section of `(𝟙 Y ≫ f)^* M` which `totalSpaceHomEquiv_map_comp_totalSpacePullbackFst`
attaches to the pullback along `f` of a section `s` of `M` is the pullback of `s`. The equation
`M' = f^* M` is a hypothesis so that it can be eliminated. -/
private lemma unitHomEquivTop_symm_comp_pullbackId_inv_comp (f : Y ⟶ X) (M : X.Modules)
    {M' : Y.Modules} (h : M' = (Scheme.Modules.pullback f).obj M) (s : Γ(M, ⊤)) :
    (M'.unitHomEquivTop.symm ((eqToHom h.symm).app ⊤ (f.pullbackSections M ⊤ s)) ≫
        (Scheme.Modules.pullbackId Y).inv.app M') ≫
      eqToHom (congrArg (Scheme.Modules.pullback (𝟙 Y)).obj h) ≫
        (Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app M =
      (Scheme.Modules.unitHomEquivTop _).symm ((𝟙 Y ≫ f).pullbackSections M ⊤ s) := by
  subst h
  let P := (Scheme.Modules.pullback f).obj M
  have h1 : ((Scheme.Modules.pullbackId Y).inv.app P).app ⊤ (f.pullbackSections M ⊤ s) =
      (𝟙 Y : Y ⟶ Y).pullbackSections P ⊤ (f.pullbackSections M ⊤ s) := by
    conv_lhs => rw [← Scheme.Hom.pullbackSections_id P ⊤ (f.pullbackSections M ⊤ s)]
    exact ((Scheme.Modules.pullbackId Y).app P).modules_hom_inv_id_app_apply ⊤ _
  have h2 : ((Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app M).app ⊤
      ((𝟙 Y : Y ⟶ Y).pullbackSections P ⊤ (f.pullbackSections M ⊤ s)) =
        (𝟙 Y ≫ f).pullbackSections M ⊤ s :=
    (congrArg (fun x ↦ ((Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app M).app ⊤ x)
      (Scheme.Hom.pullbackSections_comp f M ⊤ (𝟙 Y) s)).symm.trans
        (((Scheme.Modules.pullbackComp (𝟙 Y) f).app M).modules_inv_hom_id_app_apply ⊤ _)
  -- `rw` cannot rewrite here: the composites mix the `Y.Modules` and underlying sheaf category
  -- instances, so the remaining steps are applied as terms.
  simp only [eqToHom_refl]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    ((congrArg (· ≫ _) ((Scheme.Modules.unitHomEquivTop_symm_comp _ _).trans
      (congrArg _ h1))).trans
        ((Scheme.Modules.unitHomEquivTop_symm_comp _ _).trans (congrArg _ h2)))

/-- The base change of total spaces along `f` carries the morphism of the pullback of a global
section `s` to the morphism of `s`. The transport is along
`FiniteLocallyFreeSheaf.pullback_obj_obj`, which identifies the sheaf underlying `f^* E`. -/
@[reassoc]
theorem totalSpaceSection_comp_totalSpacePullbackFst_left (f : Y ⟶ X) (s : Γ(E.obj, ⊤)) :
    totalSpaceSection ((FiniteLocallyFreeSheaf.pullback f).obj E)
        ((eqToHom (pullback_obj_obj f E).symm).app ⊤ (f.pullbackSections E.obj ⊤ s)) ≫
      (totalSpacePullbackFst f E).left = f ≫ totalSpaceSection E s := by
  let F := (FiniteLocallyFreeSheaf.pullback f).obj E
  let t := (totalSpaceSectionEquiv F).symm (F.obj.unitHomEquivTop.symm
    ((eqToHom (pullback_obj_obj f E).symm).app ⊤ (f.pullbackSections E.obj ⊤ s)))
  have ht : totalSpaceHomEquiv F (Over.mk (𝟙 Y)) t = _ :=
    (Equiv.eq_symm_apply _).mp (totalSpaceSectionEquiv_symm_apply F _)
  -- `(Over.map f).obj (Over.mk (𝟙 Y))` is `Over.mk (𝟙 Y ≫ f)`, and `(Over.map f).map t` has the
  -- same underlying morphism as `t` (`Over.map_map_left`).
  have h := (left_eq_comp_totalSpaceSection_iff E (𝟙 Y ≫ f) s
    ((Over.map f).map t ≫ totalSpacePullbackFst f E)).mpr
    ((totalSpaceHomEquiv_map_comp_totalSpacePullbackFst f E t).trans
      ((congrArg (· ≫ _) ht).trans
        (unitHomEquivTop_symm_comp_pullbackId_inv_comp f E.obj (pullback_obj_obj f E) s)))
  exact h.trans (congrArg (· ≫ _) (Category.id_comp f))

/-- The base change of total spaces along `f` carries the zero section to the zero section. -/
@[reassoc (attr := simp)]
theorem totalSpaceZeroSection_comp_totalSpacePullbackFst_left (f : Y ⟶ X) :
    totalSpaceZeroSection ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
      (totalSpacePullbackFst f E).left = f ≫ totalSpaceZeroSection E := by
  have h := totalSpaceSection_comp_totalSpacePullbackFst_left E f 0
  have h0 : (eqToHom (pullback_obj_obj f E).symm).app ⊤ (f.pullbackSections E.obj ⊤ 0) = 0 :=
    (congrArg _ (map_zero _)).trans (map_zero _)
  rwa [h0, totalSpaceSection_zero, totalSpaceSection_zero] at h

/-- The morphism of total spaces induced by `a : E ⟶ F` carries the morphism of a global section `s`
of `E` to the morphism of its image in `F`. -/
-- Not a `simp` lemma: `totalSpaceScheme_map` already simplifies the map in its left-hand side.
@[reassoc]
theorem totalSpaceSection_comp_map_left {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F)
    (s : Γ(E.obj, ⊤)) :
    totalSpaceSection E s ≫ ((totalSpaceScheme X).map a).left =
      totalSpaceSection F (a.hom.app ⊤ s) := by
  rw [totalSpaceSection_def, totalSpaceSection_def, ← Scheme.Modules.unitHomEquivTop_symm_comp]
  -- The left-hand side is the underlying morphism of a composite in `Over X` (`Over.comp_left`).
  exact congrArg (·.left) (totalSpaceSectionEquiv_symm_comp a (E.obj.unitHomEquivTop.symm s)).symm

/-- The morphism of total spaces induced by `a : E ⟶ F` carries the zero section to the zero
section. -/
-- Not a `simp` lemma: `totalSpaceScheme_map` already simplifies the map in its left-hand side.
@[reassoc]
theorem totalSpaceZeroSection_comp_map_left {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F) :
    totalSpaceZeroSection E ≫ ((totalSpaceScheme X).map a).left = totalSpaceZeroSection F := by
  rw [← totalSpaceSection_zero, totalSpaceSection_comp_map_left, map_zero, totalSpaceSection_zero]

/-- **Lifting points of the total space over `f` from a closed subscheme.** Let `K` be a finite
locally free sheaf on `Y` isomorphic to `f^* E`, with `H¹(Y, K ⊗ I) = 0`. Every morphism
`V(I) ⟶ 𝕍(E)` over the restriction of `f` extends to a morphism `Y ⟶ 𝕍(E)` over `f`. -/
theorem exists_subschemeι_comp_eq_of_subsingleton_cohomology_one {E : FiniteLocallyFreeSheaf X}
    (f : Y ⟶ X) {K : FiniteLocallyFreeSheaf Y} (e : K ≅ (FiniteLocallyFreeSheaf.pullback f).obj E)
    (I : Y.IdealSheafData) (hI : Subsingleton (Scheme.Modules.Cohomology (K.obj ⊗ I.sheaf) 1))
    {t : I.subscheme ⟶ ((totalSpaceScheme X).obj E).left}
    (ht : t ≫ totalSpaceProj E = I.subschemeι ≫ f) :
    ∃ t' : Y ⟶ ((totalSpaceScheme X).obj E).left,
      t' ≫ totalSpaceProj E = f ∧ I.subschemeι ≫ t' = t := by
  have ha := isPullback_map_left_comp_totalSpacePullbackFst_left f e
  obtain ⟨s, hs⟩ := exists_subschemeι_comp_totalSpaceSection_eq K I hI (ha.lift t I.subschemeι ht)
    (ha.lift_snd _ _ _)
  exact ⟨totalSpaceSection K s ≫ ((totalSpaceScheme Y).map e.hom).left ≫
      (totalSpacePullbackFst f E).left,
    by rw [Category.assoc, ha.w, totalSpaceSection_comp_totalSpaceProj_assoc],
    by rw [← Category.assoc, hs, ha.lift_fst]⟩

/-- **Base change of the total space of a line bundle, on classes.** If the line bundle `K` on `Y`
is isomorphic to the pullback of `L` along `f : Y ⟶ X`, then `𝕍(K)` is the base change of `𝕍(L)`
along `f`, by a morphism `a : 𝕍(K) ⟶ 𝕍(L)` for which the zero section of `𝕍(K)` is the preimage of
that of `𝕍(L)`. -/
theorem exists_isPullback_totalSpaceProj_of_mk_eq (f : Y ⟶ X) (K : InvertibleSheaf Y)
    (L : InvertibleSheaf X)
    (h : LineBundleClass.mk K = LineBundleClass.pullback f (LineBundleClass.mk L)) :
    ∃ a : ((totalSpaceScheme Y).obj ((InvertibleSheaf.toFiniteLocallyFree Y).obj K)).left ⟶
        ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).left,
      IsPullback a (totalSpaceProj _) (totalSpaceProj _) f ∧
        totalSpaceZeroSection _ ≫ a = f ≫ totalSpaceZeroSection _ ∧
        ∀ y, a y ∈ Set.range (totalSpaceZeroSection _) ↔
          y ∈ Set.range (totalSpaceZeroSection _) := by
  obtain ⟨e⟩ := (LineBundleClass.mk_eq_pullback_mk_iff f).mp h
  have ha := isPullback_map_left_comp_totalSpacePullbackFst_left f e
  have hz := (totalSpaceZeroSection_comp_map_left_assoc e.hom _).trans
    (totalSpaceZeroSection_comp_totalSpacePullbackFst_left _ f)
  refine ⟨_, ha, hz, fun y ↦ ?_⟩
  rw [Scheme.Pullback.range_section_of_isPullback ha (totalSpaceZeroSection_comp_totalSpaceProj _)
    (totalSpaceZeroSection_comp_totalSpaceProj _) hz, Set.mem_preimage]

section LineBundle

variable (f : Y ⟶ X) {K : InvertibleSheaf Y} {L : InvertibleSheaf X}
  (h : LineBundleClass.mk K = LineBundleClass.pullback f (LineBundleClass.mk L))

include h

/-- A global section `s` of a line bundle `K ≅ f^* L` on `Y` gives a morphism `t : Y ⟶ 𝕍(L)` over
`f` that maps a point into the zero section exactly when `s` vanishes there. -/
theorem exists_totalSpace_lift_of_section (s : Γ(K.obj, ⊤)) :
    ∃ t : Y ⟶ ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).left,
      t ≫ totalSpaceProj _ = f ∧
        ∀ y, t y ∈ Set.range (totalSpaceZeroSection _) ↔ y ∉ K.obj.nonvanishingLocus s := by
  obtain ⟨a, ha, -, har⟩ := exists_isPullback_totalSpaceProj_of_mk_eq f K L h
  refine ⟨totalSpaceSection ((InvertibleSheaf.toFiniteLocallyFree Y).obj K) s ≫ a, ?_, fun y ↦ ?_⟩
  · rw [Category.assoc, ha.w, totalSpaceSection_comp_totalSpaceProj_assoc]
  · rw [Scheme.Hom.comp_apply, har]
    exact totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff K s y

/-- A morphism `t : Y ⟶ 𝕍(L)` over `f` gives a global section of any line bundle `K ≅ f^* L` on `Y`
that vanishes exactly at the points which `t` maps into the zero section. -/
theorem exists_section_of_totalSpace_lift
    {t : Y ⟶ ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).left}
    (ht : t ≫ totalSpaceProj _ = f) :
    ∃ s : Γ(K.obj, ⊤),
      ∀ y, t y ∈ Set.range (totalSpaceZeroSection _) ↔ y ∉ K.obj.nonvanishingLocus s := by
  obtain ⟨a, ha, -, har⟩ := exists_isPullback_totalSpaceProj_of_mk_eq f K L h
  have hw : t ≫ totalSpaceProj _ = 𝟙 Y ≫ f := by rw [ht, Category.id_comp]
  obtain ⟨s, hs⟩ := exists_totalSpaceSection_eq _ (ha.lift t (𝟙 Y) hw) (ha.lift_snd _ _ _)
  refine ⟨s, fun y ↦ ?_⟩
  rw [← ha.lift_fst t (𝟙 Y) hw, Scheme.Hom.comp_apply, har, ← hs]
  exact totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff K s y

end LineBundle

end

end TauCeti.AlgebraicGeometry
