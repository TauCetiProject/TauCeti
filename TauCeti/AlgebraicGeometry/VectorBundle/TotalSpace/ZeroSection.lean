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
* For a line bundle, `s` maps a point into the zero section exactly when the point lies outside the
  nonvanishing locus of `s` (`totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff`).
* If `H¹(X, E ⊗ I) = 0`, every morphism `V(I) ⟶ 𝕍(E)` over `X` is the restriction of a global
  section (`exists_subschemeι_comp_totalSpaceSection_eq`).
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

/-- The zero section is a section of the projection. -/
@[reassoc (attr := simp)]
lemma totalSpaceZeroSection_comp_totalSpaceProj :
    totalSpaceZeroSection E ≫ totalSpaceProj E = 𝟙 X :=
  Over.w (ζ : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))

/-- The projection of the total space of a vector bundle is affine. -/
instance isAffineHom_totalSpaceProj : IsAffineHom (totalSpaceProj E) :=
  ((totalSpaceScheme X).obj E).prop

/-- The zero section of the total space of a vector bundle is a closed immersion. -/
instance isClosedImmersion_totalSpaceZeroSection : IsClosedImmersion (totalSpaceZeroSection E) := by
  have : IsClosedImmersion (totalSpaceZeroSection E ≫ totalSpaceProj E) := by
    rw [totalSpaceZeroSection_comp_totalSpaceProj]; infer_instance
  exact .of_comp (totalSpaceZeroSection E) (totalSpaceProj E)

/-- The morphism `X ⟶ 𝕍(E)` of a global section of `E`. -/
def totalSpaceSection (s : Γ(E.obj, ⊤)) : X ⟶ ((totalSpaceScheme X).obj E).left :=
  ((totalSpaceSectionEquiv E).symm (E.obj.unitHomEquivTop.symm s)).left

/-- The morphism `X ⟶ 𝕍(E)` of a global section is a section of the projection. -/
@[reassoc (attr := simp)]
lemma totalSpaceSection_comp_totalSpaceProj (s : Γ(E.obj, ⊤)) :
    totalSpaceSection E s ≫ totalSpaceProj E = 𝟙 X :=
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
  have hv : (Scheme.Modules.pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map
      (v ≫ (Scheme.Modules.pullbackId X).inv.app E.obj) ≫
        (Scheme.Modules.pullbackComp f (𝟙 X)).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr (Over.w g)).hom.app E.obj =
      (Scheme.Modules.unitHomEquivTop _).symm (f.pullbackSections E.obj ⊤ s) := by
    refine (congrArg (_ ≫ ·) ?_).trans
      (Scheme.Modules.unitHomEquivTop_symm_pullbackSections f E.obj s).symm
    refine (congrArg (_ ≫ ·) (Scheme.Modules.pullbackComp_id_hom f E.obj)).trans ?_
    rw [← Functor.map_comp, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg _ (Category.comp_id _)
  have ht : g ≫ (totalSpaceSectionEquiv E).symm v = (totalSpaceHomEquiv E (Over.mk f)).symm
      ((Scheme.Modules.unitHomEquivTop _).symm (f.pullbackSections E.obj ⊤ s)) :=
    (congrArg (g ≫ ·) (totalSpaceSectionEquiv_symm_apply E v)).trans
      ((comp_totalSpaceHomEquiv_symm_apply E g _).trans
        (congrArg (totalSpaceHomEquiv E (Over.mk f)).symm hv))
  exact ⟨fun h ↦ (Equiv.eq_symm_apply _).mp ((Over.OverMorphism.ext h).trans ht),
    fun h ↦ congrArg (·.left) (((Equiv.eq_symm_apply _).mpr h).trans ht.symm)⟩

/-- Every section `X ⟶ 𝕍(E)` of the projection is the morphism of a global section of `E`. -/
lemma exists_totalSpaceSection_eq (t : X ⟶ ((totalSpaceScheme X).obj E).left)
    (ht : t ≫ totalSpaceProj E = 𝟙 X) : ∃ s, totalSpaceSection E s = t :=
  ⟨E.obj.unitHomEquivTop (totalSpaceSectionEquiv E (Over.homMk t ht)),
    congrArg (·.left) ((congrArg (totalSpaceSectionEquiv E).symm (Equiv.symm_apply_apply _ _)).trans
      (Equiv.symm_apply_apply (totalSpaceSectionEquiv E) _))⟩

/-- Along `f : Y ⟶ X`, the morphism `X ⟶ 𝕍(E)` of a global section `s` agrees with the zero section
exactly when the pullback of `s` along `f` is zero. -/
lemma comp_totalSpaceSection_eq_comp_totalSpaceZeroSection_iff (f : Y ⟶ X) (s : Γ(E.obj, ⊤)) :
    f ≫ totalSpaceSection E s = f ≫ totalSpaceZeroSection E ↔ f.pullbackSections E.obj ⊤ s = 0 := by
  have h := left_eq_comp_totalSpaceSection_iff E f s (toUnit (Over.mk f) ≫ ζ)
  have h0 : (toUnit (Over.mk f) ≫ (ζ : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj
    ((totalSpaceScheme X).obj E))).left = f ≫ totalSpaceZeroSection E := by
    refine congrArg (· ≫ totalSpaceZeroSection E) ?_
    simp
  rw [h0] at h
  refine eq_comm.trans (h.trans ?_)
  refine (Equiv.eq_symm_apply _).trans (eq_comm.trans (Eq.congr_right ?_))
  exact (congrArg _ (totalSpaceHomEquiv_toUnit_comp_zero E (Over.mk f))).trans
    (Scheme.Modules.unitHomEquivTop_zero _)

/-- The morphism `X ⟶ 𝕍(E)` of the zero section of `E` is the zero section of the total space. -/
@[simp]
lemma totalSpaceSection_zero : totalSpaceSection E 0 = totalSpaceZeroSection E := by
  simpa using (comp_totalSpaceSection_eq_comp_totalSpaceZeroSection_iff E (𝟙 X) 0).mpr
    (map_zero _)

/-- **Vanishing read off the total space.** The morphism `X ⟶ 𝕍(L)` of a global section `s` of a
line bundle maps `x` into the zero section exactly when `x` is outside the nonvanishing locus of
`s`. -/
theorem totalSpaceSection_apply_mem_range_totalSpaceZeroSection_iff (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (x : X) :
    totalSpaceSection ((InvertibleSheaf.toFiniteLocallyFree X).obj L) s x ∈
        Set.range (totalSpaceZeroSection ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) ↔
      x ∉ L.obj.nonvanishingLocus s := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  rw [Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero s (by trivial), not_not,
    Scheme.Hom.pullbackSectionsLE_top]
  refine Iff.trans ?_
    (comp_totalSpaceSection_eq_comp_totalSpaceZeroSection_iff E (X.fromSpecResidueField x) s)
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Scheme.Hom.exists_comp_eq_of_isImmersion_of_range_subset
      (X.fromSpecResidueField x ≫ totalSpaceSection E s) (totalSpaceZeroSection E) (by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        exact h)
    have hr' : r = X.fromSpecResidueField x := by
      simpa using congr($hr ≫ totalSpaceProj E)
    rw [← hr, hr']
  · intro h
    obtain ⟨y⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
    refine ⟨x, ?_⟩
    simpa [Scheme.fromSpecResidueField_apply] using congr($h y).symm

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
  refine ⟨s, ((left_eq_comp_totalSpaceSection_iff E _ s t').mpr ?_).symm⟩
  exact (Equiv.eq_symm_apply _).mpr
    (hs.symm.trans (Scheme.Hom.pullbackSectionsLE_top _ _ s))

/-- The total space of `f^* E` is the base change of the total space of `E` along `f`. -/
theorem isPullback_totalSpacePullbackFst_left (f : Y ⟶ X) :
    IsPullback (totalSpacePullbackFst f E).left
      (totalSpaceProj ((FiniteLocallyFreeSheaf.pullback f).obj E)) (totalSpaceProj E) f := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ ((MorphismProperty.Over.forget _ _ Y ⋙
    Over.forget Y).mapIso ((totalSpaceSchemeBaseChangeIso f).app E)) ?_ ?_
  · exact Over.w (totalSpacePullbackFst f E)
  · exact totalSpaceSchemeBaseChangeIso_hom_app_left_fst f E
  · exact Over.w ((MorphismProperty.Over.forget _ _ Y).map
      ((totalSpaceSchemeBaseChangeIso f).hom.app E))

/-- The base change of total spaces along `f` carries the zero section to the zero section. -/
theorem totalSpaceZeroSection_comp_totalSpacePullbackFst_left (f : Y ⟶ X) :
    totalSpaceZeroSection ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
      (totalSpacePullbackFst f E).left = f ≫ totalSpaceZeroSection E := by
  let F := (FiniteLocallyFreeSheaf.pullback f).obj E
  let z : Over.mk (𝟙 Y) ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((totalSpaceScheme Y).obj F) :=
    toUnit (Over.mk (𝟙 Y)) ≫ ζ
  have hz : totalSpaceHomEquiv F (Over.mk (𝟙 Y)) z = 0 := totalSpaceHomEquiv_toUnit_comp_zero F _
  have h1 := totalSpaceHomEquiv_map_comp_totalSpacePullbackFst f E z
  have h2 : (Over.map f).map z ≫ totalSpacePullbackFst f E = toUnit _ ≫ ζ := by
    apply (totalSpaceHomEquiv E _).injective
    refine h1.trans (Eq.trans ?_ (totalSpaceHomEquiv_toUnit_comp_zero E _).symm)
    exact (congrArg (· ≫ _) hz).trans zero_comp
  have h3 : ((Over.map f).map z).left ≫ (totalSpacePullbackFst f E).left =
      (toUnit ((Over.map f).obj (Over.mk (𝟙 Y)))).left ≫ totalSpaceZeroSection E :=
    congrArg (·.left) h2
  have h4 : ((Over.map f).map z).left = totalSpaceZeroSection F :=
    (congrArg (· ≫ totalSpaceZeroSection F) (by simp : (toUnit (Over.mk (𝟙 Y))).left = 𝟙 Y)).trans
      (Category.id_comp _)
  have h5 : (toUnit ((Over.map f).obj (Over.mk (𝟙 Y)))).left = f := by simp
  rwa [h4, h5] at h3

/-- The morphism of total spaces induced by `a : E ⟶ F` carries the zero section to the zero
section. -/
theorem totalSpaceZeroSection_comp_map_left {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F) :
    totalSpaceZeroSection E ≫ ((totalSpaceScheme X).map a).left = totalSpaceZeroSection F :=
  congrArg (·.left) (IsAddMonHom.zero_hom
    ((MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a)))

/-- If `a : K ⟶ L` is a base change of `f : Y ⟶ X`, sections of `K ⟶ Y` and `L ⟶ X` compatible with
`a` form a cartesian square, so the image of the first is the preimage of that of the second. -/
private lemma mem_range_iff_of_isPullback {K L : Scheme.{u}} {a : K ⟶ L} {k : K ⟶ Y} {l : L ⟶ X}
    {f : Y ⟶ X} (ha : IsPullback a k l f) {zK : Y ⟶ K} {zL : X ⟶ L} (hzK : zK ≫ k = 𝟙 Y)
    (hzL : zL ≫ l = 𝟙 X) (hz : zK ≫ a = f ≫ zL) (y : K) :
    a y ∈ Set.range zL ↔ y ∈ Set.range zK := by
  have h : IsPullback f zK zL a := .of_bot (v₂₁ := k) (v₂₂ := l) (h₃₁ := f)
    (by rw [hzK, hzL]; exact .of_vert_isIso ⟨by simp⟩) hz.symm ha
  rw [Scheme.Pullback.range_snd_of_isPullback h, Set.mem_preimage]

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
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  let L' := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let e' : (InvertibleSheaf.toFiniteLocallyFree Y).obj K ≅
      (FiniteLocallyFreeSheaf.pullback f).obj L' :=
    ObjectProperty.isoMk _ (e ≪≫ eqToIso ((InvertibleSheaf.pullback_obj_obj f L).trans
      (FiniteLocallyFreeSheaf.pullback_obj_obj f L').symm))
  have : IsIso ((totalSpaceScheme Y).map e'.hom).left :=
    inferInstanceAs (IsIso ((MorphismProperty.Over.forget _ _ Y ⋙ Over.forget Y).map
      ((totalSpaceScheme Y).map e'.hom)))
  have hw : ((totalSpaceScheme Y).map e'.hom).left ≫ totalSpaceProj _ = totalSpaceProj _ ≫ 𝟙 Y :=
    (Over.w ((MorphismProperty.Over.forget _ _ Y).map ((totalSpaceScheme Y).map e'.hom))).trans
      (Category.comp_id _).symm
  have ha := (IsPullback.of_horiz_isIso ⟨hw⟩).paste_horiz
    (isPullback_totalSpacePullbackFst_left L' f)
  rw [Category.id_comp] at ha
  have hz := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (totalSpaceZeroSection_comp_map_left e'.hom)).trans
      (totalSpaceZeroSection_comp_totalSpacePullbackFst_left L' f))
  exact ⟨_, ha, hz, mem_range_iff_of_isPullback ha (totalSpaceZeroSection_comp_totalSpaceProj _)
    (totalSpaceZeroSection_comp_totalSpaceProj _) hz⟩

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

/-- **Lifting points of the total space over `f` from a closed subscheme.** Let `K ≅ f^* L` be a
line bundle on `Y` with `H¹(Y, K ⊗ I) = 0`. Every morphism `V(I) ⟶ 𝕍(L)` over the restriction of `f`
extends to a morphism `Y ⟶ 𝕍(L)` over `f`. -/
theorem exists_subschemeι_comp_eq_of_subsingleton_cohomology_one (I : Y.IdealSheafData)
    (hI : Subsingleton (Scheme.Modules.Cohomology (K.obj ⊗ I.sheaf) 1))
    {t : I.subscheme ⟶
      ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).left}
    (ht : t ≫ totalSpaceProj _ = I.subschemeι ≫ f) :
    ∃ t' : Y ⟶ ((totalSpaceScheme X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).left,
      t' ≫ totalSpaceProj _ = f ∧ I.subschemeι ≫ t' = t := by
  obtain ⟨a, ha, -, -⟩ := exists_isPullback_totalSpaceProj_of_mk_eq f K L h
  obtain ⟨s, hs⟩ := exists_subschemeι_comp_totalSpaceSection_eq
    ((InvertibleSheaf.toFiniteLocallyFree Y).obj K) I hI (ha.lift t I.subschemeι ht)
    (ha.lift_snd _ _ _)
  exact ⟨totalSpaceSection _ s ≫ a,
    by rw [Category.assoc, ha.w, totalSpaceSection_comp_totalSpaceProj_assoc],
    by rw [← Category.assoc, hs, ha.lift_fst]⟩

end LineBundle

end

end TauCeti.AlgebraicGeometry
