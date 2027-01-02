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
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# The zero section of a total space and the vanishing of sections

Let `E` be a finite locally free sheaf on a scheme `X`, with geometric total space
`𝕍(E) = Spec_X (Sym E^∨)` and projection `𝕍(E) ⟶ X`. A global section `s` of `E` is a morphism
`X ⟶ 𝕍(E)` splitting the projection (`totalSpaceSection`, from
`TauCeti.AlgebraicGeometry.VectorBundle.Sections`), and the section `0` is the zero section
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
* The projection `𝕍(f^* E) ⟶ 𝕍(E)` is compatible with zero sections
  (`totalSpaceZeroSection_comp_totalSpacePullbackFst_left`).
* If the line bundle `K` on `Y` is isomorphic to `f^* L`, then `𝕍(K)` is the base change of `𝕍(L)`
  along `f`, compatibly with the zero sections (`exists_isPullback_totalSpaceProj_of_mk_eq`). So
  global sections of `K` correspond to morphisms `Y ⟶ 𝕍(L)` over `f`, with the same vanishing
  (`exists_totalSpace_lift_of_section`, `exists_section_of_totalSpace_lift`).

For a rank-zero bundle the projection is an isomorphism with inverse the zero section
(`isIso_totalSpaceProj_of_rank_zero`).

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

/-- The projection of the total space of a vector bundle of rank zero is an isomorphism.
Every section of its pullback to a scheme over the base is zero. -/
theorem isIso_totalSpaceProj_of_rank_zero (E : FixedRank X 0) : IsIso (totalSpaceProj E.obj) := by
  let T := (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E.obj)
  have hz : IsZero ((Scheme.Modules.pullback T.hom).obj E.obj.obj) :=
    Scheme.Modules.isVectorBundleOfRank_zero_iff.mp
      (Scheme.Modules.isVectorBundleOfRank_pullback T.hom E.isVectorBundleOfRank_obj_obj)
  let t : T ⟶ T := Over.homMk (totalSpaceProj E.obj ≫ totalSpaceZeroSection E.obj)
    (by
      change totalSpaceProj E.obj ≫ totalSpaceZeroSection E.obj ≫ totalSpaceProj E.obj =
        totalSpaceProj E.obj
      rw [totalSpaceZeroSection_comp_totalSpaceProj, Category.comp_id])
  have ht : t = 𝟙 T := (totalSpaceHomEquiv E.obj T).injective (hz.eq_of_tgt _ _)
  exact ⟨⟨totalSpaceZeroSection E.obj, congrArg (fun g : T ⟶ T ↦ g.left) ht,
    totalSpaceZeroSection_comp_totalSpaceProj E.obj⟩⟩

/-- The zero point of the group scheme `𝕍(E)` over a scheme `T` over `X` is the structure morphism
`T ⟶ X` followed by the zero section. -/
-- Not a `simp` lemma: `Over.comp_left` already simplifies its left-hand side.
lemma toUnit_comp_zero_left_eq_comp_totalSpaceZeroSection (T : Over X) :
    (toUnit T ≫ (ζ : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj E))).left = T.hom ≫ totalSpaceZeroSection E := by
  rw [Over.comp_left, Over.toUnit_left, totalSpaceZeroSection_def]

/-- The zero section of the total space of a vector bundle is a closed immersion. -/
instance isClosedImmersion_totalSpaceZeroSection : IsClosedImmersion (totalSpaceZeroSection E) :=
  (totalSpaceZeroSection E).isClosedImmersion_of_comp_eq_id
    (totalSpaceZeroSection_comp_totalSpaceProj E)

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

/-- The base change of total spaces along `f` carries the zero section to the zero section. -/
@[reassoc (attr := simp)]
theorem totalSpaceZeroSection_comp_totalSpacePullbackFst_left (f : Y ⟶ X) :
    totalSpaceZeroSection ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
      (totalSpacePullbackFst f E).left = f ≫ totalSpaceZeroSection E := by
  have h := totalSpaceSection_comp_totalSpacePullbackFst_left E f 0
  have h0 : (eqToHom (pullback_obj_obj f E).symm).app ⊤ (f.pullbackSections E.obj ⊤ 0) = 0 :=
    (congrArg _ (map_zero _)).trans (map_zero _)
  rwa [h0, totalSpaceSection_zero, totalSpaceSection_zero] at h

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
theorem exists_comp_totalSpaceProj_eq_and_subschemeι_comp_eq {E : FiniteLocallyFreeSheaf X}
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
