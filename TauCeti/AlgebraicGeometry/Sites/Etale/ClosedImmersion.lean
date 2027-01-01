/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Lifting
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Gluing

/-!
# Direct image along a closed immersion on the small étale site

For a closed immersion `i : Z ⟶ X`, the direct image `i_*` of sheaves on the small étale sites is
fully faithful, with values in an arbitrary category. This follows from two properties of base
change along `i`, as a functor from étale `X`-schemes to étale `Z`-schemes.

* It is cover-dense: every étale `Z`-scheme is covered by base changes of étale `X`-schemes. This is
  the local lifting of étale schemes along closed immersions.
* It is locally full: a morphism `U_Z ⟶ V_Z` of base changes is, locally on `U_Z`, the base change
  of a morphism of étale `X`-schemes. Indeed, its graph is an open subscheme of `(U ×_X V)_Z`, so it
  is the trace of an open subscheme `W` of `U ×_X V`, and `W ⟶ U` and `W ⟶ V` induce the given
  morphism.

An étale sheaf `F` on `X` is *supported on `Z`* if the unit `F ⟶ i_* i^* F` is an isomorphism. These
sheaves form the essential image of `i_*`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isLocallyFull_smallEtaleBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.isCoverDense_smallEtaleBaseChange`: base change along a closed
  immersion is locally full and cover-dense.
* `AlgebraicGeometry.Scheme.Hom.fullyFaithfulSmallEtalePushforward`: `i_*` is fully faithful.
* `AlgebraicGeometry.Scheme.Hom.isIso_smallEtaleAdjunction_counit`: `i^* i_* F ⟶ F` is an
  isomorphism.
* `CategoryTheory.Sheaf.IsSupportedOn`: sheaves supported on a closed subscheme.
* `CategoryTheory.Sheaf.isSupportedOn_iff_essImage`: these are the sheaves in the essential image
  of `i_*`.

## References

* The Stacks Project, Section 59.46, Closed immersions and pushforward (tag 04E1).
-/

public section

universe u

open CategoryTheory Limits MorphismProperty TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- **Base change along an immersion is locally full** on étale schemes: a morphism `U_Z ⟶ V_Z`
between base changes of étale `X`-schemes is locally on `U_Z` the base change of a morphism of étale
`X`-schemes. Only the topology of the immersion matters, so this holds for preimmersions. -/
instance isLocallyFull_smallEtaleBaseChange [IsPreimmersion i] :
    i.smallEtaleBaseChange.IsLocallyFull (smallEtaleTopology Z) where
  functorPushforward_imageSieve_mem {U V} φ := by
    have : AlgebraicGeometry.Etale (U.hom : U.left ⟶ X) := U.prop
    have : AlgebraicGeometry.Etale (V.hom : V.left ⟶ X) := V.prop
    let UZ : Scheme.{u} := pullback U.hom i
    let P : Scheme.{u} := pullback U.hom V.hom
    let q : P ⟶ X := pullback.fst U.hom V.hom ≫ U.hom
    let φ' : UZ ⟶ pullback V.hom i := φ.left
    have hφ : φ' ≫ pullback.snd V.hom i = pullback.snd U.hom i := MorphismProperty.Over.w φ
    -- the graph of `φ`, as a morphism to `U ×_X V`, and its lift `s` to the base change
    let c : UZ ⟶ P := pullback.lift (pullback.fst U.hom i) (φ' ≫ pullback.fst V.hom i) (by
      rw [Category.assoc, pullback.condition, pullback.condition, reassoc_of% hφ])
    have hc₁ : c ≫ pullback.fst U.hom V.hom = pullback.fst U.hom i := pullback.lift_fst _ _ _
    have hc₂ : c ≫ pullback.snd U.hom V.hom = φ' ≫ pullback.fst V.hom i := pullback.lift_snd _ _ _
    let s : UZ ⟶ pullback q i := pullback.lift c (pullback.snd U.hom i) (by
      rw [reassoc_of% hc₁, pullback.condition])
    have hs₁ : s ≫ pullback.fst q i = c := pullback.lift_fst _ _ _
    have hs₂ : s ≫ pullback.snd q i = pullback.snd U.hom i := pullback.lift_snd _ _ _
    have : Mono s := by
      let p : pullback q i ⟶ UZ := pullback.lift (pullback.fst q i ≫ pullback.fst U.hom V.hom)
        (pullback.snd q i) ((Category.assoc _ _ _).trans pullback.condition)
      have hp : s ≫ p = 𝟙 UZ := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, reassoc_of% hs₁, hc₁, Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, hs₂, Category.id_comp])
      exact (SplitMono.mk p hp).mono
    have : AlgebraicGeometry.Etale s := by
      have : AlgebraicGeometry.Etale (s ≫ pullback.snd q i) := hs₂ ▸ inferInstance
      exact .of_comp s (pullback.snd q i)
    have : IsOpenImmersion s := .of_etale_of_universallyInjective s
    -- an open subscheme `W` of `U ×_X V` whose trace on the base change is the graph of `φ`
    obtain ⟨W, hW, hWs⟩ :=
      (pullback.fst q i).isEmbedding.isOpen_iff.mp s.isOpenEmbedding.isOpen_range
    let W' : P.Opens := ⟨W, hW⟩
    let T : X.Etale := Etale.mk (W'.ι ≫ q)
    let a : T ⟶ U := MorphismProperty.Over.homMk (W'.ι ≫ pullback.fst U.hom V.hom)
      (Category.assoc _ _ _)
    let b : T ⟶ V := MorphismProperty.Over.homMk (W'.ι ≫ pullback.snd U.hom V.hom)
      ((Category.assoc _ _ _).trans (congrArg (W'.ι ≫ ·) pullback.condition.symm))
    let Ga : pullback (W'.ι ≫ q) i ⟶ UZ := (i.smallEtaleBaseChange.map a).left
    let Gb : pullback (W'.ι ≫ q) i ⟶ pullback V.hom i := (i.smallEtaleBaseChange.map b).left
    have ha₁ : Ga ≫ pullback.fst U.hom i =
        pullback.fst (W'.ι ≫ q) i ≫ W'.ι ≫ pullback.fst U.hom V.hom :=
      i.smallEtaleBaseChange_map_left_fst a
    have ha₂ : Ga ≫ pullback.snd U.hom i = pullback.snd (W'.ι ≫ q) i :=
      i.smallEtaleBaseChange_map_left_snd a
    have hb₁ : Gb ≫ pullback.fst V.hom i =
        pullback.fst (W'.ι ≫ q) i ≫ W'.ι ≫ pullback.snd U.hom V.hom :=
      i.smallEtaleBaseChange_map_left_fst b
    -- the base change of `W ⟶ U` followed by the graph is the base change of the inclusion of `W`
    have hGa : Ga ≫ c = pullback.fst (W'.ι ≫ q) i ≫ W'.ι := by
      let m : pullback (W'.ι ≫ q) i ⟶ pullback q i := pullback.lift
        (pullback.fst (W'.ι ≫ q) i ≫ W'.ι) (pullback.snd (W'.ι ≫ q) i)
        ((Category.assoc _ _ _).trans pullback.condition)
      have hm₁ : m ≫ pullback.fst q i = pullback.fst (W'.ι ≫ q) i ≫ W'.ι := pullback.lift_fst _ _ _
      have hm₂ : m ≫ pullback.snd q i = pullback.snd (W'.ι ≫ q) i := pullback.lift_snd _ _ _
      have hm : Set.range m ⊆ Set.range s := by
        rintro _ ⟨z, rfl⟩
        rw [← hWs, Set.mem_preimage, ← Scheme.Hom.comp_apply, hm₁, Scheme.Hom.comp_apply]
        exact (pullback.fst (W'.ι ≫ q) i z).property
      have ht : IsOpenImmersion.lift s m hm ≫ s = m := IsOpenImmersion.lift_fac _ _ _
      have hGat : Ga = IsOpenImmersion.lift s m hm := pullback.hom_ext
        (by rw [ha₁, ← hc₁, ← hs₁, Category.assoc, reassoc_of% ht, reassoc_of% hm₁])
        (by rw [ha₂, ← hs₂, reassoc_of% ht, hm₂])
      rw [← hs₁, hGat, reassoc_of% ht, hm₁]
    rw [mem_smallEtaleTopology_iff]
    intro x
    have hc : Set.range c ⊆ Set.range W'.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι, ← hs₁, Scheme.Hom.comp_apply]
      exact hWs.symm.subset (Set.mem_range_self z)
    let r : UZ ⟶ pullback (W'.ι ≫ q) i := pullback.lift (IsOpenImmersion.lift W'.ι c hc)
      (pullback.snd U.hom i) (by
        rw [IsOpenImmersion.lift_fac_assoc, reassoc_of% hc₁, pullback.condition])
    have hr : r ≫ Ga = 𝟙 UZ := pullback.hom_ext
      (by rw [Category.assoc, ha₁, pullback.lift_fst_assoc, IsOpenImmersion.lift_fac_assoc, hc₁,
        Category.id_comp])
      (by rw [Category.assoc, ha₂, pullback.lift_snd, Category.id_comp])
    refine ⟨_, i.smallEtaleBaseChange.map a, r x, Sieve.image_mem_functorPushforward _ _
      ⟨b, i.smallEtaleBaseChange_hom_ext ?_⟩, ?_⟩
    · change Gb ≫ pullback.fst V.hom i = (Ga ≫ φ') ≫ pullback.fst V.hom i
      rw [hb₁, Category.assoc, ← hc₂, reassoc_of% hGa]
    · exact (Scheme.Hom.comp_apply r Ga x).symm.trans (by rw [hr]; rfl)

/-- **Étale schemes lift locally along closed immersions**: every étale `Z`-scheme is covered by
base changes of étale `X`-schemes. -/
instance isCoverDense_smallEtaleBaseChange [IsClosedImmersion i] :
    i.smallEtaleBaseChange.IsCoverDense (smallEtaleTopology Z) where
  is_cover V := by
    have hV := i.isBasis_essImage_smallEtaleBaseChange_of_isAffineOpen (fun U hU V _ v _ ↦ by
      have : IsAffine U := hU
      have : IsClosedImmersion (i ∣_ U) :=
        IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance U
      obtain ⟨W, w, g, _, hw, hg⟩ := exists_etale_isPullback_SpecMap_of_surjective
        (i ∣_ U).appTop.hom ((i ∣_ U).app_surjective ⊤ (isAffineOpen_top U)) v
      exact ⟨W, w, g, hw, hg⟩) V
    rw [mem_smallEtaleTopology_iff]
    intro x
    obtain ⟨(W : V.left.Opens), ⟨U, ⟨e⟩⟩, hxW, -⟩ :=
      Opens.isBasis_iff_nbhd.mp hV (Opens.mem_top x)
    let j : Etale.mk (W.ι ≫ V.hom) ⟶ V := MorphismProperty.Over.homMk W.ι rfl
    exact ⟨_, j, ⟨x, hxW⟩, ⟨⟨U, e.inv, e.hom ≫ j, by simp⟩⟩, rfl⟩

section FullyFaithful

variable [IsClosedImmersion i] (A : Type*) [Category* A]

/-- **Direct image along a closed immersion is fully faithful** on small étale sheaves. -/
noncomputable def fullyFaithfulSmallEtalePushforward : (i.smallEtalePushforward A).FullyFaithful :=
  have : (i.smallEtalePushforward A).Full :=
    Functor.IsCoverDense.full_sheafPushforwardContinuous _ _ _
  have : (i.smallEtalePushforward A).Faithful :=
    Functor.IsCoverDense.faithful_sheafPushforwardContinuous _ _ _
  .ofFullyFaithful _

instance full_smallEtalePushforward : (i.smallEtalePushforward A).Full :=
  (i.fullyFaithfulSmallEtalePushforward A).full

instance faithful_smallEtalePushforward : (i.smallEtalePushforward A).Faithful :=
  (i.fullyFaithfulSmallEtalePushforward A).faithful

/-- For a closed immersion `i`, the counit `i^* i_* F ⟶ F` is an isomorphism. -/
instance isIso_smallEtaleAdjunction_counit [(i.smallEtalePushforward A).IsRightAdjoint] :
    IsIso (i.smallEtaleAdjunction A).counit :=
  inferInstance

end FullyFaithful

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Sheaf

open AlgebraicGeometry Scheme

variable {X Z : Scheme.{u}} (i : Z ⟶ X) {A : Type*} [Category* A]
  [(i.smallEtalePushforward A).IsRightAdjoint]

/-- An étale sheaf `F` on `X` is **supported on** a closed subscheme `i : Z ⟶ X` if the unit
`F ⟶ i_* i^* F` is an isomorphism. -/
def IsSupportedOn (F : Sheaf (smallEtaleTopology X) A) : Prop :=
  IsIso ((i.smallEtaleAdjunction A).unit.app F)

theorem isSupportedOn_iff (F : Sheaf (smallEtaleTopology X) A) :
    F.IsSupportedOn i ↔ IsIso ((i.smallEtaleAdjunction A).unit.app F) :=
  .rfl

variable [IsClosedImmersion i]

/-- **The sheaves supported on `Z` are the direct images of sheaves on `Z`**, up to isomorphism. -/
theorem isSupportedOn_iff_essImage (F : Sheaf (smallEtaleTopology X) A) :
    F.IsSupportedOn i ↔ (i.smallEtalePushforward A).essImage F :=
  (i.smallEtaleAdjunction A).isIso_unit_app_iff_mem_essImage

/-- The direct image of a sheaf on `Z` is supported on `Z`. -/
theorem isSupportedOn_smallEtalePushforward_obj (G : Sheaf (smallEtaleTopology Z) A) :
    ((i.smallEtalePushforward A).obj G).IsSupportedOn i :=
  (isSupportedOn_iff_essImage i _).2 (Functor.obj_mem_essImage _ G)

end CategoryTheory.Sheaf
