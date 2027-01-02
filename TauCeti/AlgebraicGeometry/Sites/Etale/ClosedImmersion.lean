/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Lifting
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Conservative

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

For coefficients in a suitable concrete Grothendieck abelian category, `i_*` is also exact. This is
checked after inverse image to `Z`, where `i^* i_* = 1`, and to the open complement of `Z`, where
direct images from `Z` vanish.

An étale sheaf `F` on `X` is *supported on `Z`* if the unit `F ⟶ i_* i^* F` is an isomorphism. These
sheaves form the essential image of `i_*`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isLocallyFull_smallEtaleBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.isCoverDense_smallEtaleBaseChange`: base change along a closed
  immersion is locally full and cover-dense.
* `AlgebraicGeometry.Scheme.Hom.fullyFaithfulSmallEtalePushforward`: `i_*` is fully faithful.
* `AlgebraicGeometry.Scheme.Hom.shortExact_map_smallEtalePushforward_of_isClosedImmersion`: direct
  image along a closed immersion is exact.
* `AlgebraicGeometry.Scheme.Hom.preservesFiniteColimits_smallEtalePushforward_of_isClosedImmersion`:
  the same result, as an instance.
* `CategoryTheory.Sheaf.IsSupportedOn`: sheaves supported on a closed subscheme.
* `CategoryTheory.Sheaf.isSupportedOn_iff_mem_essImage`: these are the sheaves in the essential
  image of `i_*`.

## References

* The Stacks Project, Section 59.46, Closed immersions and pushforward (tag 04E1).
-/

public section

universe u

open CategoryTheory Limits MorphismProperty TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- The graph of a morphism `φ : U_Z ⟶ V_Z` over `Z` between base changes of étale `X`-schemes, as a
morphism `c : U_Z ⟶ U ×_X V` and as an open immersion `s : U_Z ⟶ (U ×_X V)_Z`. -/
private theorem exists_isOpenImmersion_graph {U V : Scheme.{u}} (p : U ⟶ X) (q : V ⟶ X)
    [AlgebraicGeometry.Etale p] [AlgebraicGeometry.Etale q] (φ : pullback p i ⟶ pullback q i)
    (hφ : φ ≫ pullback.snd q i = pullback.snd p i) :
    ∃ (c : pullback p i ⟶ pullback p q) (s : pullback p i ⟶ pullback (pullback.fst p q ≫ p) i),
      IsOpenImmersion s ∧ c ≫ pullback.fst p q = pullback.fst p i ∧
        c ≫ pullback.snd p q = φ ≫ pullback.fst q i ∧
          s ≫ pullback.fst _ i = c ∧ s ≫ pullback.snd _ i = pullback.snd p i := by
  let c : pullback p i ⟶ pullback p q := pullback.lift (pullback.fst p i) (φ ≫ pullback.fst q i) (by
    rw [Category.assoc, pullback.condition, pullback.condition, reassoc_of% hφ])
  have hc₁ : c ≫ pullback.fst p q = pullback.fst p i := pullback.lift_fst _ _ _
  let s : pullback p i ⟶ pullback (pullback.fst p q ≫ p) i := pullback.lift c (pullback.snd p i) (by
    rw [reassoc_of% hc₁, pullback.condition])
  have hs₁ : s ≫ pullback.fst _ i = c := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd _ i = pullback.snd p i := pullback.lift_snd _ _ _
  -- `s` is a section of the projection `r` to `U_Z`, which is étale
  let r : pullback (pullback.fst p q ≫ p) i ⟶ pullback p i := pullback.lift
    (pullback.fst _ i ≫ pullback.fst p q) (pullback.snd _ i)
    ((Category.assoc _ _ _).trans pullback.condition)
  have hr : s ≫ r = 𝟙 _ := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, reassoc_of% hs₁, hc₁, Category.id_comp])
    (by rw [Category.assoc, pullback.lift_snd, hs₂, Category.id_comp])
  have : AlgebraicGeometry.Etale r := by
    have : AlgebraicGeometry.Etale (r ≫ pullback.snd p i) :=
      (pullback.lift_snd _ _ _ : r ≫ pullback.snd p i = _) ▸ inferInstance
    exact .of_comp r (pullback.snd p i)
  exact ⟨c, s, s.isOpenImmersion_of_comp_eq_id hr, hc₁, pullback.lift_snd _ _ _, hs₁, hs₂⟩

/-- Let `t : P ⟶ U` be a morphism of `X`-schemes and `c : U_Z ⟶ P` a morphism which lifts to an open
immersion `s : U_Z ⟶ P_Z`. If `W` is an open subscheme of `P` with trace the image of `s`, then the
base change `a : W_Z ⟶ U_Z` of `W ⟶ U` followed by `c` is the projection `W_Z ⟶ W ⟶ P`. -/
private theorem comp_eq_fst_comp_ι_of_preimage_eq_range {U P : Scheme.{u}} {p : U ⟶ X} {t : P ⟶ U}
    {c : pullback p i ⟶ P} {s : pullback p i ⟶ pullback (t ≫ p) i} [IsOpenImmersion s]
    (hc : c ≫ t = pullback.fst p i) (hs₁ : s ≫ pullback.fst _ i = c)
    (hs₂ : s ≫ pullback.snd _ i = pullback.snd p i) {W : P.Opens}
    (hW : pullback.fst (t ≫ p) i ⁻¹' W = Set.range s)
    {a : pullback (W.ι ≫ t ≫ p) i ⟶ pullback p i}
    (ha₁ : a ≫ pullback.fst p i = pullback.fst _ i ≫ W.ι ≫ t)
    (ha₂ : a ≫ pullback.snd p i = pullback.snd _ i) :
    a ≫ c = pullback.fst _ i ≫ W.ι := by
  let m : pullback (W.ι ≫ t ≫ p) i ⟶ pullback (t ≫ p) i := pullback.lift
    (pullback.fst _ i ≫ W.ι) (pullback.snd _ i) ((Category.assoc _ _ _).trans pullback.condition)
  have hm₁ : m ≫ pullback.fst _ i = pullback.fst _ i ≫ W.ι := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ i = pullback.snd _ i := pullback.lift_snd _ _ _
  have hm : Set.range m ⊆ Set.range s := by
    rintro _ ⟨z, rfl⟩
    rw [← hW, Set.mem_preimage, ← Scheme.Hom.comp_apply, hm₁, Scheme.Hom.comp_apply]
    exact W.range_ι.subset (Set.mem_range_self _)
  have hl : IsOpenImmersion.lift s m hm ≫ s = m := IsOpenImmersion.lift_fac _ _ _
  have ha : a = IsOpenImmersion.lift s m hm := pullback.hom_ext
    (by rw [ha₁, ← hc, ← hs₁, Category.assoc, reassoc_of% hl, reassoc_of% hm₁])
    (by rw [ha₂, ← hs₂, reassoc_of% hl, hm₂])
  rw [← hs₁, ha, reassoc_of% hl, hm₁]

/-- **Base change along an immersion is locally full** on étale schemes: a morphism `U_Z ⟶ V_Z`
between base changes of étale `X`-schemes is locally on `U_Z` the base change of a morphism of étale
`X`-schemes. Only the topology of the immersion matters, so this holds for preimmersions. -/
instance isLocallyFull_smallEtaleBaseChange [IsPreimmersion i] :
    i.smallEtaleBaseChange.IsLocallyFull (smallEtaleTopology Z) where
  functorPushforward_imageSieve_mem {U V} φ := by
    have : AlgebraicGeometry.Etale (U.hom : U.left ⟶ X) := U.prop
    have : AlgebraicGeometry.Etale (V.hom : V.left ⟶ X) := V.prop
    let φ' : pullback U.hom i ⟶ pullback V.hom i := φ.left
    obtain ⟨c, s, _, hc₁, hc₂, hs₁, hs₂⟩ :=
      i.exists_isOpenImmersion_graph U.hom V.hom φ' (MorphismProperty.Over.w φ)
    -- an open subscheme `W` of `U ×_X V` whose trace on the base change is the graph of `φ`
    obtain ⟨W₀, hW₀, hWs⟩ := (pullback.fst (pullback.fst U.hom V.hom ≫ U.hom)
      i).isEmbedding.isOpen_iff.mp s.isOpenEmbedding.isOpen_range
    let W : (pullback U.hom V.hom).Opens := ⟨W₀, hW₀⟩
    let T : X.Etale := Etale.mk (W.ι ≫ pullback.fst U.hom V.hom ≫ U.hom)
    let a : T ⟶ U := MorphismProperty.Over.homMk (W.ι ≫ pullback.fst U.hom V.hom)
      (Category.assoc _ _ _)
    let b : T ⟶ V := MorphismProperty.Over.homMk (W.ι ≫ pullback.snd U.hom V.hom)
      ((Category.assoc _ _ _).trans (congrArg (W.ι ≫ ·) pullback.condition.symm))
    let a' : pullback T.hom i ⟶ pullback U.hom i := (i.smallEtaleBaseChange.map a).left
    have ha₁ : a' ≫ pullback.fst U.hom i =
        pullback.fst T.hom i ≫ W.ι ≫ pullback.fst U.hom V.hom :=
      i.smallEtaleBaseChange_map_left_fst a
    have ha₂ : a' ≫ pullback.snd U.hom i = pullback.snd T.hom i :=
      i.smallEtaleBaseChange_map_left_snd a
    have ha : a' ≫ c = pullback.fst T.hom i ≫ W.ι :=
      i.comp_eq_fst_comp_ι_of_preimage_eq_range hc₁ hs₁ hs₂ hWs ha₁ ha₂
    -- `W_Z ⟶ U_Z` has a section, because the graph of `φ` lands in `W`
    have hc : Set.range c ⊆ Set.range W.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι, ← hs₁, Scheme.Hom.comp_apply]
      exact hWs.symm.subset (Set.mem_range_self z)
    let r : pullback U.hom i ⟶ pullback T.hom i := pullback.lift (IsOpenImmersion.lift W.ι c hc)
      (pullback.snd U.hom i)
      ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (by rw [reassoc_of% hc₁, pullback.condition]))
    have hr : r ≫ a' = 𝟙 _ := pullback.hom_ext
      (by rw [Category.assoc, ha₁, pullback.lift_fst_assoc, IsOpenImmersion.lift_fac_assoc, hc₁,
        Category.id_comp])
      (by rw [Category.assoc, ha₂, pullback.lift_snd, Category.id_comp])
    refine (mem_smallEtaleTopology_iff _).2 fun x ↦ ⟨_, i.smallEtaleBaseChange.map a, r x,
      Sieve.image_mem_functorPushforward _ _ ⟨b, i.smallEtaleBaseChange_hom_ext ?_⟩,
      (Scheme.Hom.comp_apply r a' x).symm.trans (by rw [hr]; rfl)⟩
    have hb : b.left = W.ι ≫ pullback.snd U.hom V.hom :=
      congrArg CommaMorphism.left (MorphismProperty.Over.homMk_hom _ _ _)
    have haφ : (i.smallEtaleBaseChange.map a ≫ φ).left = a' ≫ φ' :=
      MorphismProperty.Comma.comp_left _ _
    have h : pullback.fst T.hom i ≫ W.ι ≫ pullback.snd U.hom V.hom =
        (a' ≫ φ') ≫ pullback.fst V.hom i := by
      rw [Category.assoc, ← hc₂, reassoc_of% ha]
    exact (i.smallEtaleBaseChange_map_left_fst b).trans <| (congrArg (_ ≫ ·) hb).trans <|
      h.trans (congrArg (· ≫ pullback.fst V.hom i) haφ.symm)

/-- **Étale schemes lift locally along closed immersions**: every étale `Z`-scheme is covered by
base changes of étale `X`-schemes. -/
instance isCoverDense_smallEtaleBaseChange [IsClosedImmersion i] :
    i.smallEtaleBaseChange.IsCoverDense (smallEtaleTopology Z) where
  is_cover V := by
    have hV := i.isBasis_essImage_smallEtaleBaseChange_of_isAffineOpen
      (fun _ hU _ _ v _ ↦ i.exists_etale_isPullback_SpecMap_morphismRestrict hU v) V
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
  .ofFullyFaithful _

end FullyFaithful

section DirectImage

variable [IsClosedImmersion i]
  {A : Type*} [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [∀ S : Scheme.{u}, (smallEtaleTopology S).HasSheafCompose (CategoryTheory.forget A)]

include FA CD

/-- **Direct image along a closed immersion is exact**: `i_*` sends short exact sequences of étale
sheaves on `Z` to short exact sequences on `X`. -/
theorem shortExact_map_smallEtalePushforward_of_isClosedImmersion
    {T : ShortComplex (Sheaf (smallEtaleTopology Z) A)} (hT : T.ShortExact) :
    (T.map (i.smallEtalePushforward A)).ShortExact := by
  let V : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hV : IsCompl (Set.range i) (Set.range V.ι) := by
    rw [Scheme.Opens.range_ι]
    exact isCompl_compl
  have h (F : Sheaf (smallEtaleTopology Z) A) :
      IsZero ((V.ι.smallEtalePullback A).obj ((i.smallEtalePushforward A).obj F)) :=
    V.ι.isZero_smallEtalePullback_smallEtalePushforward_obj i hV.disjoint F
  rw [V.ι.shortExact_iff_shortExact_map_smallEtalePullback i hV.symm.sup_eq_top]
  constructor
  · have : IsIso ((T.map (i.smallEtalePushforward A)).map (V.ι.smallEtalePullback A)).f :=
      (h T.X₁).isIso (h T.X₂) _
    exact (ShortComplex.Splitting.ofIsIsoOfIsZero _ this (h T.X₃)).shortExact
  · exact ShortComplex.shortExact_of_iso
      (T.mapNatIso (asIso (i.smallEtaleAdjunction A).counit)).symm hT

/-- Direct image along a closed immersion preserves finite colimits of étale sheaves. As a right
adjoint it also preserves finite limits, so it is an exact functor. -/
instance preservesFiniteColimits_smallEtalePushforward_of_isClosedImmersion :
    PreservesFiniteColimits (i.smallEtalePushforward A) :=
  have h : PreservesFiniteLimits (i.smallEtalePushforward A) ∧
      PreservesFiniteColimits (i.smallEtalePushforward A) :=
    ((i.smallEtalePushforward A).exact_tfae.out 1 4).1 fun _ hT ↦
      i.shortExact_map_smallEtalePushforward_of_isClosedImmersion hT
  h.2

end DirectImage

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

/-- Being supported on `Z` is invariant under isomorphism of sheaves. -/
theorem isSupportedOn_iff_of_iso {F G : Sheaf (smallEtaleTopology X) A} (e : F ≅ G) :
    F.IsSupportedOn i ↔ G.IsSupportedOn i :=
  NatTrans.isIso_app_iff_of_iso (i.smallEtaleAdjunction A).unit e

/-- A sheaf isomorphic to a sheaf supported on `Z` is supported on `Z`. -/
theorem IsSupportedOn.of_iso {F G : Sheaf (smallEtaleTopology X) A} (hF : F.IsSupportedOn i)
    (e : F ≅ G) : G.IsSupportedOn i :=
  (isSupportedOn_iff_of_iso i e).1 hF

variable [IsClosedImmersion i]

/-- **The sheaves supported on `Z` are the direct images of sheaves on `Z`**, up to isomorphism. -/
theorem isSupportedOn_iff_mem_essImage (F : Sheaf (smallEtaleTopology X) A) :
    F.IsSupportedOn i ↔ (i.smallEtalePushforward A).essImage F :=
  (i.smallEtaleAdjunction A).isIso_unit_app_iff_mem_essImage

/-- The direct image of a sheaf on `Z` is supported on `Z`. -/
theorem isSupportedOn_smallEtalePushforward_obj (G : Sheaf (smallEtaleTopology Z) A) :
    ((i.smallEtalePushforward A).obj G).IsSupportedOn i :=
  (isSupportedOn_iff_mem_essImage i _).2 (Functor.obj_mem_essImage _ G)

end CategoryTheory.Sheaf
