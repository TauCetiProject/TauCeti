/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Equivariant.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Extensive
import TauCeti.CategoryTheory.Inserter.Limits
import TauCeti.CategoryTheory.NatTrans.IsoLocus

/-!
# The Galois category of equivariant finite étale covers

Let `φ : S ⟶ S` be an endomorphism of a scheme. The finite étale `S`-schemes equivariant for `φ`
(`TauCeti.FiniteEtaleScheme.Equivariant φ`) form a `CategoryTheory.PreGaloisCategory`, with
finite limits, finite coproducts and quotients by finite groups computed on underlying finite étale
`S`-schemes. If the only open and closed subsets of `S` stable under `φ` are `∅` and `S`, the
geometric fibre at any geometric point of `S` is a fibre functor. The scheme `S` itself need not be
connected: the category plays the role of the finite étale covers of the quotient of `S` by `φ`.

An equivariant scheme is a finite étale scheme `T` with an isomorphism `T ≅ φ^* T`, that is, an
object of the inserter of the identity and base change along `φ` whose structure morphism is
invertible. Base change along `φ` preserves finite limits, finite coproducts and quotients by finite
groups, so these exist for equivariant schemes and are computed on finite étale `S`-schemes.

## Main definitions

* `TauCeti.FiniteEtaleScheme.Equivariant.clopenSubscheme`: an open and closed subscheme of an
  equivariant scheme stable under the endomorphism, as an equivariant scheme.

## Main results

* `TauCeti.FiniteEtaleScheme.Equivariant.hasLimitsOfShape`,
  `TauCeti.FiniteEtaleScheme.Equivariant.preservesLimitsOfShape_forget`,
  `TauCeti.FiniteEtaleScheme.Equivariant.hasColimitsOfShape` and
  `TauCeti.FiniteEtaleScheme.Equivariant.preservesColimitsOfShape_forget`: limits and colimits which
  base change along `φ` preserves exist and are computed on finite étale `S`-schemes. In particular
  this holds for finite limits, finite coproducts and quotients by finite groups.
* `TauCeti.FiniteEtaleScheme.Equivariant.epi_iff_surjective`: epimorphisms of equivariant schemes
  are the surjective morphisms.
* `PreGaloisCategory (TauCeti.FiniteEtaleScheme.Equivariant φ)` for every endomorphism `φ`.
* `TauCeti.FiniteEtaleScheme.Equivariant.fiberFunctor_forget_comp_fiber`: geometric fibre functors
  are fibre functors if there are no nontrivial stable open and closed subsets.
* `TauCeti.FiniteEtaleScheme.Equivariant.isConnected_iff`: an equivariant scheme is a connected
  object exactly when it is nonempty and has no nontrivial open and closed subset stable under its
  endomorphism.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§4–5.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme.Equivariant

variable {S : Scheme.{u}} {φ : S ⟶ S}

section Limits

variable (φ) in
/-- The objects of the inserter of the identity and base change along `φ` with invertible structure
morphism. -/
private abbrev isIsoHom : ObjectProperty (Inserter (𝟭 (FiniteEtaleScheme S)) (pullback φ)) :=
  NatTrans.isoLocus (Inserter.τ (𝟭 _) (pullback φ))

/-- The morphism `T ⟶ φ^* T` given by the endomorphism of an equivariant scheme `T`. -/
private noncomputable def toPullback (T : Equivariant φ) : T.cover ⟶ (pullback φ).obj T.cover :=
  ObjectProperty.homMk (Over.homMk
    ((isPullback_pullbackFst φ T.cover).lift T.act T.cover.obj.hom T.act_hom)
    (IsPullback.lift_snd ..))

private theorem toPullback_fst (T : Equivariant φ) :
    (toPullback T).hom.left ≫ pullbackFst φ T.cover = T.act :=
  IsPullback.lift_fst ..

private instance (T : Equivariant φ) : IsIso (toPullback T) := by
  rw [← ObjectProperty.isIso_hom_iff, ← isIso_iff_of_reflects_iso _ (Over.forget S),
    Over.forget_map]
  exact (IsPullback.isoIsPullback _ _ T.isPullback (isPullback_pullbackFst φ T.cover)).isIso_hom

/-- A morphism of finite étale schemes commutes with the endomorphisms of equivariant schemes if and
only if it commutes with the morphisms `T ⟶ φ^* T`. -/
private theorem comp_toPullback_iff {T T' : Equivariant φ} (α : T.cover ⟶ T'.cover) :
    α ≫ toPullback T' = toPullback T ≫ (pullback φ).map α ↔
      T.act ≫ α.hom.left = α.hom.left ≫ T'.act := by
  have h₁ : (α ≫ toPullback T').hom.left ≫ pullbackFst φ T'.cover = α.hom.left ≫ T'.act := by
    simp [toPullback_fst]
  have h₂ : (toPullback T ≫ (pullback φ).map α).hom.left ≫ pullbackFst φ T'.cover =
      T.act ≫ α.hom.left := by
    rw [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc, pullback_map_fst,
      reassoc_of% toPullback_fst T]
  refine ⟨fun h ↦ by rw [← h₁, ← h₂, h], fun h ↦ ObjectProperty.hom_ext _
    (Over.OverMorphism.ext ((isPullback_pullbackFst φ T'.cover).hom_ext (by rw [h₁, h₂, h]) ?_))⟩
  rw [Over.w, Over.w]

variable (φ) in
/-- Equivariant finite étale schemes as finite étale schemes `T` with an isomorphism `T ≅ φ^* T`. -/
private noncomputable def toInserter : Equivariant φ ⥤ (isIsoHom φ).FullSubcategory :=
  (isIsoHom φ).lift
    { obj T := { obj := T.cover, hom := toPullback T }
      map α := { hom := α.hom, comm := (comp_toPullback_iff α.hom).mpr α.comm } }
    fun T ↦ (NatTrans.isoLocus_iff _ _).mpr (inferInstance : IsIso (toPullback T))

private instance : (toInserter φ).Faithful where
  map_injective h := hom_ext congr(($h).hom.hom)

private instance : (toInserter φ).Full where
  map_surjective α := ⟨⟨α.hom.hom, (comp_toPullback_iff α.hom.hom).mp α.hom.comm⟩, rfl⟩

private instance : (toInserter φ).EssSurj where
  mem_essImage E := by
    have hE : IsIso E.obj.hom := (NatTrans.isoLocus_iff _ _).mp E.property
    let e := ((finiteEtaleSchemeProperty S).ι ⋙ Over.forget S).mapIso (asIso E.obj.hom)
    let T : Equivariant φ :=
      { cover := E.obj.obj
        act := E.obj.hom.hom.left ≫ pullbackFst φ E.obj.obj
        isPullback := (isPullback_pullbackFst φ E.obj.obj).of_iso
          e.symm (.refl _) (.refl _) (.refl _) (by simp [e]) (by simp [e]) (by simp) (by simp) }
    have hT : toPullback T = E.obj.hom := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((isPullback_pullbackFst φ _).hom_ext (toPullback_fst T) (by rw [Over.w, Over.w])))
    -- The structure morphism of `(toInserter φ).obj T` is `toPullback T` by definition.
    have h : (𝟭 _).map (𝟙 E.obj.obj) ≫ E.obj.hom = toPullback T ≫ (pullback φ).map (𝟙 _) := by
      simp [hT]
    exact ⟨T, ⟨(isIsoHom φ).isoMk (Inserter.mkIso (Iso.refl E.obj.obj) h)⟩⟩

private instance : (toInserter φ).IsEquivalence where

variable {J : Type*} [Category* J]

section

variable [HasLimitsOfShape J (FiniteEtaleScheme S)] [PreservesLimitsOfShape J (pullback φ)]

private instance : (isIsoHom φ).IsClosedUnderLimitsOfShape J := by
  have h : isIsoHom φ = fun E ↦ IsIso E.hom := funext fun E ↦ propext (NatTrans.isoLocus_iff _ E)
  rw [h]
  exact Inserter.isClosedUnderLimitsOfShape_isIso_hom (𝟭 _) (pullback φ)

/-- Equivariant finite étale schemes have limits of shape `J` if finite étale `S`-schemes have them
and base change along `φ` preserves them. -/
instance hasLimitsOfShape : HasLimitsOfShape J (Equivariant φ) :=
  Adjunction.hasLimitsOfShape_of_equivalence (toInserter φ)

/-- Limits of equivariant finite étale schemes which base change along `φ` preserves are computed on
finite étale `S`-schemes. -/
instance preservesLimitsOfShape_forget : PreservesLimitsOfShape J (forget φ) :=
  -- `forget φ` is this composite by definition.
  inferInstanceAs (PreservesLimitsOfShape J (toInserter φ ⋙ (isIsoHom φ).ι ⋙ Inserter.proj _ _))

end

section

variable [HasColimitsOfShape J (FiniteEtaleScheme S)] [PreservesColimitsOfShape J (pullback φ)]

/-- Equivariant finite étale schemes have colimits of shape `J` if finite étale `S`-schemes have
them and base change along `φ` preserves them. -/
instance hasColimitsOfShape : HasColimitsOfShape J (Equivariant φ) :=
  Adjunction.hasColimitsOfShape_of_equivalence (toInserter φ)

/-- Colimits of equivariant finite étale schemes which base change along `φ` preserves are computed
on finite étale `S`-schemes. -/
instance preservesColimitsOfShape_forget : PreservesColimitsOfShape J (forget φ) :=
  -- `forget φ` is this composite by definition.
  inferInstanceAs (PreservesColimitsOfShape J (toInserter φ ⋙ (isIsoHom φ).ι ⋙ Inserter.proj _ _))

end

instance : HasFiniteLimits (Equivariant φ) := ⟨fun _ _ _ ↦ inferInstance⟩

/-- Finite limits of equivariant finite étale schemes are computed on finite étale `S`-schemes. -/
instance : PreservesFiniteLimits (forget φ) := ⟨fun _ _ _ ↦ inferInstance⟩

instance : HasFiniteCoproducts (Equivariant φ) := ⟨fun _ ↦ inferInstance⟩

/-- Finite coproducts of equivariant finite étale schemes are computed on finite étale
`S`-schemes. -/
instance : PreservesFiniteCoproducts (forget φ) := ⟨fun _ ↦ inferInstance⟩

end Limits

/-- The scheme underlying a product of equivariant finite étale schemes is their fibre product over
`S`. -/
theorem isPullback_of_binaryFan_isLimit {T T' : Equivariant φ} {c : BinaryFan T T'}
    (hc : IsLimit c) :
    IsPullback c.fst.hom.hom.left c.snd.hom.hom.left T.cover.obj.hom T'.cover.obj.hom :=
  -- `(forget φ).map` sends the projections `c.fst` and `c.snd` to `c.fst.hom` and `c.snd.hom` by
  -- definition, see `forget_map`.
  FiniteEtaleScheme.isPullback_of_binaryFan_isLimit
    (mapIsLimitOfPreservesOfIsLimit (forget φ) _ _ (hc.ofIsoLimit (isoBinaryFanMk c)))

section Clopen

variable {T T' : Equivariant φ}

/-- The underlying morphism of a monomorphism of equivariant schemes is a monomorphism. -/
instance mono_hom (i : T ⟶ T') [Mono i] : Mono i.hom :=
  -- `(forget φ).map i` is `i.hom` by definition, see `forget_map`.
  inferInstanceAs (Mono ((forget φ).map i))

/-- The image of a morphism of equivariant schemes is stable under the endomorphism of the
target. -/
theorem act_preimage_range (α : T ⟶ T') :
    T'.act ⁻¹' Set.range α.hom.hom.left = Set.range α.hom.hom.left :=
  (Scheme.Pullback.range_snd_of_isPullback (isPullback_hom_left α)).symm

private theorem range_comp_act_subset (U : T.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T.cover.obj.left)) (h : T.act ⁻¹ᵁ U = U) :
    Set.range ((FiniteEtaleScheme.clopenSubschemeι U hU).hom.left ≫ T.act) ⊆
      Set.range (FiniteEtaleScheme.clopenSubschemeι U hU).hom.left := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    FiniteEtaleScheme.range_clopenSubschemeι_hom_left, Set.image_subset_iff]
  exact congr(($h : Set T.cover.obj.left)).ge

/-- An open and closed subscheme `U` of an equivariant scheme `T` which is stable under the
endomorphism of `T` is equivariant, through the restriction of the endomorphism. -/
-- Exposed, since the two sides of `clopenSubschemeι_hom` have the same type only by unfolding
-- `clopenSubscheme`.
@[expose]
noncomputable def clopenSubscheme (U : T.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T.cover.obj.left)) (h : T.act ⁻¹ᵁ U = U) : Equivariant φ where
  cover := FiniteEtaleScheme.clopenSubscheme U hU
  act := IsOpenImmersion.lift (FiniteEtaleScheme.clopenSubschemeι U hU).hom.left
    ((FiniteEtaleScheme.clopenSubschemeι U hU).hom.left ≫ T.act)
    (by exact range_comp_act_subset U hU h)
  isPullback := by
    have hr : (FiniteEtaleScheme.clopenSubschemeι U hU).hom.left.opensRange = U :=
      SetLike.coe_injective (FiniteEtaleScheme.range_clopenSubschemeι_hom_left U hU)
    have h' : IsPullback _ _ _ T.act := (IsOpenImmersion.isPullback
      (IsOpenImmersion.lift (FiniteEtaleScheme.clopenSubschemeι U hU).hom.left
        ((FiniteEtaleScheme.clopenSubschemeι U hU).hom.left ≫ T.act)
        (range_comp_act_subset U hU h))
      (FiniteEtaleScheme.clopenSubschemeι U hU).hom.left
      (FiniteEtaleScheme.clopenSubschemeι U hU).hom.left T.act
      (IsOpenImmersion.lift_fac ..).symm (by rw [hr, h]))
    rw [← Over.w (FiniteEtaleScheme.clopenSubschemeι U hU).hom]
    exact h'.paste_vert T.isPullback

/-- The finite étale scheme underlying an equivariant open and closed subscheme. -/
@[simp]
theorem clopenSubscheme_cover (U : T.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T.cover.obj.left)) (h : T.act ⁻¹ᵁ U = U) :
    (clopenSubscheme U hU h).cover = FiniteEtaleScheme.clopenSubscheme U hU :=
  (rfl)

/-- The inclusion of an equivariant open and closed subscheme. -/
noncomputable def clopenSubschemeι (U : T.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T.cover.obj.left)) (h : T.act ⁻¹ᵁ U = U) :
    clopenSubscheme U hU h ⟶ T where
  hom := FiniteEtaleScheme.clopenSubschemeι U hU
  comm := IsOpenImmersion.lift_fac _ _ (range_comp_act_subset U hU h)

/-- The finite étale morphism underlying the inclusion of an equivariant open and closed
subscheme. -/
@[simp]
theorem clopenSubschemeι_hom (U : T.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T.cover.obj.left)) (h : T.act ⁻¹ᵁ U = U) :
    (clopenSubschemeι U hU h).hom = FiniteEtaleScheme.clopenSubschemeι U hU :=
  (rfl)

/-- The image of the inclusion of an equivariant open and closed subscheme `U` is `U`. -/
theorem range_clopenSubschemeι_hom_left (U : T.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T.cover.obj.left)) (h : T.act ⁻¹ᵁ U = U) :
    Set.range (clopenSubschemeι U hU h).hom.hom.left = U :=
  FiniteEtaleScheme.range_clopenSubschemeι_hom_left U hU

/-- The inclusion of an equivariant open and closed subscheme is a monomorphism. -/
instance (U : T.cover.obj.left.Opens) (hU : IsClosed (U : Set T.cover.obj.left))
    (h : T.act ⁻¹ᵁ U = U) : Mono (clopenSubschemeι U hU h) :=
  -- `(forget φ).map` sends the inclusion to that of `FiniteEtaleScheme` by definition, see
  -- `forget_map` and `clopenSubschemeι_hom`.
  (forget φ).mono_of_mono_map
    (inferInstanceAs (Mono (FiniteEtaleScheme.clopenSubschemeι U hU)))

/-- A morphism of equivariant schemes whose image lies in a stable open and closed subset `U` of the
target factors through the equivariant scheme `U`. -/
noncomputable def clopenSubschemeLift (U : T'.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T'.cover.obj.left)) (h : T'.act ⁻¹ᵁ U = U) (g : T ⟶ T')
    (hg : Set.range g.hom.hom.left ⊆ U) : T ⟶ clopenSubscheme U hU h where
  hom := FiniteEtaleScheme.clopenSubschemeLift U hU g.hom hg
  comm := by
    have hl : (FiniteEtaleScheme.clopenSubschemeLift U hU g.hom hg).hom.left ≫
        (FiniteEtaleScheme.clopenSubschemeι U hU).hom.left = g.hom.hom.left :=
      congr(($(FiniteEtaleScheme.clopenSubschemeLift_ι U hU g.hom hg)).hom.left)
    refine (cancel_mono (FiniteEtaleScheme.clopenSubschemeι U hU).hom.left).mp ?_
    -- The middle object `(clopenSubscheme U hU h).cover` is the open and closed subscheme `U` of
    -- `T'.cover` only by unfolding, see `clopenSubscheme_cover`. Rewriting does not see through
    -- this, so associativity and the compatibility of the inclusion are applied as terms.
    refine (Category.assoc _ _ _).trans (.trans ?_ (Category.assoc _ _ _).symm)
    rw [hl, g.comm, ← hl, Category.assoc]
    exact congrArg _ (clopenSubschemeι U hU h).comm.symm

/-- The finite étale morphism underlying the factorization through an equivariant open and closed
subscheme. -/
@[simp]
theorem clopenSubschemeLift_hom (U : T'.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T'.cover.obj.left)) (h : T'.act ⁻¹ᵁ U = U) (g : T ⟶ T')
    (hg : Set.range g.hom.hom.left ⊆ U) :
    (clopenSubschemeLift U hU h g hg).hom = FiniteEtaleScheme.clopenSubschemeLift U hU g.hom hg :=
  (rfl)

/-- The factorization through an equivariant open and closed subscheme composes with the inclusion
to the given morphism. -/
@[reassoc (attr := simp)]
theorem clopenSubschemeLift_ι (U : T'.cover.obj.left.Opens)
    (hU : IsClosed (U : Set T'.cover.obj.left)) (h : T'.act ⁻¹ᵁ U = U) (g : T ⟶ T')
    (hg : Set.range g.hom.hom.left ⊆ U) :
    clopenSubschemeLift U hU h g hg ≫ clopenSubschemeι U hU h = g :=
  hom_ext (FiniteEtaleScheme.clopenSubschemeLift_ι U hU g.hom hg)

end Clopen

section PreGaloisCategory

variable {T T' : Equivariant φ}

/-- Every monomorphism of equivariant finite étale schemes is the inclusion of a direct summand. -/
theorem exists_isColimit_binaryCofanMk_of_mono (i : T ⟶ T') [Mono i] :
    ∃ (Z : Equivariant φ) (u : Z ⟶ T'), Nonempty (IsColimit (BinaryCofan.mk i u)) := by
  let U : T'.cover.obj.left.Opens :=
    ⟨(Set.range i.hom.hom.left)ᶜ, i.hom.hom.left.isClosedMap.isClosed_range.isOpen_compl⟩
  have hU : IsClosed (U : Set T'.cover.obj.left) :=
    i.hom.hom.left.isOpenEmbedding.isOpen_range.isClosed_compl
  have h : T'.act ⁻¹ᵁ U = U := SetLike.coe_injective congr(($(act_preimage_range i))ᶜ)
  have hc : IsCompl (Set.range i.hom.hom.left) (Set.range (clopenSubschemeι U hU h).hom.hom.left) :=
    (range_clopenSubschemeι_hom_left U hU h).symm ▸ isCompl_compl
  obtain ⟨hc⟩ := nonempty_isColimit_binaryCofanMk_of_isCompl_range i.hom _ hc
  have : ReflectsColimitsOfShape (Discrete WalkingPair) (forget φ) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  -- `(forget φ).map` sends the two inclusions to `i.hom` and `(clopenSubschemeι U hU h).hom` by
  -- definition, see `forget_map`.
  exact ⟨_, clopenSubschemeι U hU h, ⟨isColimitOfReflects (forget φ)
    ((isColimitMapCoconeBinaryCofanEquiv _ _ _).symm hc)⟩⟩

/-- **Equivariant finite étale schemes form a pre-Galois category.** -/
instance : PreGaloisCategory (Equivariant φ) where
  hasQuotientsByFiniteGroups _ := inferInstance
  monoInducesIsoOnDirectSummand i := exists_isColimit_binaryCofanMk_of_mono i

/-- A morphism of equivariant schemes whose underlying morphism of schemes is surjective is an
epimorphism. -/
theorem epi_of_surjective (g : T ⟶ T') [Surjective g.hom.hom.left] : Epi g :=
  -- `(forget φ).map g` is `g.hom` by definition, see `forget_map`.
  (forget φ).epi_of_epi_map (FiniteEtaleScheme.epi_of_surjective g.hom)

/-- The morphism of schemes underlying an epimorphism of equivariant schemes is surjective. -/
instance surjective_hom_left (g : T ⟶ T') [Epi g] : Surjective g.hom.hom.left := by
  -- The image `W` of `g` is a direct summand through which `g` factors, so its inclusion is an
  -- epimorphism, hence an isomorphism.
  let W : T'.cover.obj.left.Opens := ⟨_, g.hom.hom.left.isOpenMap.isOpen_range⟩
  have hW : IsClosed (W : Set T'.cover.obj.left) := g.hom.hom.left.isClosedMap.isClosed_range
  have h : T'.act ⁻¹ᵁ W = W := SetLike.coe_injective (act_preimage_range g)
  let w := clopenSubschemeι W hW h
  obtain ⟨Z, u, ⟨hc⟩⟩ := exists_isColimit_binaryCofanMk_of_mono w
  have : Epi (BinaryCofan.mk w u).inl := epi_of_epi_fac (clopenSubschemeLift_ι W hW h g subset_rfl)
  have : FinitaryExtensive (Equivariant φ) :=
    finitaryExtensive_of_preserves_and_reflects_isomorphism (forget φ)
  have : IsIso w := FinitaryExtensive.isIso_inl_of_epi hc
  exact ⟨Set.range_eq_univ.mp <| (range_clopenSubschemeι_hom_left W hW h).symm.trans
    w.hom.hom.left.surjective.range_eq⟩

/-- A morphism of equivariant finite étale schemes is an epimorphism if and only if its underlying
morphism of schemes is surjective. -/
theorem epi_iff_surjective (g : T ⟶ T') : Epi g ↔ Surjective g.hom.hom.left :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ epi_of_surjective g⟩

instance : (forget φ).PreservesEpimorphisms where
  -- `(forget φ).map g` is `g.hom` by definition, see `forget_map`.
  preserves g _ := FiniteEtaleScheme.epi_of_surjective g.hom

instance : Balanced (Equivariant φ) :=
  (forget φ).balanced_of_preserves

/-- An equivariant finite étale scheme is initial if and only if its underlying scheme is empty. -/
theorem isInitial_iff_isEmpty (T : Equivariant φ) :
    Nonempty (IsInitial T) ↔ IsEmpty T.cover.obj.left := by
  rw [← FiniteEtaleScheme.isInitial_iff_isEmpty]
  have : ReflectsColimitsOfShape (Discrete PEmpty.{1}) (forget φ) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  -- `(forget φ).obj T` is `T.cover` by definition.
  exact ⟨fun ⟨h⟩ ↦ ⟨h.isInitialObj (forget φ) T⟩, fun ⟨h⟩ ↦ ⟨h.isInitialOfObj (forget φ) T⟩⟩

/-- **Connected equivariant schemes.** An equivariant finite étale scheme is a connected object if
and only if it is nonempty and its only open and closed subsets stable under its endomorphism are
the trivial ones. The underlying scheme need not be connected. -/
theorem isConnected_iff (T : Equivariant φ) :
    PreGaloisCategory.IsConnected T ↔ Nonempty T.cover.obj.left ∧
      ∀ W : Set T.cover.obj.left, IsClopen W → T.act ⁻¹' W = W → W = ∅ ∨ W = Set.univ where
  mp h := by
    refine ⟨not_isEmpty_iff.mp fun he ↦ h.notInitial ((isInitial_iff_isEmpty T).mpr he).some,
      fun W hW hWT ↦ or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
    have hU : T.act ⁻¹ᵁ ⟨W, hW.isOpen⟩ = ⟨W, hW.isOpen⟩ := SetLike.coe_injective hWT
    let i := clopenSubschemeι ⟨W, hW.isOpen⟩ hW.isClosed hU
    have hi : Set.range i.hom.hom.left = W := range_clopenSubschemeι_hom_left _ hW.isClosed hU
    have : IsIso i := h.noTrivialComponent _ i fun h₀ ↦ hne <| by
      have := (isInitial_iff_isEmpty _).mp ⟨h₀⟩
      rw [← hi, Set.range_eq_empty]
    rw [← hi, i.hom.hom.left.surjective.range_eq]
  mpr := fun ⟨hne, h⟩ ↦
    { notInitial h₀ := not_isEmpty_iff.mpr hne ((isInitial_iff_isEmpty T).mp ⟨h₀⟩)
      noTrivialComponent Y i _ hY := by
        have : Nonempty Y.cover.obj.left :=
          not_isEmpty_iff.mp fun he ↦ hY ((isInitial_iff_isEmpty Y).mpr he).some
        have hr := (h _ ⟨i.hom.hom.left.isClosedMap.isClosed_range,
          i.hom.hom.left.isOpenMap.isOpen_range⟩ (act_preimage_range i)).resolve_left
            (Set.range_nonempty _).ne_empty
        have : Surjective i.hom.hom.left := ⟨Set.range_eq_univ.mp hr⟩
        have : Epi i := epi_of_surjective i
        exact isIso_of_mono_of_epi i }

end PreGaloisCategory

section Stable

variable (hφ : ∀ W : Set S, IsClopen W → φ ⁻¹' W = W → W = ∅ ∨ W = Set.univ)

include hφ

/-- **Geometric fibres of equivariant schemes.** If the only open and closed subsets of `S` stable
under `φ` are the trivial ones, the geometric fibre at a geometric point of `S` is a fibre functor
on the finite étale `S`-schemes equivariant for `φ`. -/
theorem fiberFunctor_forget_comp_fiber {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ S) : FiberFunctor (forget φ ⋙ fiber x) where
  preservesQuotientsByFiniteGroups _ := inferInstance
  reflectsIsos.reflects α h := by
    -- `(forget φ).map α` is `α.hom` by definition, see `forget_map`.
    have h' : IsIso ((fiber x).map α.hom) := h
    rw [fiber_def, Functor.comp_map] at h'
    have : IsIso ((pullback x).map α.hom) :=
      isIso_of_reflects_iso _ (equivOfIsSepClosed _).functor
    exact isIso_of_isIso_pullback_map hφ α x

/-- If `S` is nonempty and its only open and closed subsets stable under `φ` are the trivial ones,
the finite étale `S`-schemes equivariant for `φ` form a Galois category. -/
theorem galoisCategory [Nonempty S] : GaloisCategory (Equivariant φ) where
  hasFiberFunctor :=
    have ⟨p⟩ := ‹Nonempty S›
    ⟨_, fiberFunctor_forget_comp_fiber hφ (S.fromSpecAlgebraicClosure p)⟩

end Stable

end TauCeti.FiniteEtaleScheme.Equivariant
