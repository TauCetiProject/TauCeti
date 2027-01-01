/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Restrict
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Opens
import TauCeti.AlgebraicGeometry.Descent.Immersion
import TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Representable
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# Restricting an equivalence relation of schemes along a flat morphism

Let `s, t : R ⟶ U` be an equivalence relation of schemes and `g : U' ⟶ U` a morphism. The
restriction `R' = R ×_{U × U} (U' × U')` of the relation along `g` is an equivalence relation on
`U'`, and `g` induces a morphism `U'/R' ⟶ U/R` of fppf quotients. If `s` and `g` are flat and
locally of finite presentation, then this morphism is representable by open immersions (Stacks,
Lemma 65.10.2 (02WU)): a flat chart `U'` of `U` gives an open subspace of `U/R`. If `g` is moreover
surjective, then the morphism is an isomorphism, which is
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf.restrictIso`.

The inverse image of `U'/R'` in `U` is the *orbit* of `U'`, the set of points `s r` for `r` in `R`
with `t r` in the image of `g`. It is open, since it is the image of the morphism `U' ×_U R ⟶ U`,
`(u', r) ↦ s r`, which is flat and locally of finite presentation. So this morphism is an fppf
covering of the orbit, and the base change of `U'/R' ⟶ U/R` along the projection `h_U ⟶ U/R` is the
inclusion of the orbit. Fppf descent gives the representability of `U'/R' ⟶ U/R` itself.

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.restrictMap s t g`: the morphism `U'/R' ⟶ U/R`
  induced by `g : U' ⟶ U`.
* `TauCeti.AlgebraicGeometry.Spaces.orbitOpens s t g`: the orbit of `U'`, as an open subset of `U`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.exists_isPullback_restrictMap`: the base change of
  `U'/R' ⟶ U/R` along the projection `h_U ⟶ U/R` is the inclusion of the orbit of `U'`.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.presheaf_isOpenImmersion_restrictMap`: the
  morphism `U'/R' ⟶ U/R` is representable by open immersions.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isAlgebraicSpace_restrictRel`: if `R` is an étale
  equivalence relation, then `U'/R'` is an algebraic space, although the projections of `R'` need
  not be étale.

## Implementation notes

The Stacks Project assumes that `s` and `t` are surjective, flat and locally of finite presentation.
Both are surjective since the relation is reflexive, and the hypotheses on `t` follow from those on
`s` by symmetry, so only flatness and local finite presentation of `s` are assumed here.

## References

* [Stacks Project, Lemma 65.10.2](https://stacks.math.columbia.edu/tag/02WU)
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry TauCeti.CategoryTheory

universe u

variable {R U U' : Scheme.{u}} (s t : R ⟶ U) (g : U' ⟶ U)

/-! ### The morphism of quotients -/

/-- The morphism `U'/R' ⟶ U/R` of fppf quotients induced by a morphism `g : U' ⟶ U`, where
`R' = R ×_{U × U} (U' × U')` is the restriction of the pre-relation `s, t : R ⟶ U` along `g`. -/
noncomputable def quotientSpace.restrictMap :
    quotientSpace (restrictRel.snd g t s) (restrictRel.fst g t s) ⟶ quotientSpace s t :=
  (TauCeti.CategoryTheory.quotientSheaf.map.{0} Scheme.fppfTopology g (restrictRel.proj g t s)
    (restrictRel.proj_p₂ g t s) (restrictRel.proj_p₁ g t s)).hom

/-- `quotientSpace.restrictMap` is the underlying morphism of presheaves of the morphism of quotient
sheaves induced by `g`. -/
theorem quotientSpace.restrictMap_def :
    quotientSpace.restrictMap s t g =
      (TauCeti.CategoryTheory.quotientSheaf.map.{0} Scheme.fppfTopology g (restrictRel.proj g t s)
        (restrictRel.proj_p₂ g t s) (restrictRel.proj_p₁ g t s)).hom :=
  (rfl)

/-- The projection onto `U'/R'` followed by `U'/R' ⟶ U/R` is the morphism `h_{U'} ⟶ h_U` induced by
`g` followed by the projection onto `U/R`. -/
@[reassoc (attr := simp)]
theorem quotientSpace.π_restrictMap :
    quotientSpace.π (restrictRel.snd g t s) (restrictRel.fst g t s) ≫
      quotientSpace.restrictMap s t g = yoneda.map g ≫ quotientSpace.π s t := by
  rw [quotientSpace.restrictMap_def, TauCeti.CategoryTheory.quotientSheaf.yonedaπ_map_hom]

/-- For an equivalence relation, the morphism `U'/R' ⟶ U/R` is a monomorphism, for any `g`. -/
instance quotientSpace.mono_restrictMap [IsEquivalenceRelation t s] :
    Mono (quotientSpace.restrictMap s t g) := by
  rw [quotientSpace.restrictMap_def]
  exact (sheafToPresheaf Scheme.fppfTopology (Type u)).map_mono
    (TauCeti.CategoryTheory.quotientSheaf.map.{0} Scheme.fppfTopology g (restrictRel.proj g t s)
      (restrictRel.proj_p₂ g t s) (restrictRel.proj_p₁ g t s))

/-- If `g` is an fppf covering, then `U'/R' ⟶ U/R` is the isomorphism
`quotientSheaf.restrictIso`. -/
theorem quotientSheaf.restrictIso_hom_hom [IsEquivalenceRelation t s] [Flat g]
    [LocallyOfFinitePresentation g] [Surjective g] :
    (quotientSheaf.restrictIso s t g).hom.hom = quotientSpace.restrictMap s t g := by
  rw [quotientSpace.restrictMap_def]
  exact congrArg (·.hom) (TauCeti.CategoryTheory.quotientSheaf.hom_ext
    ((quotientSheaf.π_restrictIso_hom s t g).trans
      (TauCeti.CategoryTheory.quotientSheaf.π_map _ _ _ _).symm))

/-! ### The orbit -/

section Orbit

variable [Flat s] [LocallyOfFinitePresentation s] [Flat g] [LocallyOfFinitePresentation g]

/-- The *orbit* of `g : U' ⟶ U` for a pre-relation `s, t : R ⟶ U`, where `s` and `g` are flat and
locally of finite presentation: the open subset of the points `s r` of `U`, for `r` in `R` such that
`t r` is in the image of `g`. It is the image of the morphism `U' ×_U R ⟶ U`, `(u', r) ↦ s r`. -/
noncomputable def orbitOpens : U.Opens :=
  ⟨Set.range (pullback.snd g t ≫ s), (pullback.snd g t ≫ s).isOpenMap.isOpen_range⟩

/-- The orbit of `g` is the image of the morphism `U' ×_U R ⟶ U`, `(u', r) ↦ s r`. -/
theorem coe_orbitOpens : (orbitOpens s t g : Set U) = Set.range (pullback.snd g t ≫ s) :=
  (rfl)

/-- A point of `U` is in the orbit of `g` if and only if it is `s r` for some `r` in `R` such that
`t r` is in the image of `g`. -/
@[simp]
theorem mem_orbitOpens {x : U} : x ∈ orbitOpens s t g ↔ ∃ r : R, t r ∈ Set.range g ∧ s r = x := by
  have h : Set.range (pullback.snd g t ≫ s) = s '' (t ⁻¹' Set.range g) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Pullback.range_snd]
  simp only [← SetLike.mem_coe, coe_orbitOpens, h, Set.mem_image, Set.mem_preimage]

/-- For an equivalence relation, the image of `g` is contained in its orbit. -/
theorem range_subset_orbitOpens [h : IsEquivalenceRelation t s] :
    Set.range g ⊆ orbitOpens s t g := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨e, het, hes⟩ := Rel.ofPairHom_iff.1 ((h.equivalence_ofPairHom U').refl g)
  exact (mem_orbitOpens s t g).2 ⟨e x, ⟨x, by rw [← het, Scheme.Hom.comp_apply]⟩,
    by rw [← Scheme.Hom.comp_apply, hes]⟩

/-- For an equivalence relation, the orbit of `g` is stable under the relation: its inverse images
in `R` along the two projections agree. -/
theorem preimage_orbitOpens [h : IsEquivalenceRelation t s] :
    s ⁻¹ᵁ orbitOpens s t g = t ⁻¹ᵁ orbitOpens s t g := by
  have key (x : R) (hx : s x ∈ orbitOpens s t g) : t x ∈ orbitOpens s t g := by
    obtain ⟨r, hr, hrx⟩ := (mem_orbitOpens s t g).1 hx
    -- The pair `(r, x)` with `s r = s x` gives the arrow from `t r` to `t x`.
    obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback r x hrx
    obtain ⟨e, het, hes⟩ := Rel.ofPairHom_iff.1 <| (h.equivalence_ofPairHom _).trans
      (Rel.ofPairHom_iff.2 ⟨pullback.fst s s, rfl, rfl⟩) ((h.equivalence_ofPairHom _).symm
        (Rel.ofPairHom_iff.2 ⟨pullback.snd s s, rfl, pullback.condition.symm⟩))
    exact (mem_orbitOpens s t g).2
      ⟨e z, by rwa [← Scheme.Hom.comp_apply, het, Scheme.Hom.comp_apply, hz],
        by rw [← Scheme.Hom.comp_apply, hes, Scheme.Hom.comp_apply, hz']⟩
  -- The inverse `i : R ⟶ R` of the relation exchanges `s` and `t`.
  obtain ⟨i, hit, his⟩ := Rel.ofPairHom_iff.1 <| (h.equivalence_ofPairHom R).symm
    (Rel.ofPairHom_iff.2 ⟨𝟙 R, Category.id_comp t, Category.id_comp s⟩)
  ext x
  refine ⟨key x, fun hx ↦ ?_⟩
  have := key (i x) (by rwa [← Scheme.Hom.comp_apply, his])
  rwa [← Scheme.Hom.comp_apply, hit] at this

/-! ### The quotient of the restriction is open -/

variable [IsEquivalenceRelation t s]

/-- Let `s, t : R ⟶ U` be an equivalence relation of schemes and `g : U' ⟶ U` a morphism, with `s`
and `g` flat and locally of finite presentation. The base change of `U'/R' ⟶ U/R` along the
projection `h_U ⟶ U/R` is the inclusion of the orbit of `U'`, an open subscheme of `U`. -/
theorem quotientSpace.exists_isPullback_restrictMap :
    ∃ p, IsPullback (yoneda.map (orbitOpens s t g).ι) p (quotientSpace.π s t)
      (quotientSpace.restrictMap s t g) := by
  have hι : Set.range (orbitOpens s t g).ι = Set.range (pullback.snd g t ≫ s) := by
    rw [Scheme.Opens.range_ι, coe_orbitOpens]
  let c := IsOpenImmersion.lift (orbitOpens s t g).ι (pullback.snd g t ≫ s) hι.ge
  have hc : c ≫ (orbitOpens s t g).ι = pullback.snd g t ≫ s := IsOpenImmersion.lift_fac _ _ _
  -- The morphism `U' ×_U R ⟶ U` is an fppf covering of its image.
  have hflat : Flat (c ≫ (orbitOpens s t g).ι) := hc ▸ inferInstance
  have : LocallyOfFinitePresentation (c ≫ (orbitOpens s t g).ι) := hc ▸ inferInstance
  -- The type ascription by `show` lets instance search see `Flat` as a `MorphismProperty`.
  have : Flat c := MorphismProperty.of_postcomp (show MorphismProperty Scheme from @Flat)
    (W' := @IsOpenImmersion) c (orbitOpens s t g).ι inferInstance hflat
  have : LocallyOfFinitePresentation c := locallyOfFinitePresentation_of_comp c (orbitOpens s t g).ι
  have : Surjective c := ⟨fun y ↦ by
    obtain ⟨z, hz⟩ := hι.le ⟨y, rfl⟩
    exact ⟨z, (orbitOpens s t g).ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, hc, hz])⟩⟩
  rw [quotientSpace.restrictMap_def]
  exact TauCeti.CategoryTheory.quotientSheaf.exists_isPullback_yoneda_map_restrictRel g _ c hc
    (Precoverage.generate_mem_toGrothendieck c.singleton_mem_fppfPrecoverage)

/-- **Flat charts are open in the quotient** (Stacks, Lemma 65.10.2 (02WU)). Let `s, t : R ⟶ U` be
an equivalence relation of schemes and `g : U' ⟶ U` a morphism, with `s` and `g` flat and locally of
finite presentation. Then the morphism `U'/R' ⟶ U/R` of fppf quotients is representable by open
immersions, where `R'` is the restriction of `R` along `g`. -/
theorem quotientSpace.presheaf_isOpenImmersion_restrictMap :
    MorphismProperty.presheaf @IsOpenImmersion (quotientSpace.restrictMap s t g) := by
  obtain ⟨p, hp⟩ := quotientSpace.exists_isPullback_restrictMap s t g
  exact presheaf_of_isPullback_of_isLocallySurjective
    -- Open immersions are locally of finite type, locally quasi-finite and separated.
    (fun _ _ g (_ : IsOpenImmersion g) ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
    (quotientSheaf _ _).property (quotientSheaf s t).property hp.flip
    (MorphismProperty.relative_map (orbitOpens s t g).instIsOpenImmersionι)

/-- A point `x : T ⟶ U` maps into the open subspace `U'/R'` of `U/R` if and only if its image is
contained in the orbit of `U'`. -/
theorem quotientSpace.exists_comp_restrictMap_eq_iff {T : Scheme.{u}} (x : T ⟶ U) :
    (∃ y, y ≫ quotientSpace.restrictMap s t g = yoneda.map x ≫ quotientSpace.π s t) ↔
      Set.range x ⊆ orbitOpens s t g := by
  obtain ⟨p, hp⟩ := quotientSpace.exists_isPullback_restrictMap s t g
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨l, hl⟩ := yoneda.map_surjective (hp.lift _ _ hy.symm)
    have hx : l ≫ (orbitOpens s t g).ι = x :=
      yoneda.map_injective (by rw [Functor.map_comp, hl, hp.lift_fst])
    rintro _ ⟨z, rfl⟩
    rw [← hx, Scheme.Hom.comp_apply]
    exact (l z).property
  · intro hx
    refine ⟨yoneda.map (IsOpenImmersion.lift (orbitOpens s t g).ι x (by simpa using hx)) ≫ p, ?_⟩
    rw [Category.assoc, ← hp.w, ← Functor.map_comp_assoc, IsOpenImmersion.lift_fac]

end Orbit

/-- Let `s, t : R ⟶ U` be an étale equivalence relation of schemes and `g : U' ⟶ U` flat and locally
of finite presentation. Then the quotient `U'/R'` by the restriction of the relation is an algebraic
space, being an open subspace of `U/R`. The projections of `R'` are étale if `g` is
(`EtaleEquivRel.restrict`), but not in general. -/
theorem quotientSpace.isAlgebraicSpace_restrictRel {s t : R ⟶ U} (h : EtaleEquivRel s t) [Flat g]
    [LocallyOfFinitePresentation g] :
    IsAlgebraicSpace (quotientSpace (restrictRel.snd g t s) (restrictRel.fst g t s)) := by
  have := h.isEquivalenceRelation
  have := h.etale_s
  obtain ⟨W, e, -⟩ :=
    exists_iso_opensSubfunctor (quotientSpace.presheaf_isOpenImmersion_restrictMap s t g)
  exact .of_iso e.symm ((quotientSpace.isAlgebraicSpace h).opensSubfunctor W)

end TauCeti.AlgebraicGeometry.Spaces
