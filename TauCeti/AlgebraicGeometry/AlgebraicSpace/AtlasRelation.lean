/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal

/-!
# Étale atlases and étale equivalence relations

Let `a : h_U ⟶ F` be an étale atlas of a presheaf `F` on schemes. Since `a` is representable by
schemes, its kernel pair `h_U ×_F h_U` is represented by a scheme `R = U ×_F U`, with projections
`t = ha.relativelyRepresentable.fst' a` and `s = ha.relativelyRepresentable.snd a` to `U`. This
file shows that `(s, t)` is an étale equivalence relation on `U` in the sense of Stacks, Spaces,
Definition 65.9.2 (02WS), following parts (1) and (2) of Stacks, Spaces, Lemma 65.9.1 (0262).

`R` is not the kernel pair of a morphism of schemes, since `F` need not be a scheme, so the
kernel pair criterion `TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.of_isKernelPair` does not
apply directly. Instead, `(t, s)` is an equivalence relation because `a` is relatively
representable (`CategoryTheory.Functor.relativelyRepresentable.isEquivalenceRelation`). The
projection `s` is a base change of `a`, hence étale whenever `a` is representable by étale
morphisms (surjectivity of the atlas is not needed), and `t` is `s` composed with the automorphism
of `R` exchanging the factors.

An étale atlas is fppf locally surjective, because its base change along any `h_T ⟶ F` is an étale
surjective morphism of schemes and hence an fppf covering of `T`.

Conversely, let `a : h_U ⟶ F` be fppf locally surjective with kernel pair `h_R` for morphisms
`s, t : R ⟶ U`. A morphism `h_T ⟶ F` lifts to `U` over the members of an fppf covering of `T`,
where the base change of `a` is a base change of `s`. Being étale and being surjective descend along
fppf coverings, so `a` is an étale atlas as soon as it is representable by schemes and `s` is étale.
The base change of the diagonal of `F` along `h_{U × U} ⟶ F × F` is `(t, s) : R ⟶ U × U`, so for
`x, y : h_T ⟶ F` the base change of the diagonal along `(x, y)` is a morphism of schemes over the
members of an fppf covering of `T`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.of_etale`: the kernel pair of a morphism
  representable by étale morphisms of schemes is an étale equivalence relation.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.of_etaleAtlas`: the kernel pair of an étale
  atlas is an étale equivalence relation.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.isLocallySurjective`: an étale atlas of a presheaf is
  fppf locally surjective.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isKernelPair`: a representable, fppf locally
  surjective morphism `h_U ⟶ F` whose kernel pair is `h_R` for `s, t : R ⟶ U` with `s` étale is an
  étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.exists_cover_isPullback_diag`: for such a morphism with `t`
  locally of finite type and locally quasi-finite, the diagonal of `F` is fppf locally representable
  by monomorphisms of schemes that are locally of finite type and locally quasi-finite.

## References

* [Stacks Project, Lemma 65.9.1](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Definition 65.9.2](https://stacks.math.columbia.edu/tag/02WS)
* [Stacks Project, Theorem 65.10.5](https://stacks.math.columbia.edu/tag/02WW)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}

/-- **The kernel pair of a morphism representable by étale morphisms is an étale equivalence
relation** (Stacks, Spaces, Lemma 65.9.1 (0262), parts (1) and (2)). If `a : h_U ⟶ F` is
representable by étale morphisms of schemes, then the scheme `U ×_F U` representing the kernel
pair of `a`, with its two projections to `U`, is an étale equivalence relation on `U`. -/
theorem EtaleEquivRel.of_etale (ha : MorphismProperty.presheaf @Etale a) :
    EtaleEquivRel (ha.rep.snd a) (ha.rep.fst' a) := by
  set hr := ha.rep
  have := ha.property_snd a
  refine ⟨hr.isEquivalenceRelation, this, ?_⟩
  rw [← hr.symmetry_snd hr]
  infer_instance

/-- **The kernel pair of an étale atlas is an étale equivalence relation** (Stacks, Spaces,
Lemma 65.9.1 (0262), parts (1) and (2)). For an étale atlas `a : h_U ⟶ F`, the scheme `U ×_F U`
representing the kernel pair of `a`, with its two projections to `U`, is an étale equivalence
relation on `U`. This is `EtaleEquivRel.of_etale` applied to the étale half of the atlas. -/
theorem EtaleEquivRel.of_etaleAtlas (ha : EtaleAtlas a) :
    EtaleEquivRel (ha.relativelyRepresentable.snd a) (ha.relativelyRepresentable.fst' a) :=
  of_etale ha.etale

/-! ### Atlases given by a locally surjective morphism from a scheme -/

section LocallySurjective

variable {R : Scheme.{u}} {s t : R ⟶ U}

/-- **An étale atlas is fppf locally surjective.** For an étale atlas `a : h_U ⟶ F` of a presheaf
`F`, every `T`-point of `F` lifts to `U` after pulling back along the étale surjective base change
`U ×_F T ⟶ T`, which is an fppf covering. -/
theorem EtaleAtlas.isLocallySurjective (ha : EtaleAtlas a) :
    Presheaf.IsLocallySurjective Scheme.fppfTopology a where
  imageSieve_mem {T} x := by
    let g : yoneda.obj T ⟶ F := yonedaEquiv.symm x
    have hr := ha.relativelyRepresentable
    have := ha.etale_snd g
    have := ha.surjective_snd g
    refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
      (hr.snd g).singleton_mem_fppfPrecoverage)
    rintro T' f ⟨W, b, c, ⟨⟩, rfl⟩
    refine ⟨b ≫ hr.fst' g, ?_⟩
    have hw := congrArg (fun φ ↦ yonedaEquiv (yoneda.map b ≫ φ)) (hr.isPullback' g).w
    simp only [← Functor.map_comp_assoc, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hw
    exact hw.trans (yonedaEquiv_symm_app_apply _ _ _)

/-- Let `a : h_U ⟶ F` be fppf locally surjective. For two morphisms `x, y : h_T ⟶ F` there is an
fppf covering of `T` over whose members both lift to `U`. -/
theorem exists_fppfCover_yoneda_map_comp_eq [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    {T : Scheme.{u}} (x y : yoneda.obj T ⟶ F) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ v w : 𝒰.X i ⟶ U,
      yoneda.map v ≫ a = yoneda.map (𝒰.f i) ≫ x ∧ yoneda.map w ≫ a = yoneda.map (𝒰.f i) ≫ y := by
  -- Instance search does not find these for the infimum of the two unbundled properties.
  have : (@Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}).IsStableUnderBaseChange := .inf
  have : (@Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}).IsMultiplicative := .inf
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
    (P := @Flat ⊓ @LocallyOfFinitePresentation)
    (Scheme.fppfTopology.intersection_covering
      (Presheaf.imageSieve_mem Scheme.fppfTopology a (yonedaEquiv x))
      (Presheaf.imageSieve_mem Scheme.fppfTopology a (yonedaEquiv y)))
  -- A point `v` of `U` with image the restriction of `z` gives a lift of `h_T' ⟶ h_T ⟶ F`.
  have key {T' : Scheme.{u}} {f : T' ⟶ T} {z : yoneda.obj T ⟶ F} {v : T' ⟶ U}
      (hv : a.app (op T') v = F.map f.op (yonedaEquiv z)) :
      yoneda.map v ≫ a = yoneda.map f ≫ z :=
    yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
      ((congrArg _ (yonedaEquiv_yoneda_map v)).trans (hv.trans (yonedaEquiv_naturality _ _))))
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨⟨v, hv⟩, w, hw⟩ := h𝒰 _ _ ⟨i⟩
  exact ⟨v, w, key hv, key hw⟩

/-- **Étale atlases from étale kernel pairs.** Let `a : h_U ⟶ F` be an fppf locally surjective
morphism of presheaves that is representable by schemes, and whose kernel pair is `h_R` for
morphisms `s, t : R ⟶ U` with `s` étale. Then `a` is an étale atlas. -/
theorem EtaleAtlas.of_isKernelPair [Presheaf.IsLocallySurjective Scheme.fppfTopology a] [Etale s]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s))
    (hr : yoneda.relativelyRepresentable a) : EtaleAtlas a := by
  have key (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [IsZariskiLocalAtTarget P]
      [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hP : P s)
      {T : Scheme.{u}} (g : yoneda.obj T ⟶ F) : P (hr.snd g) := by
    obtain ⟨𝒰, h𝒰⟩ := exists_fppfCover_yoneda_map_comp_eq (a := a) g g
    refine MorphismProperty.of_pullback_snd_of_fppfCover _ 𝒰 fun i ↦ ?_
    obtain ⟨v, -, hv, -⟩ := h𝒰 i
    -- Over a member of the cover, the base change of `a` is a base change of `s`.
    have h₁ := ((IsPullback.of_hasPullback s v).map yoneda).paste_horiz hk
    have h₂ := ((IsPullback.of_hasPullback (hr.snd g) (𝒰.f i)).map yoneda).paste_horiz
      (hr.isPullback' g)
    rw [← hv] at h₂
    let e := yoneda.preimageIso (h₂.isoIsPullback _ _ h₁)
    have he : e.hom ≫ pullback.snd s v = pullback.snd (hr.snd g) (𝒰.f i) :=
      yoneda.map_injective (by simp [e])
    rw [← he, P.cancel_left_of_respectsIso]
    exact P.pullback_snd _ _ hP
  -- Mathlib's fpqc-to-fppf descent instance is stated for a bundled `MorphismProperty`, which
  -- instance search does not unify with `@Etale` and `@Surjective`.
  let P : MorphismProperty Scheme.{u} := @Etale
  have : IsZariskiLocalAtTarget P := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  let P' : MorphismProperty Scheme.{u} := @Surjective
  have : P'.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := inferInstance
  -- The diagonal `h_U ⟶ h_R` of the kernel pair gives a section of `s`.
  let d : U ⟶ R := yoneda.preimage (hk.lift (𝟙 _) (𝟙 _) rfl)
  have hd : d ≫ s = 𝟙 U := yoneda.map_injective (by simp [d])
  have : Surjective (d ≫ s) := hd ▸ inferInstance
  have hs : Surjective s := .of_comp d s
  exact .of_snd hr (fun T g ↦ key P ‹Etale s› g) fun T g ↦ key P' hs g

/-- **The diagonal is fppf locally representable.** Let `a : h_U ⟶ F` be an fppf locally surjective
morphism of presheaves whose kernel pair is `h_R` for morphisms `s, t : R ⟶ U` with `t` locally of
finite type and locally quasi-finite. Then for `x, y : h_T ⟶ F` there is an fppf covering of `T`
over whose members the base change of the diagonal of `F` along `(x, y)` is a morphism of schemes.
This morphism is a monomorphism, in particular separated, and it is locally of finite type and
locally quasi-finite. -/
theorem exists_cover_isPullback_diag [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    [LocallyOfFiniteType t] [LocallyQuasiFinite t]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s))
    {T : Scheme.{u}} (x y : yoneda.obj T ⟶ F) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ (Z : Scheme.{u}) (p : Z ⟶ 𝒰.X i)
      (q : yoneda.obj Z ⟶ F),
      IsPullback q (yoneda.map p) (diag F) (yoneda.map (𝒰.f i) ≫ prod.lift x y) ∧
        Mono p ∧ LocallyOfFiniteType p ∧ LocallyQuasiFinite p := by
  obtain ⟨𝒰, h𝒰⟩ := exists_fppfCover_yoneda_map_comp_eq (a := a) x y
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨v, w, hv, hw⟩ := h𝒰 i
  -- `(t, s)` is a monomorphism, since `t, s` are jointly monic as `h_R` is a kernel pair, and it is
  -- locally of finite type and locally quasi-finite because its composite with the first
  -- projection is `t`.
  have : JointlyMono₂ t s := ⟨fun _ f g h₁ h₂ ↦ yoneda.map_injective (hk.hom_ext
    (by rw [← Functor.map_comp, ← Functor.map_comp, h₁])
    (by rw [← Functor.map_comp, ← Functor.map_comp, h₂]))⟩
  have : LocallyOfFiniteType (prod.lift t s ≫ prod.fst) := by
    rw [prod.lift_fst]
    infer_instance
  have : LocallyOfFiniteType (prod.lift t s) := locallyOfFiniteType_of_comp _ prod.fst
  have : LocallyQuasiFinite (prod.lift t s ≫ prod.fst) := by
    rw [prod.lift_fst]
    infer_instance
  have : LocallyQuasiFinite (prod.lift t s) := .of_comp _ prod.fst
  -- The diagonal pulls back to `(t, s) : R ⟶ U × U`, and then along `(v, w)`.
  have hP : IsLimit (BinaryFan.mk (yoneda.map (prod.fst : U ⨯ U ⟶ U)) (yoneda.map prod.snd)) :=
    mapIsLimitOfPreservesOfIsLimit yoneda _ _ (prodIsProd U U)
  have h₁ := ((IsPullback.of_hasPullback (prod.lift t s) (prod.lift v w)).map yoneda).paste_horiz
    (hk.isPullback_diag hP (j := yoneda.map (prod.lift t s))
      (by rw [← Functor.map_comp, prod.lift_fst]) (by rw [← Functor.map_comp, prod.lift_snd]))
  have h₂ : yoneda.map (prod.lift v w) ≫ prod.lift (yoneda.map prod.fst ≫ a)
      (yoneda.map prod.snd ≫ a) = yoneda.map (𝒰.f i) ≫ prod.lift x y := by
    rw [prod.comp_lift, prod.comp_lift, ← hv, ← hw, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, prod.lift_fst, prod.lift_snd]
  exact ⟨_, _, _, h₂ ▸ h₁, inferInstance, inferInstance, inferInstance⟩

end LocallySurjective

end TauCeti.AlgebraicGeometry.Spaces
