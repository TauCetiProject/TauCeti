/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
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
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isKernelPair`: a representable, fppf locally
  surjective morphism `h_U ⟶ F` whose kernel pair is `h_R` for `s, t : R ⟶ U` with `s` étale is an
  étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.exists_cover_isPullback_diag`: for such a morphism with `t`
  locally of finite type, the diagonal of `F` is fppf locally representable by monomorphisms of
  schemes that are locally of finite type and locally quasi-finite.

## References

* [Stacks Project, Lemma 65.9.1](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Definition 65.9.2](https://stacks.math.columbia.edu/tag/02WS)
* [Stacks Project, Theorem 65.10.5](https://stacks.math.columbia.edu/tag/02WW)
-/

public section

open CategoryTheory Limits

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
    obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_fppfCover_yoneda_map_comp_eq (a := a) g g
    refine MorphismProperty.of_pullback_snd_of_fppfCover _ 𝒰 fun i ↦ ?_
    obtain ⟨v, -, hv, -⟩ := h𝒰 i
    -- Over a member of the cover, the base change of `a` is a base change of `s`.
    have h := ((IsPullback.of_hasPullback (hr.snd g) (𝒰.f i)).map yoneda).paste_horiz
      (hr.isPullback' g)
    rw [← hv] at h
    exact (MorphismProperty.relative_map (F := yoneda) hP).property _ _ _ (.of_right' h hk)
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
finite type. Then for `x, y : h_T ⟶ F` there is an fppf covering of `T` over whose members the base
change of the diagonal of `F` along `(x, y)` is a morphism of schemes. This morphism is a
monomorphism, in particular separated, and it is locally of finite type, hence locally
quasi-finite. -/
theorem exists_cover_isPullback_diag [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    [LocallyOfFiniteType t] (hk : IsKernelPair a (yoneda.map t) (yoneda.map s))
    {T : Scheme.{u}} (x y : yoneda.obj T ⟶ F) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ (Z : Scheme.{u}) (p : Z ⟶ 𝒰.X i)
      (q : yoneda.obj Z ⟶ F),
      IsPullback q (yoneda.map p) (diag F) (yoneda.map (𝒰.f i) ≫ prod.lift x y) ∧
        Mono p ∧ LocallyOfFiniteType p ∧ LocallyQuasiFinite p := by
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_fppfCover_yoneda_map_comp_eq (a := a) x y
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨v, w, hv, hw⟩ := h𝒰 i
  -- `(t, s)` is locally of finite type because its composite with the first projection is `t`.
  have : LocallyOfFiniteType (prod.lift t s ≫ prod.fst) := by
    rw [prod.lift_fst]
    infer_instance
  have : LocallyOfFiniteType (prod.lift t s) := locallyOfFiniteType_of_comp _ prod.fst
  -- The diagonal pulls back to `(t, s) : R ⟶ U × U`, and then along `(v, w)`.
  have hP : IsLimit (BinaryFan.mk (yoneda.map (prod.fst : U ⨯ U ⟶ U)) (yoneda.map prod.snd)) :=
    mapIsLimitOfPreservesOfIsLimit yoneda _ _ (prodIsProd U U)
  have h₁ := ((IsPullback.of_hasPullback (prod.lift t s) (prod.lift v w)).map yoneda).paste_horiz
    (hk.isPullback_diag hP (j := yoneda.map (prod.lift t s))
      (by rw [← Functor.map_comp, prod.lift_fst]) (by rw [← Functor.map_comp, prod.lift_snd]))
  have h₂ : yoneda.map (prod.lift v w) ≫ prod.lift (yoneda.map prod.fst ≫ a)
      (yoneda.map prod.snd ≫ a) = yoneda.map (𝒰.f i) ≫ prod.lift x y := by
    simp only [prod.comp_lift, ← Functor.map_comp_assoc, prod.lift_fst, prod.lift_snd, hv, hw]
  -- The base change of the diagonal is a monomorphism, hence locally quasi-finite.
  have : Mono (pullback.snd (prod.lift t s) (prod.lift v w)) :=
    yoneda.mono_of_mono_map h₁.mono_snd_of_mono
  exact ⟨_, _, _, h₂ ▸ h₁, this, inferInstance, inferInstance⟩

end LocallySurjective

end TauCeti.AlgebraicGeometry.Spaces
