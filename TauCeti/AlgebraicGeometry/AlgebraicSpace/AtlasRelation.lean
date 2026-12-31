/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import TauCeti.AlgebraicGeometry.Descent.Fppf.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasiFinite.Representable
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
`s, t : R ⟶ U`. Being étale and being surjective descend along fppf coverings, so by
`CategoryTheory.MorphismProperty.presheaf_of_isKernelPair` they pass from `s` to `a`, and `a` is an
étale atlas as soon as it is representable by schemes and `s` is étale.
The base change of the diagonal of `F` along `h_{U × U} ⟶ F × F` is `(t, s) : R ⟶ U × U`, so for
`x, y : h_T ⟶ F` the base change of the diagonal along `(x, y)` is a morphism of schemes over the
members of an fppf covering of `T`, namely a base change of `(t, s)`. If `(t, s)` is locally of
finite type, for instance if `s` or `t` is, this morphism is a monomorphism locally of finite type,
hence separated and locally quasi-finite, and such morphisms descend effectively along fppf
coverings. So the diagonal of an fppf sheaf `F` is representable by schemes, `a` is representable,
and if `s` is étale, then `F` is an algebraic space (Stacks, Spaces, Theorem 65.10.5 (02WW)).

In particular an fppf sheaf with an étale atlas is an algebraic space: the representability of its
diagonal, which is part of the definition, follows from the atlas, whose kernel pair is an étale
equivalence relation. So being an algebraic space is étale local on the target: if `α : G ⟶ F` is a
morphism from an fppf sheaf and the base change of `G` along an étale atlas `h_U ⟶ F` is an
algebraic space, then so is `G`. This applies to subsheaves `G` of an algebraic space `F`. The sheaf
condition on `G` is not inherited: the image presheaf of an étale atlas `Spec k' ⟶ Spec k`, for a
nontrivial finite Galois extension `k'/k`, has base change `Spec k'` and no section over `Spec k`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.of_etale`: the kernel pair of a morphism
  representable by étale morphisms of schemes is an étale equivalence relation.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.of_etaleAtlas`: the kernel pair of an étale
  atlas is an étale equivalence relation.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isKernelPair`: a representable, fppf locally
  surjective morphism `h_U ⟶ F` whose kernel pair is `h_R` for `s, t : R ⟶ U` with `s` étale is an
  étale atlas.
* `TauCeti.AlgebraicGeometry.Spaces.exists_cover_isPullback_diag_prod_lift`: for an fppf locally
  surjective morphism `h_U ⟶ F` with kernel pair `h_R`, the diagonal of `F` is fppf locally a base
  change of `(t, s) : R ⟶ U × U`.
* `TauCeti.AlgebraicGeometry.Spaces.exists_cover_isPullback_diag`: if moreover `(t, s)` is locally
  of finite type, the diagonal of `F` is fppf locally representable by monomorphisms of schemes that
  are locally of finite type and locally quasi-finite.
* `TauCeti.AlgebraicGeometry.Spaces.diagonal_locallyQuasiFinite_of_isKernelPair` and
  `TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.of_isKernelPair`: if moreover `F` is an
  fppf sheaf, its diagonal is representable by such monomorphisms.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_isKernelPair`: an fppf sheaf `F` with an
  fppf locally surjective morphism `h_U ⟶ F` whose kernel pair is `h_R` for `s, t : R ⟶ U` with `s`
  étale is an algebraic space.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_etaleAtlas`: an fppf sheaf with an étale
  atlas is an algebraic space.
* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_isPullback_etaleAtlas`: an fppf sheaf over
  `F` is an algebraic space if its base change along an étale atlas of `F` is.

## References

* [Stacks Project, Definition 65.6.1](https://stacks.math.columbia.edu/tag/025Y)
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
  exact ⟨MorphismProperty.presheaf_of_isKernelPair (P := P) hk hr ‹Etale s›,
    MorphismProperty.presheaf_of_isKernelPair (P := P') hk hr hs⟩

/-- **The diagonal is fppf locally a base change of the relation.** Let `a : h_U ⟶ F` be an fppf
locally surjective morphism of presheaves whose kernel pair is `h_R` for morphisms `s, t : R ⟶ U`.
Then for `x, y : h_T ⟶ F` there is an fppf covering of `T` over whose members the base change of the
diagonal of `F` along `(x, y)` is a morphism of schemes, and this morphism is a base change of
`(t, s) : R ⟶ U × U`. -/
theorem exists_cover_isPullback_diag_prod_lift
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) {T : Scheme.{u}} (x y : yoneda.obj T ⟶ F) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ (Z : Scheme.{u}) (p : Z ⟶ 𝒰.X i)
      (q : yoneda.obj Z ⟶ F) (r : Z ⟶ R) (c : 𝒰.X i ⟶ U ⨯ U),
      IsPullback q (yoneda.map p) (diag F) (yoneda.map (𝒰.f i) ≫ prod.lift x y) ∧
        IsPullback r p (prod.lift t s) c := by
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_fppfCover_yoneda_map_comp_eq (a := a) x y
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨v, w, hv, hw⟩ := h𝒰 i
  -- The diagonal pulls back to `(t, s) : R ⟶ U × U`, and then along `(v, w)`.
  have hP : IsLimit (BinaryFan.mk (yoneda.map (prod.fst : U ⨯ U ⟶ U)) (yoneda.map prod.snd)) :=
    mapIsLimitOfPreservesOfIsLimit yoneda _ _ (prodIsProd U U)
  have h₁ := IsPullback.of_hasPullback (prod.lift t s) (prod.lift v w)
  have h₂ := (h₁.map yoneda).paste_horiz
    (hk.isPullback_diag hP (j := yoneda.map (prod.lift t s))
      (by rw [← Functor.map_comp, prod.lift_fst]) (by rw [← Functor.map_comp, prod.lift_snd]))
  have h₃ : yoneda.map (prod.lift v w) ≫ prod.lift (yoneda.map prod.fst ≫ a)
      (yoneda.map prod.snd ≫ a) = yoneda.map (𝒰.f i) ≫ prod.lift x y := by
    simp only [prod.comp_lift, ← Functor.map_comp_assoc, prod.lift_fst, prod.lift_snd, hv, hw]
  exact ⟨_, _, _, _, _, h₃ ▸ h₂, h₁⟩

/-- **The diagonal is fppf locally representable.** Let `a : h_U ⟶ F` be an fppf locally surjective
morphism of presheaves whose kernel pair is `h_R` for morphisms `s, t : R ⟶ U` such that
`(t, s) : R ⟶ U × U` is locally of finite type, for instance if `t` is. Then for `x, y : h_T ⟶ F`
there is an fppf covering of `T` over whose members the base change of the diagonal of `F` along
`(x, y)` is a morphism of schemes. This morphism is a monomorphism, in particular separated, and it
is locally of finite type, hence locally quasi-finite. -/
theorem exists_cover_isPullback_diag [Presheaf.IsLocallySurjective Scheme.fppfTopology a]
    [LocallyOfFiniteType (prod.lift t s)] (hk : IsKernelPair a (yoneda.map t) (yoneda.map s))
    {T : Scheme.{u}} (x y : yoneda.obj T ⟶ F) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ (Z : Scheme.{u}) (p : Z ⟶ 𝒰.X i)
      (q : yoneda.obj Z ⟶ F),
      IsPullback q (yoneda.map p) (diag F) (yoneda.map (𝒰.f i) ≫ prod.lift x y) ∧
        Mono p ∧ LocallyOfFiniteType p ∧ LocallyQuasiFinite p := by
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_isPullback_diag_prod_lift hk x y
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨Z, p, q, r, c, h, h'⟩ := h𝒰 i
  have : LocallyOfFiniteType p := MorphismProperty.of_isPullback h' ‹_›
  -- The base change of the diagonal is a monomorphism, hence locally quasi-finite.
  have : Mono p := yoneda.mono_of_mono_map h.mono_snd_of_mono
  exact ⟨Z, p, q, h, this, inferInstance, inferInstance⟩

/-- **The diagonal of a quotient by a relation locally of finite type.** Let `F` be an fppf sheaf
with an fppf locally surjective morphism `a : h_U ⟶ F` whose kernel pair is `h_R` for morphisms
`s, t : R ⟶ U` such that `(t, s) : R ⟶ U × U` is locally of finite type, for instance if `t` is.
Then the diagonal of `F` is representable by monomorphisms of schemes that are locally of finite
type, locally quasi-finite and separated. Neither `a` nor the diagonal is assumed to be
representable. -/
theorem diagonal_locallyQuasiFinite_of_isKernelPair (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a] [LocallyOfFiniteType (prod.lift t s)]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    MorphismProperty.presheaf
      (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated ⊓
        MorphismProperty.monomorphisms Scheme.{u})
      (diag F) := by
  have hd := presheaf_of_isSheaf_of_forall_exists_fppfCover le_rfl hF
    (ObjectProperty.prop_prod (Presheaf.IsSheaf Scheme.fppfTopology (A := Type u)) F F hF hF)
    (diag F) fun T x ↦ by
      obtain ⟨𝒰, h𝒰⟩ := exists_cover_isPullback_diag hk (x ≫ prod.fst) (x ≫ prod.snd)
      refine ⟨𝒰, fun i ↦ ?_⟩
      obtain ⟨Z, p, q, h, _, _, _⟩ := h𝒰 i
      rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id] at h
      rw [← h.isoPullback_inv_snd]
      exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
        (MorphismProperty.relative_map ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)
  have hm := (representableDiagonal_iff_diag.2 hd.rep).monomorphisms_diag
  exact ⟨hd.rep, fun _ _ g fst snd h ↦ ⟨hd.property g fst snd h, hm.property g fst snd h⟩⟩

/-- **Representability of the diagonal of a quotient.** Let `F` be an fppf sheaf with an fppf
locally surjective morphism `h_U ⟶ F` whose kernel pair is `h_R` for morphisms `s, t : R ⟶ U` such
that `(t, s) : R ⟶ U × U` is locally of finite type, for instance if `t` is. Then the diagonal of
`F` is representable by schemes. -/
theorem RepresentableDiagonal.of_isKernelPair (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a] [LocallyOfFiniteType (prod.lift t s)]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) : RepresentableDiagonal F :=
  representableDiagonal_iff_diag.2 (diagonal_locallyQuasiFinite_of_isKernelPair hF hk).rep

/-- **Algebraic spaces from étale kernel pairs** (Stacks, Spaces, Theorem 65.10.5 (02WW)). Let `F`
be an fppf sheaf with an fppf locally surjective morphism `a : h_U ⟶ F` whose kernel pair is `h_R`
for morphisms `s, t : R ⟶ U` with `s` étale. Then `F` is an algebraic space. The morphism `a` is an
étale atlas, by `EtaleAtlas.of_isKernelPair`. -/
theorem IsAlgebraicSpace.of_isKernelPair (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    [Presheaf.IsLocallySurjective Scheme.fppfTopology a] [Etale s]
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) : IsAlgebraicSpace F :=
  -- `(t, s)` is locally of finite type because its composite with the second projection is `s`.
  have : LocallyOfFiniteType (prod.lift t s ≫ prod.snd) := by
    rw [prod.lift_snd]
    infer_instance
  have : LocallyOfFiniteType (prod.lift t s) := locallyOfFiniteType_of_comp _ prod.snd
  have hd := RepresentableDiagonal.of_isKernelPair hF hk
  ⟨hF, hd, U, a, .of_isKernelPair hk (hd.relativelyRepresentable a)⟩

end LocallySurjective

/-! ### Sheaves with an étale atlas -/

/-- **An fppf sheaf with an étale atlas is an algebraic space.** Its diagonal is representable by
schemes, because the kernel pair of the atlas is an étale equivalence relation. -/
theorem IsAlgebraicSpace.of_etaleAtlas (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (ha : EtaleAtlas a) : IsAlgebraicSpace F :=
  have := ha.isLocallySurjective
  have := ha.etale_snd a
  .of_isKernelPair hF (ha.relativelyRepresentable.isPullback' a)

/-- **Being an algebraic space is étale local on the target.** Let `α : G ⟶ F` be a morphism from an
fppf sheaf `G` to a presheaf with an étale atlas `a : h_U ⟶ F`. If the fibre product `U ×_F G`, a
presheaf `P` in a pullback square with `a` and `α`, is an algebraic space, then so is `G`. -/
theorem IsAlgebraicSpace.of_isPullback_etaleAtlas {G P : SchemePresheaf.{u}} {α : G ⟶ F}
    (hG : Presheaf.IsSheaf Scheme.fppfTopology G) (ha : EtaleAtlas a)
    {p₁ : P ⟶ yoneda.obj U} {p₂ : P ⟶ G} (hP : IsPullback p₁ p₂ a α)
    (hPa : IsAlgebraicSpace P) : IsAlgebraicSpace G := by
  obtain ⟨V, b, hb⟩ := hPa.exists_etaleAtlas
  exact .of_etaleAtlas hG (hb.comp_of_isPullback ha.etale ha.surjective hP)

end TauCeti.AlgebraicGeometry.Spaces
