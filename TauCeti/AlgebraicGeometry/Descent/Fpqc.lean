/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Descent.Affine
public import TauCeti.AlgebraicGeometry.Descent.Gluing
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
public import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.CategoryTheory.EffectiveEpi.Refinement
import Mathlib.AlgebraicGeometry.Morphisms.Descent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange

/-!
# Descent of schemes affine or quasi-affine over the cover along fpqc morphisms

For a flat quasi-compact morphism `p : S' ⟶ S` with affine target, every descent
datum on a scheme affine over `S'` has an affine model over `S`. The source `S'` need not be
affine or quasi-separated. Replace it by a finite disjoint union of affine opens, apply affine
descent along the composite cover, and recover the original datum by cover refinement.

Over an arbitrary base, for `p` moreover surjective, apply this over each affine open `U` of `S`,
to the base change of the datum along `U ×_S S' ⟶ U`, and glue the resulting models over `U`
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_forall_affineOpens_pullbackAlong`). The
glued model is affine over `S`, and it inherits every property of `X ⟶ S'` satisfying fpqc
descent (`TauCeti.DescentDatum.Hom.mem_of_descendsAlong`): a descent datum on a closed subscheme
of `S'`, on a scheme finite over `S'`, or on a scheme finite étale over `S'` descends to a closed
subscheme of `S`, to a scheme finite over `S`, or to a scheme finite étale over `S`.

The same two steps give effective descent for schemes quasi-affine over the cover, that is, for
`X ⟶ S'` such that the preimage of every affine open of `S'` is quasi-affine: after refining by a
finite disjoint union `T` of affine opens of `S'`, the carrier is quasi-affine over the affine
scheme `T`, hence a quasi-affine scheme, and quasi-affine schemes descend along flat surjective
morphisms of affine schemes (`TauCeti.DescentDatum.exists_isQuasiAffine_baseChange_hom_isIso`).
Quasi-affineness over the cover is phrased through relative ampleness of the trivial class
(`TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_one_iff`), which is stable under
base change (`TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_isPullback`).

The passage to the affine case works for any fpqc cover `p : S' ⟶ S`
(`AlgebraicGeometry.IsFpqcCover`), which need not be quasi-compact. Over an affine open `U` of
`S`, a quasi-compact open `V` of `U ×_S S'` still covers `U`; refine by an affine étale cover `T`
of `V`. The composite `T ⟶ U` is a surjective flat morphism of affine schemes, and effectivity
along it gives effectivity over `U`, although `T` does not cover `U ×_S S'`
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_iff_refine_of_comp`). So effective descent of
schemes with a property stable under base change follows for all fpqc covers from the case of
surjective flat morphisms of affine schemes
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_forall_isAffine`).

The comparison is an isomorphism of descent data, so it includes the cocycle. When `p` is
surjective, uniqueness of the model is supplied by `TauCeti.DescentDatum.Hom.descendIso`.

## Main results

* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_forall_isAffine`: effective descent for
  schemes with a given property along fpqc covers follows from the case of a surjective flat
  morphism of affine schemes.
* `AlgebraicGeometry.Scheme.exists_hom_isAffine_etale`: a quasi-compact scheme admits a surjective
  étale morphism from an affine scheme, the refinement used throughout.
* `TauCeti.DescentDatum.exists_isAffine_baseChange_hom_isIso_of_quasiCompact`: affine descent
  along a flat quasi-compact morphism with affine target.
* `TauCeti.DescentDatum.exists_isAffineHom_baseChange_hom_isIso_of_quasiCompact`: **effective
  descent for schemes affine over the cover** along a surjective, flat and quasi-compact morphism,
  over an arbitrary base.
* `TauCeti.DescentDatum.exists_isClosedImmersion_baseChange_hom_isIso_of_quasiCompact`,
  `TauCeti.DescentDatum.exists_isFinite_baseChange_hom_isIso_of_quasiCompact`, and
  `TauCeti.DescentDatum.exists_isFinite_etale_baseChange_hom_isIso_of_quasiCompact`: effective
  descent for closed subschemes, finite schemes, and finite étale schemes.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isQuasiAffine_preimage`: **effective
  descent for schemes quasi-affine over the cover** along a surjective, flat and quasi-compact
  morphism, over an arbitrary base.

## References

* [The Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245).
* [The Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247), descent of schemes
  quasi-affine over the cover.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/-- A quasi-compact scheme admits a surjective étale morphism from an affine scheme, a finite
disjoint union of affine opens. This is the refinement of a cover used to reduce descent along
quasi-compact morphisms to descent along morphisms of affine schemes. -/
theorem AlgebraicGeometry.Scheme.exists_hom_isAffine_etale (X : Scheme.{u}) [CompactSpace X] :
    ∃ (T : Scheme.{u}) (q : T ⟶ X), Surjective q ∧ Etale q ∧ IsAffine T := by
  -- Name the locality and identity instances explicitly so elaboration need not identify
  -- the eta-expanded morphism properties during typeclass search.
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.ContainsIdentities (@Etale.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  exact X.exists_hom_isAffine_of_isZariskiLocalAtSource @Etale

namespace TauCeti.DescentDatum

/-- **Affine descent along a flat quasi-compact morphism over an affine base.**
A scheme affine over `S'`, with a descent datum relative to a flat quasi-compact `p : S' ⟶ S`,
descends to an affine scheme over `S` when `S` is affine.
No affineness hypothesis on `p` is needed. -/
theorem exists_isAffine_baseChange_hom_isIso_of_quasiCompact
    {S S' : Scheme.{u}} {p : S' ⟶ S} [IsAffine S] [Flat p] [QuasiCompact p]
    {X : Over S'} [IsAffineHom X.hom] (D : DescentDatum p X) :
    ∃ X₀ : Over S, IsAffine X₀.left ∧ ∃ f : Hom (baseChange p X₀) D, IsIso f.hom := by
  have : CompactSpace S' := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨T, q, _, _, _⟩ := S'.exists_hom_isAffine_etale
  have : IsAffine ((Over.pullback q).obj X).left :=
    IsAffine.of_isPullback (IsPullback.of_hasPullback X.hom q).flip
  obtain ⟨X₀, hX₀, f, hf⟩ := exists_isAffine_baseChange_hom_isIso (D.refine q)
  exact ⟨X₀, hX₀, (D.exists_baseChange_hom_isIso_iff_refine q X₀).mpr ⟨f, hf⟩⟩

open TauCeti.AlgebraicGeometry in
/-- Descent of schemes quasi-affine over the cover along a surjective, flat and quasi-compact
morphism with affine target. -/
private theorem exists_baseChange_hom_isIso_of_isRelativelyAmple_one_of_isAffine
    {S S' : Scheme.{u}} {p : S' ⟶ S} [IsAffine S] [Surjective p] [Flat p] [QuasiCompact p]
    {X : Over S'} (D : DescentDatum p X)
    (h : (1 : LineBundleClass X.left).IsRelativelyAmple X.hom) :
    ∃ (X₀ : Over S) (f : Hom (baseChange p X₀) D), IsIso f.hom := by
  have : CompactSpace S' := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨T, q, _, _, _⟩ := S'.exists_hom_isAffine_etale
  -- The refined carrier is quasi-affine over the affine scheme `T`, so it is quasi-affine.
  have hT := h.of_isPullback (IsPullback.of_hasPullback X.hom q)
  rw [LineBundleClass.pullback_one, LineBundleClass.isRelativelyAmple_iff_isAmple,
    LineBundleClass.isAmple_one_iff] at hT
  -- The carrier of the refined datum is `pullback X.hom q` (`Over.pullback_obj_left`).
  have : ((Over.pullback q).obj X).left.IsQuasiAffine := hT
  obtain ⟨X₀, -, f, hf⟩ := exists_isQuasiAffine_baseChange_hom_isIso (D.refine q)
  exact ⟨X₀, (D.exists_baseChange_hom_isIso_iff_refine q X₀).mpr ⟨f, hf⟩⟩

/-- **Reduction of fpqc descent to affine schemes.** Let `P` be a property of morphisms of schemes
which is stable under base change, and let `Q` be one which is stable under base change and
composition and holds for étale morphisms. Suppose that descent data relative to surjective flat
morphisms of affine schemes with property `Q` are effective on schemes with property `P` over the
cover. Then so are descent data relative to all fpqc covers with property `Q`. -/
theorem exists_baseChange_hom_isIso_of_forall_isAffine (P Q : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [Q.IsStableUnderBaseChange] [Q.IsStableUnderComposition]
    (hQ : @Etale ≤ Q)
    (h : ∀ ⦃S S' : Scheme.{u}⦄ [IsAffine S] [IsAffine S'] (p : S' ⟶ S) [Surjective p] [Flat p]
      ⦃X : Over S'⦄ (D : DescentDatum p X), Q p → P X.hom →
        ∃ (X₀ : Over S) (f : Hom (baseChange p X₀) D), IsIso f.hom)
    {S S' : Scheme.{u}} {p : S' ⟶ S} [IsFpqcCover p] {X : Over S'} (D : DescentDatum p X)
    (hp : Q p) (hX : P X.hom) : ∃ (X₀ : Over S) (f : Hom (baseChange p X₀) D), IsIso f.hom := by
  refine exists_baseChange_hom_isIso_of_forall_affineOpens_pullbackAlong fun U ↦ ?_
  have : IsAffine U.val.toScheme := U.property
  let p' := pullback.fst U.val.ι p
  -- A quasi-compact open `V` of `U ×_S S'` covers `U`, and an affine scheme `T` covers `V`.
  obtain ⟨V, _, _, _⟩ := IsFpqcCover.exists_opens_quasiCompact p'
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (V.ι ≫ p')
  obtain ⟨T, t, _, _, _⟩ := V.toScheme.exists_hom_isAffine_etale
  let q := t ≫ V.ι
  have : Surjective (q ≫ p') := by
    rw [Category.assoc]
    infer_instance
  have : Flat (q ≫ p') := by
    rw [Category.assoc]
    infer_instance
  have hq : Q (q ≫ p') :=
    Q.comp_mem _ _ (hQ _ _ _ (inferInstanceAs (Etale (t ≫ V.ι)))) (Q.pullback_fst _ _ hp)
  obtain ⟨X₀, hX₀⟩ := h (q ≫ p') ((D.pullbackAlong U.val.ι).refine q) hq
    (P.pullback_snd _ _ (P.pullback_snd _ _ hX))
  exact ⟨X₀, ((D.pullbackAlong U.val.ι).exists_baseChange_hom_isIso_iff_refine_of_comp q X₀).mpr
    hX₀⟩

variable {S S' : Scheme.{u}} {p : S' ⟶ S} [Surjective p] [Flat p] [QuasiCompact p] {X : Over S'}
  (D : DescentDatum p X)

/-- **Effective descent for schemes affine over the cover** (Stacks, Tag 0245). Let
`p : S' ⟶ S` be surjective, flat and quasi-compact, over an arbitrary base `S`. Every descent datum
relative to `p` on a scheme affine over `S'` is isomorphic to the canonical descent datum on the
base change of a scheme affine over `S`. -/
theorem exists_isAffineHom_baseChange_hom_isIso_of_quasiCompact [IsAffineHom X.hom] :
    ∃ X₀ : Over S, IsAffineHom X₀.hom ∧ ∃ f : Hom (baseChange p X₀) D, IsIso f.hom := by
  obtain ⟨X₀, f, hf⟩ := exists_baseChange_hom_isIso_of_forall_affineOpens_pullbackAlong
    fun (U : S.affineOpens) ↦ by
    -- Over an affine open `U`, the base change of `D` acts on a scheme affine over `U ×_S S'`,
    -- relative to the flat quasi-compact morphism `U ×_S S' ⟶ U` with affine target.
    have : IsAffine U.val.toScheme := U.property
    obtain ⟨Y₀, -, f, hf⟩ :=
      exists_isAffine_baseChange_hom_isIso_of_quasiCompact (D.pullbackAlong U.val.ι)
    exact ⟨Y₀, f, hf⟩
  exact ⟨X₀, f.mem_of_descendsAlong (P := @IsAffineHom) inferInstance, f, hf⟩

/-- **Effective descent for closed subschemes.** For `p : S' ⟶ S` surjective, flat and
quasi-compact, a descent datum relative to `p` on a closed subscheme of `S'` is isomorphic to the
canonical descent datum on the base change of a closed subscheme of `S`. -/
theorem exists_isClosedImmersion_baseChange_hom_isIso_of_quasiCompact [IsClosedImmersion X.hom] :
    ∃ X₀ : Over S, IsClosedImmersion X₀.hom ∧ ∃ f : Hom (baseChange p X₀) D, IsIso f.hom := by
  obtain ⟨X₀, -, f, hf⟩ := D.exists_isAffineHom_baseChange_hom_isIso_of_quasiCompact
  exact ⟨X₀, f.mem_of_descendsAlong (P := @IsClosedImmersion) inferInstance, f, hf⟩

/-- **Effective descent for finite schemes.** For `p : S' ⟶ S` surjective, flat and quasi-compact,
a descent datum relative to `p` on a scheme finite over `S'` is isomorphic to the canonical descent
datum on the base change of a scheme finite over `S`. -/
theorem exists_isFinite_baseChange_hom_isIso_of_quasiCompact [IsFinite X.hom] :
    ∃ X₀ : Over S, IsFinite X₀.hom ∧ ∃ f : Hom (baseChange p X₀) D, IsIso f.hom := by
  obtain ⟨X₀, -, f, hf⟩ := D.exists_isAffineHom_baseChange_hom_isIso_of_quasiCompact
  exact ⟨X₀, f.mem_of_descendsAlong (P := @IsFinite) inferInstance, f, hf⟩

/-- **Effective descent for finite étale schemes.** For `p : S' ⟶ S` surjective, flat and
quasi-compact, a descent datum relative to `p` on a scheme finite étale over `S'` is isomorphic to
the canonical descent datum on the base change of a scheme finite étale over `S`. -/
theorem exists_isFinite_etale_baseChange_hom_isIso_of_quasiCompact [IsFinite X.hom] [Etale X.hom] :
    ∃ X₀ : Over S, IsFinite X₀.hom ∧ Etale X₀.hom ∧
      ∃ f : Hom (baseChange p X₀) D, IsIso f.hom := by
  obtain ⟨X₀, hfin, f, hf⟩ := D.exists_isFinite_baseChange_hom_isIso_of_quasiCompact
  exact ⟨X₀, hfin, f.mem_of_descendsAlong (P := @Etale) inferInstance, f, hf⟩

open TauCeti.AlgebraicGeometry in
/-- **Effective descent for schemes quasi-affine over the cover** (Stacks, Tag 0247). Let
`p : S' ⟶ S` be surjective, flat and quasi-compact, over an arbitrary base `S`, and let `X ⟶ S'`
be such that the preimage of every affine open of `S'` is quasi-affine. Every descent datum
relative to `p` on `X` is isomorphic to the canonical descent datum on the base change of a
scheme over `S`. -/
theorem exists_baseChange_hom_isIso_of_isQuasiAffine_preimage
    (h : ∀ V : S'.Opens, IsAffineOpen V → (X.hom ⁻¹ᵁ V).toScheme.IsQuasiAffine) :
    ∃ (X₀ : Over S) (f : Hom (baseChange p X₀) D), IsIso f.hom := by
  have h := LineBundleClass.isRelativelyAmple_one_iff.mpr h
  refine exists_baseChange_hom_isIso_of_forall_affineOpens_pullbackAlong fun U ↦ ?_
  -- Over an affine open `U`, the base change of `D` acts on a scheme quasi-affine over
  -- `U ×_S S'`, relative to the flat quasi-compact surjection `U ×_S S' ⟶ U`.
  have : IsAffine U.val.toScheme := U.property
  have hU := h.of_isPullback (IsPullback.of_hasPullback X.hom (pullback.snd U.val.ι p))
  rw [LineBundleClass.pullback_one] at hU
  exact exists_baseChange_hom_isIso_of_isRelativelyAmple_one_of_isAffine
    (D.pullbackAlong U.val.ι) hU

end TauCeti.DescentDatum
