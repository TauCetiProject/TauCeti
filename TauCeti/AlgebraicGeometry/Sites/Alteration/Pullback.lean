/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Alteration.Coreflection
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Fibre products in the category of alterations

Over a locally noetherian base `S`, the category alt/S has fibre products. For morphisms
`f : X ⟶ Z` and `g : Y ⟶ Z` of alt/S, the ordinary fibre product `X ×_Z Y` is of finite type
and has finite generic fibres over `S`, but it may have vertical components and nilpotents.
Its maximally dominating part `(X ×_Z Y)^md`, the reduced closure of its generic fibre, is the
fibre product in alt/S; its projections are those of `X ×_Z Y` restricted to the closed
subscheme.

Together with the terminal object `S_red`, this gives all finite limits in alt/S. Fibre products
are what pull covering families back in the alteration topologies on alt/S.

When `f` is smooth (for instance étale), `X ×_Z Y` is already reduced and maximally dominating over
`S`, so nothing is discarded and the base change of `f` in alt/S is étale when `f` is. When `f` is
universally closed and surjective, the image of `(X ×_Z Y)^md ⟶ Y` is closed and contains every
component-generic point of `Y`, so the base change of `f` in alt/S is still surjective.

For example, over `S = 𝔸²_k` the ordinary square `X ×_S X` of the blow-up `X` of the origin
contains the vertical component `E ×_k E` over the exceptional divisor `E`, and the fibre
product in alt/S keeps only the closure of the diagonal generic part.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Alt.pullbackObj f g`: the object `(X ×_Z Y)^md` of alt/S, with
  projections `AlgebraicGeometry.Scheme.Alt.pullbackFst` and
  `AlgebraicGeometry.Scheme.Alt.pullbackSnd`.
* `AlgebraicGeometry.Scheme.Alt.isPullback`: these projections form a fibre product square.
* `AlgebraicGeometry.Scheme.Alt.exists_isIso_comp_pullbackSnd`: in any fibre product square of
  alt/S, a side is an isomorphism followed by the chosen projection.
* `AlgebraicGeometry.Scheme.Alt.isIso_dominantPartι_pullback_fst_comp_of_smooth`: the ordinary
  fibre product along a smooth morphism is its own maximally dominating part.
* `AlgebraicGeometry.Scheme.Alt.etale_pullbackSnd`,
  `AlgebraicGeometry.Scheme.Alt.isProper_pullbackSnd`,
  `AlgebraicGeometry.Scheme.Alt.universallyClosed_pullbackSnd` and
  `AlgebraicGeometry.Scheme.Alt.surjective_pullbackSnd`: base change in alt/S preserves étale,
  proper and universally closed morphisms, and universally closed surjections.
* `AlgebraicGeometry.Scheme.Alt.hasFiniteLimits`: alt/S has finite limits.

## References

* F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II,
  Propositions 1.2.5 and 1.2.6, in *Travaux de Gabber*, Astérisque **363–364** (2014).
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Alt

variable {S : Scheme.{u}} {X Y Z : S.Alt} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The ordinary fibre product of two morphisms of alt/S has finite generic fibres over the
base. -/
lemma isFiniteOverGenericPoints_pullback_fst_comp :
    (pullback.fst f.hom.left g.hom.left ≫ X.hom).IsFiniteOverGenericPoints := by
  have hX := X.isFiniteOverGenericPoints
  have hY := Y.isFiniteOverGenericPoints
  rw [← w f] at hX ⊢
  rw [← w g] at hY
  exact hX.pullback_fst_comp_comp hY

/-- The ordinary fibre product of a smooth (for instance étale) morphism of alt/S with any
morphism of alt/S is reduced and maximally dominating over the base, so it is its own maximally
dominating part. -/
theorem isIso_dominantPartι_pullback_fst_comp_of_smooth [Smooth f.hom.left] :
    IsIso (pullback.fst f.hom.left g.hom.left ≫ X.hom).dominantPartι := by
  have : IsReduced (pullback f.hom.left g.hom.left) :=
    (pullback.snd f.hom.left g.hom.left).isReduced_of_smooth
  apply Hom.isIso_dominantPartι
  rw [← w f, pullback.condition_assoc, w g]
  exact Y.isMaximallyDominating.comp (Hom.isMaximallyDominating_of_flat (pullback.snd _ _))

variable [IsLocallyNoetherian S]

/-- The maximally dominating part `(X ×_Z Y)^md` of the ordinary fibre product, as an object of
alt/S. It is the fibre product in alt/S (`AlgebraicGeometry.Scheme.Alt.isPullback`). -/
-- Built with `Alt.mk` rather than `FiniteType.dominantPartAlt`, so that its scheme and maps are
-- stated for `pullback.fst _ _ ≫ X.hom` itself rather than through a `FiniteType.mk` wrapper,
-- which simp cannot remove from the dependent type of the maximally dominating part.
noncomputable abbrev pullbackObj : S.Alt :=
  mk (pullback.fst f.hom.left g.hom.left ≫ X.hom).dominantPartHom
    (@Hom.isMaximallyDominating_dominantPartHom _ _ _
      (LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f.hom.left g.hom.left ≫ X.hom)))
    (Hom.isFiniteOverGenericPoints_dominantPartHom _
      (isFiniteOverGenericPoints_pullback_fst_comp f g))

/-- The first projection of the fibre product in alt/S. -/
noncomputable def pullbackFst : pullbackObj f g ⟶ X :=
  homMk (Hom.dominantPartι _ ≫ pullback.fst _ _) (by simp)

/-- The second projection of the fibre product in alt/S. -/
noncomputable def pullbackSnd : pullbackObj f g ⟶ Y :=
  homMk (Hom.dominantPartι _ ≫ pullback.snd _ _) (by
    rw [Category.assoc, ← w g, ← pullback.condition_assoc, w f]
    simp)

/-- The first projection restricts the ordinary first projection to the maximally dominating
part. -/
@[simp]
lemma pullbackFst_hom_left :
    (pullbackFst f g).hom.left =
      (pullback.fst f.hom.left g.hom.left ≫ X.hom).dominantPartι ≫ pullback.fst _ _ :=
  (rfl)

/-- The second projection restricts the ordinary second projection to the maximally dominating
part. -/
@[simp]
lemma pullbackSnd_hom_left :
    (pullbackSnd f g).hom.left =
      (pullback.fst f.hom.left g.hom.left ≫ X.hom).dominantPartι ≫ pullback.snd _ _ :=
  (rfl)

/-- **Fibre products in alt/S.** The maximally dominating part of the ordinary fibre product,
with the restricted projections, is a fibre product in alt/S. -/
theorem isPullback : IsPullback (pullbackFst f g) (pullbackSnd f g) f g :=
  -- A compatible pair factors through the ordinary fibre product, then uniquely through its
  -- maximally dominating part, since the source is reduced and maximally dominating.
  IsPullback.of_isLimit (c := PullbackCone.mk _ _ (by ext; simp [pullback.condition])) <|
    PullbackCone.IsLimit.mk _
      (fun s ↦ homMk
        (Hom.liftDominantPart _
          (pullback.lift s.fst.hom.left s.snd.hom.left
            (by simpa using congrArg (fun φ ↦ φ.hom.left) s.condition))
          (by
            rw [pullback.lift_fst_assoc, w]
            exact s.pt.isMaximallyDominating))
        (by simp))
      (fun s ↦ by ext; simp)
      (fun s ↦ by ext; simp)
      (fun s m h₁ h₂ ↦ by
        ext
        apply Hom.dominantPart_hom_ext
        apply pullback.hom_ext
        · simpa using congrArg (fun φ ↦ φ.hom.left) h₁
        · simpa using congrArg (fun φ ↦ φ.hom.left) h₂)

variable {f g} in
/-- In a fibre product square of alt/S, the side parallel to `f` is an isomorphism of schemes
followed by the chosen projection `pullbackSnd f g`. -/
theorem exists_isIso_comp_pullbackSnd {W : S.Alt} {fst : W ⟶ X} {snd : W ⟶ Y}
    (h : IsPullback fst snd f g) :
    ∃ e : W.left ⟶ (pullbackObj f g).left, IsIso e ∧
      e ≫ (pullbackSnd f g).hom.left = snd.hom.left := by
  let e := h.isoIsPullback _ _ (isPullback f g)
  refine ⟨e.hom.hom.left, ((forget S ⋙ Over.forget S).mapIso e).isIso_hom, ?_⟩
  rw [← h.isoIsPullback_hom_snd _ _ (isPullback f g), ObjectProperty.FullSubcategory.comp_hom,
    Over.comp_left]

/-- The base change in alt/S of an étale morphism is étale. -/
instance etale_pullbackSnd [Etale f.hom.left] : Etale (pullbackSnd f g).hom.left := by
  have := isIso_dominantPartι_pullback_fst_comp_of_smooth f g
  rw [pullbackSnd_hom_left]
  infer_instance

/-- The base change in alt/S of a proper morphism is proper. -/
instance isProper_pullbackSnd [IsProper f.hom.left] : IsProper (pullbackSnd f g).hom.left := by
  rw [pullbackSnd_hom_left]
  infer_instance

/-- The base change in alt/S of a universally closed morphism is universally closed. -/
instance universallyClosed_pullbackSnd [UniversallyClosed f.hom.left] :
    UniversallyClosed (pullbackSnd f g).hom.left := by
  rw [pullbackSnd_hom_left]
  infer_instance

/-- The base change in alt/S of a universally closed surjective (for instance proper surjective)
morphism is surjective, although `(X ×_Z Y)^md` discards the vertical components of
`X ×_Z Y`. -/
instance surjective_pullbackSnd [UniversallyClosed f.hom.left] [Surjective f.hom.left] :
    Surjective (pullbackSnd f g).hom.left := by
  -- Every component-generic point of `Y` lies under a point of the generic fibre of `X ×_Z Y`
  -- over `S`, hence in the image of `(X ×_Z Y)^md`, and this image is closed.
  refine ⟨Set.range_eq_univ.mp ?_⟩
  have hgen : genericPoints Y.left ⊆ Set.range (pullbackSnd f g).hom.left := by
    intro y hy
    obtain ⟨t, rfl⟩ := (pullback.snd f.hom.left g.hom.left).surjective y
    have ht : t ∈ Set.range (pullback.fst f.hom.left g.hom.left ≫ X.hom).dominantPartι := by
      rw [Hom.range_dominantPartι]
      apply subset_closure
      rw [Set.mem_preimage, ← w f, pullback.condition_assoc, w g]
      exact Y.hom.isMaximallyDominating_iff.mp Y.isMaximallyDominating _ hy
    obtain ⟨p, rfl⟩ := ht
    exact ⟨p, by simp⟩
  have hclosed : IsClosed (Set.range (pullbackSnd f g).hom.left) :=
    (pullbackSnd f g).hom.left.isClosedMap.isClosed_range
  rw [← Set.univ_subset_iff, ← genericPoints.closure (X := Y.left)]
  exact hclosed.closure_subset_iff.mpr hgen

/-- Over a locally noetherian base, alt/S has fibre products. -/
instance : HasPullbacks S.Alt :=
  @hasPullbacks_of_hasLimit_cospan _ _ fun {_ _ _ f g} ↦ (isPullback f g).hasPullback

/-- Over a locally noetherian base, alt/S has finite limits: it has fibre products and the
terminal object `S_red`. -/
instance hasFiniteLimits : HasFiniteLimits S.Alt :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

end AlgebraicGeometry.Scheme.Alt
