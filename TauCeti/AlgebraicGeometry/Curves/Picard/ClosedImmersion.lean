/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.AbelJacobiBaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ClosedImmersion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# The Abel–Jacobi morphism is a closed immersion in positive genus

Let `X` be a smooth proper geometrically connected curve over a field `k`, with a rational point
`x₀`, and let `J` represent the degree-zero Picard fppf sheaf of `X`, for instance the Jacobian
`jacobian (X ↘ Spec k)`. The Abel–Jacobi morphism `a : X ⟶ J`, `x ↦ 𝒪(x − x₀)`, is a closed
immersion exactly when the genus of `X` is positive (`isClosedImmersion_abelJacobi_iff`).

Over an algebraically closed field the closed immersion is
`isClosedImmersion_abelJacobi_of_isAlgClosed`. Over an arbitrary field, the base change of `a` to
an algebraic closure `K` of `k` is, up to the isomorphism `jacobianBaseChangeIso`, the
Abel–Jacobi morphism of the curve `X_K`, whose genus is that of `X`; closed immersions descend
along the surjective, flat and quasi-compact morphism `Spec K ⟶ Spec k`. In genus zero the
Jacobian is `Spec k`, so a closed immersion `X ⟶ J` would make `X` zero-dimensional.

## Main results

* `TauCeti.AlgebraicGeometry.isClosedImmersion_abelJacobi`: in positive genus, the Abel–Jacobi
  morphism into any representing object of the degree-zero Picard fppf sheaf is a closed
  immersion;
* `TauCeti.AlgebraicGeometry.isClosedImmersion_abelJacobi_iff`: it is a closed immersion exactly
  when the genus is positive.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Proposition 2.3 and
  Lemma 2.4.
* The Stacks Project, *Descent*, [Tag 02L6](https://stacks.math.columbia.edu/tag/02L6), for the
  descent of closed immersions along fpqc morphisms.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
  {J : Over (Spec (.of k))}
  (hPic : ((relativePicardDegreeZeroFppfSheaf (X ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J)

/-- The Abel–Jacobi morphism into the Jacobian of a curve of positive genus is a closed
immersion. -/
private theorem isClosedImmersion_abelJacobi_jacobian (hg : 0 < X.genus k) :
    IsClosedImmersion
      (abelJacobi (X ↘ Spec (.of k)) hx₀ (jacobianRepresentableBy (X ↘ Spec (.of k)))).left := by
  let K := AlgebraicClosure k
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  -- The base-changed curve `X_K`, with its structure morphism to `Spec K`.
  let : (pullback g (X ↘ Spec (.of k))).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  have : IsProper (pullback g (X ↘ Spec (.of k)) ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.fst g _))
  have : SmoothOfRelativeDimension 1 (pullback g (X ↘ Spec (.of k)) ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst g _))
  have : GeometricallyConnected (pullback g (X ↘ Spec (.of k)) ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (pullback.fst g _))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  have hgK : Module.finrank K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback g (X ↘ Spec (.of k)))).obj 1)
        > 0 := by
    rw [finrank_cohomology_trivial_pullback k K g 1, ← Scheme.genus_def]
    exact hg
  -- Over `K`, the Abel–Jacobi morphism of `X_K` is a closed immersion, hence so is the base
  -- change of the Abel–Jacobi morphism of `X`.
  have hK : IsClosedImmersion (abelJacobiBaseChange (X ↘ Spec (.of k)) K hx₀).left := by
    have h : IsClosedImmersion (abelJacobi (pullback.fst g (X ↘ Spec (.of k)))
        (baseChangeSection_fst (X ↘ Spec (.of k)) x₀ hx₀ (Over.mk g))
        (jacobianRepresentableBy (pullback.fst g (X ↘ Spec (.of k))))).left :=
      isClosedImmersion_abelJacobi_of_isAlgClosed _ _ hgK
    have : IsIso (AbelianVariety.Hom.toOverHom
        (jacobianBaseChangeIso (X ↘ Spec (.of k)) K).hom).left :=
      inferInstanceAs
        (IsIso (AbelianVariety.Hom.toSchemeHom (jacobianBaseChangeIso (X ↘ Spec (.of k)) K).hom))
    rw [← abelJacobi_comp_jacobianBaseChangeIso_hom, Over.comp_left,
      cancel_right_of_respectsIso @IsClosedImmersion]
    exact h
  rw [abelJacobiBaseChange_eq, Over.comp_left, Over.comp_left, Over.eqToHom_left,
    cancel_left_of_respectsIso @IsClosedImmersion,
    cancel_right_of_respectsIso @IsClosedImmersion] at hK
  -- The projection `J_K ⟶ J` is surjective, flat and quasi-compact, as a base change of `g`.
  have hR : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (pullback.fst (jacobian (X ↘ Spec (.of k))).toOver.hom g) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact of_isPullback_of_descendsAlong (Over.isPullback_pullback_map_left g _) hR hK

/-- **The Abel–Jacobi morphism is a closed immersion in positive genus.** For a smooth proper
geometrically connected curve `X` of positive genus over a field `k`, with a rational point `x₀`,
the Abel–Jacobi morphism `X ⟶ J`, `x ↦ 𝒪(x − x₀)`, into any representing object `J` of the
degree-zero Picard fppf sheaf of `X` is a closed immersion. -/
theorem isClosedImmersion_abelJacobi (hg : 0 < X.genus k) :
    IsClosedImmersion (abelJacobi (X ↘ Spec (.of k)) hx₀ hPic).left := by
  rw [← abelJacobi_comp_uniqueUpToIso_inv (X ↘ Spec (.of k)) hx₀ hPic
    (jacobianRepresentableBy (X ↘ Spec (.of k))), Over.comp_left]
  have := isClosedImmersion_abelJacobi_jacobian hx₀ hg
  infer_instance

/-- **The Abel–Jacobi morphism is a closed immersion exactly in positive genus.** For a smooth
proper geometrically connected curve `X` over a field `k`, with a rational point `x₀`, the
Abel–Jacobi morphism `X ⟶ J` into a representing object `J` of the degree-zero Picard fppf sheaf
of `X` is a closed immersion if and only if the genus of `X` is positive. -/
theorem isClosedImmersion_abelJacobi_iff :
    IsClosedImmersion (abelJacobi (X ↘ Spec (.of k)) hx₀ hPic).left ↔ 0 < X.genus k := by
  refine ⟨fun h ↦ Nat.pos_of_ne_zero fun hg ↦ ?_, isClosedImmersion_abelJacobi hx₀ hPic⟩
  -- In genus zero the Jacobian, hence `J`, is `Spec k`, and the one-dimensional `X` does not
  -- embed into a point.
  have : IsIso (jacobian (X ↘ Spec (.of k))).toOver.hom :=
    (AbelianVariety.isIso_toOver_hom_iff _).mpr (by rw [Scheme.dim_jacobian, hg, Nat.cast_zero])
  have : IsIso J.hom := by
    rw [← Over.w (hPic.uniqueUpToIso (jacobianRepresentableBy (X ↘ Spec (.of k)))).hom]
    infer_instance
  -- So the structure morphism of `X` is a closed immersion into a point.
  have : IsClosedImmersion (X ↘ Spec (.of k)) := by
    have hw : (abelJacobi (X ↘ Spec (.of k)) hx₀ hPic).left ≫ J.hom = X ↘ Spec (.of k) :=
      Over.w _
    rw [← hw]
    infer_instance
  have : Nonempty X := ⟨x₀ (Nonempty.some inferInstance)⟩
  have h1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := 1) (X ↘ Spec (.of k))
  have h0 := ((X ↘ Spec (.of k)).isClosedEmbedding.isInducing.topologicalKrullDim_le).trans
    (topologicalKrullDim_zero_of_discreteTopology (Spec (.of k)))
  rw [h1] at h0
  exact absurd h0 (by decide)

end TauCeti.AlgebraicGeometry
