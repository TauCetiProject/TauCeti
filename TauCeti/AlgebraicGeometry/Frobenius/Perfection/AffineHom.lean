/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic

import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# The perfection reflects affine and integral morphisms

Let `p` be a prime. A scheme `X` over `𝔽_p` is affine if and only if its perfection `X^perf` is, and
a morphism of schemes over `𝔽_p` is affine, respectively integral, if and only if its perfection is
(Bhatt–Scholze 2017, Lemma 3.4 (iii), (v)).

The other properties in the list (i)–(vii) of that lemma descend along universal homeomorphisms for
formal reasons, and are treated in `TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic`. That
affineness of `X^perf` implies affineness of `X` is a theorem on limits: `X^perf` is the limit of
the tower `⋯ ⟶ X ⟶ X ⟶ X` of absolute Frobenius morphisms, whose transition morphisms are affine,
and if such a limit of quasi-compact quasi-separated schemes is affine, then so is one of the
stages, which here are all equal to `X`. The case of an affine morphism follows, since the
perfection of an open subscheme `V` of `X` is the preimage of `V` in `X^perf`.

## Main results

* `AlgebraicGeometry.Scheme.isAffine_perfection_iff`: `X^perf` is affine exactly when `X` is.
* `AlgebraicGeometry.Scheme.Hom.isAffineHom_perfection_iff`: `f^perf` is affine exactly when `f`
  is.
* `AlgebraicGeometry.Scheme.Hom.isIntegralHom_perfection_iff`: `f^perf` is integral exactly when
  `f` is.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 3.4.
* The Stacks Project, [Tag 01Z6](https://stacks.math.columbia.edu/tag/01Z6), affineness of a stage
  of a limit.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- **A scheme over `𝔽_p` is affine exactly when its perfection is.** -/
@[simp]
theorem isAffine_perfection_iff (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hX : (p : Γ(X, ⊤)) = 0) : IsAffine (X.perfection p hX) ↔ IsAffine X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isAffine_of_isAffineHom (X.fromPerfection p hX)⟩
  have : CompactSpace X :=
    (X.fromPerfection p hX).surjective.compactSpace (X.fromPerfection p hX).continuous
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_surjective (X.fromPerfection p hX)
  have : IsAffine ((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.{u}.functor).pt := by
    simpa using h
  obtain ⟨i, hi⟩ := exists_isAffine_of_isLimit _ _ (X.isLimitPerfectionConeWhisker p hX)
  simpa using hi

namespace Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
  (hY : (p : Γ(Y, ⊤)) = 0)

/-- The perfection of `f` is affine exactly when `f` is (Bhatt–Scholze 2017, Lemma 3.4 (iii)). -/
@[simp]
theorem isAffineHom_perfection_iff : IsAffineHom (f.perfection p hX hY) ↔ IsAffineHom f := by
  refine ⟨fun _ ↦ ⟨fun U hU ↦ ?_⟩, fun _ ↦ inferInstance⟩
  -- The perfection of the open subscheme `V = f ⁻¹ᵁ U` is its preimage in `X^perf`, which is also
  -- the preimage of the affine open `U` under the affine morphism `X^perf ⟶ Y^perf ⟶ Y`.
  let V := f ⁻¹ᵁ U
  have hV := natCast_eq_zero_of_hom V.ι hX
  have : IsAffine (X.fromPerfection p hX ⁻¹ᵁ V) := by
    rw [← Hom.comp_preimage, ← perfection_fromPerfection f p hX hY]
    exact hU.preimage _
  let e := (V.ι.isPullback_perfection_of_etale p hV hX).isoIsPullback _ _
    (isPullback_morphismRestrict (X.fromPerfection p hX) V)
  exact (V.toScheme.isAffine_perfection_iff p hV).1 (.of_isIso e.hom)

/-- The perfection of `f` is integral exactly when `f` is (Bhatt–Scholze 2017, Lemma 3.4 (v)). -/
@[simp]
theorem isIntegralHom_perfection_iff :
    IsIntegralHom (f.perfection p hX hY) ↔ IsIntegralHom f := by
  simp [IsIntegralHom.iff_universallyClosed_and_isAffineHom]

end Hom

end AlgebraicGeometry.Scheme
