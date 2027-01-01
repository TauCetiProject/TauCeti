/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.VectorBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Descent

/-!
# Vector bundles on the perfection

Let `X` be a quasi-compact quasi-separated scheme over `𝔽_p`, and let `π n : X^perf ⟶ X` be the
projection of its perfection to the `n`-th stage of the Frobenius tower
(`AlgebraicGeometry.Scheme.fromPerfectionStage`). Every finitely presented module on `X^perf` is
`(π n)^* M` for some stage `n` and some finitely presented module `M` on `X`, and if the given
module is a vector bundle, or a vector bundle of rank `r`, then `M` can be chosen to be one too.

The sheaf `M` lives on `X` at a stage `n` which has to be recorded with it: a sheaf on `X^perf` is
in general not the pullback of a sheaf on `X` along the structure morphism `π 0`.

## Main results

* `AlgebraicGeometry.Scheme.exists_pullback_fromPerfectionStage_iso_of_isFinitePresentation`:
  finitely presented modules on the perfection come from a stage.
* `AlgebraicGeometry.Scheme.exists_pullback_fromPerfectionStage_iso_of_finiteLocallyFree`: vector
  bundles on the perfection come from a stage.
* `AlgebraicGeometry.Scheme.exists_pullback_fromPerfectionStage_iso_of_forall_rank_eq`: vector
  bundles of rank `r` on the perfection come from vector bundles of rank `r` on a stage.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
* The Stacks Project, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR) and
  [Tag 0B8W](https://stacks.math.columbia.edu/tag/0B8W).
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
  [CompactSpace X] [QuasiSeparatedSpace X]

/- The descent results are applied to the limit cone `isLimitPerfectionConeWhisker`. Its stages are
`X` and its projection at `i` is `fromPerfectionStage` at
`(frobeniusTowerIndexEquiv.functor.obj i).unop`, by unfolding `Cone.whisker`, `perfectionCone` and
`frobeniusTower`; the last step of each proof uses this unfolding. -/

/-- **Finitely presented modules on the perfection come from a finite Frobenius stage.** Every
finitely presented module on the perfection of a quasi-compact quasi-separated scheme `X` over
`𝔽_p` is the pullback of a finitely presented module on `X` along the projection to some stage. -/
theorem exists_pullback_fromPerfectionStage_iso_of_isFinitePresentation
    (E : (X.perfection p hX).Modules) [E.IsFinitePresentation] :
    ∃ (n : ℕ) (M : X.Modules) (_ : M.IsFinitePresentation),
      Nonempty ((Modules.pullback (X.fromPerfectionStage p hX n)).obj M ≅ E) := by
  -- Instance search does not identify the point of the limit cone with the perfection.
  let E' : ((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.functor).pt.Modules := E
  have : E'.IsFinitePresentation := ‹E.IsFinitePresentation›
  obtain ⟨i, -, M, hM, h⟩ :=
    (X.isLimitPerfectionConeWhisker p hX).exists_pullback_obj_iso_of_isFinitePresentation
      (frobeniusTowerIndexEquiv.inverse.obj (op 0)) E'
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj i).unop, M, hM, h⟩

/-- **Vector bundles on the perfection come from a finite Frobenius stage.** Every finite locally
free sheaf on the perfection of a quasi-compact quasi-separated scheme `X` over `𝔽_p` is the
pullback of a finite locally free sheaf on `X` along the projection to some stage. -/
theorem exists_pullback_fromPerfectionStage_iso_of_finiteLocallyFree
    (E : FiniteLocallyFreeSheaf (X.perfection p hX)) :
    ∃ (n : ℕ) (M : FiniteLocallyFreeSheaf X),
      Nonempty ((FiniteLocallyFreeSheaf.pullback (X.fromPerfectionStage p hX n)).obj M ≅ E) := by
  obtain ⟨i, -, M, h⟩ :=
    (X.isLimitPerfectionConeWhisker p hX).exists_pullback_obj_iso_of_finiteLocallyFree
      (frobeniusTowerIndexEquiv.inverse.obj (op 0)) E
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj i).unop, M, h⟩

/-- **Vector bundles of rank `r` on the perfection come from a finite Frobenius stage**, where they
also have rank `r`. -/
theorem exists_pullback_fromPerfectionStage_iso_of_forall_rank_eq
    (E : FiniteLocallyFreeSheaf (X.perfection p hX)) {r : ℕ} (hE : ∀ x, E.rank x = r) :
    ∃ (n : ℕ) (M : FiniteLocallyFreeSheaf X), (∀ x, M.rank x = r) ∧
      Nonempty ((FiniteLocallyFreeSheaf.pullback (X.fromPerfectionStage p hX n)).obj M ≅ E) := by
  obtain ⟨i, -, M, hM, h⟩ :=
    (X.isLimitPerfectionConeWhisker p hX).exists_pullback_obj_iso_of_forall_rank_eq
      (frobeniusTowerIndexEquiv.inverse.obj (op 0)) E hE
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj i).unop, M, hM, h⟩

end AlgebraicGeometry.Scheme
