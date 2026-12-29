/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank

/-!
# The rank of the relative Frobenius and the rank of the differentials

For a smooth morphism `π : X ⟶ S` in characteristic `p`, the relative Frobenius has rank
`p ^ r` at a point of the twist, where `r` is the rank of `Ω_{X/S}` at its image in `X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finrank_relativeFrobenius_eq_pow_rank_relativeDifferentialsBundle`
  gives the rank formula over an arbitrary base.
* `TauCeti.AlgebraicGeometry.finrank_relativeFrobenius_eq_pow_rank_relativeDifferentials`: the
  rank of the relative Frobenius in terms of the rank of `Ω_{X/R}`.

## References

* The Stacks Project, [Tag 0CC6](https://stacks.math.columbia.edu/tag/0CC6), Frobenii.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry
/-- Over any base on which `p` vanishes, the rank of the relative Frobenius of a smooth
morphism is `p` raised to the rank of the bundle of relative differentials. -/
theorem finrank_relativeFrobenius_eq_pow_rank_relativeDifferentialsBundle
    {X S : Scheme.{u}} (π : X ⟶ S) [Smooth π] {p : ℕ} [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) :
    (π.relativeFrobenius p hS).finrank = fun y ↦
      p ^ π.relativeDifferentialsBundle.rank (pullback.fst π (S.frobenius p hS) y) := by
  apply π.finrank_relativeFrobenius_of_smooth hS π.relativeDifferentialsBundle.rank
  intro x
  obtain ⟨V, n, hx, hn⟩ := π.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  have := SmoothOfRelativeDimension.smooth n (V.ι ≫ π)
  refine ⟨V, hx, ?_⟩
  have hr : π.relativeDifferentialsBundle.rank x = n := by
    refine (FiniteLocallyFreeSheaf.rank_pullback_apply V.ι π.relativeDifferentialsBundle
      ⟨x, hx⟩).symm.trans ?_
    rw [FiniteLocallyFreeSheaf.rank_eq_of_iso
        (F := (V.ι ≫ π).relativeDifferentialsBundle)
        (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
          (congrArg _ π.relativeDifferentialsBundle_obj)) ≪≫
          ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app π.relativeDifferentials).symm ≪≫
          π.relativeDifferentialsRestrictIso V.ι ≪≫
          eqToIso (V.ι ≫ π).relativeDifferentialsBundle_obj.symm)]
    exact (V.ι ≫ π).rank_relativeDifferentialsBundle_apply n _
  exact hr.symm ▸ hn

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

/-- **The rank of the relative Frobenius is `p` to the rank of the differentials.** For a smooth
scheme `X` over `Spec R`, where `p` vanishes in `R`, the relative Frobenius of `X` has rank
`p ^ r` at `y`, where `r` is the rank of `Ω_{X/R}` at the image of `y` in `X`. -/
theorem finrank_relativeFrobenius_eq_pow_rank_relativeDifferentials (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] {p : ℕ} [Fact p.Prime]
    (hR : (p : Γ(Spec (.of R), ⊤)) = 0) :
    ((X ↘ Spec (.of R)).relativeFrobenius p hR).finrank = fun y ↦
      p ^ (FiniteLocallyFreeSheaf.relativeDifferentials R X).rank
        (pullback.fst (X ↘ Spec (.of R)) ((Spec (.of R)).frobenius p hR) y) := by
  rw [Scheme.Hom.finrank_relativeFrobenius_eq_pow_rank_relativeDifferentialsBundle,
    FiniteLocallyFreeSheaf.rank_eq_of_iso
      (F := FiniteLocallyFreeSheaf.relativeDifferentials R X)
      (eqToIso (X ↘ Spec (.of R)).relativeDifferentialsBundle_obj ≪≫
        X.relativeDifferentialsOverSpecIso R ≪≫
        eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X).symm)]

end TauCeti.AlgebraicGeometry
