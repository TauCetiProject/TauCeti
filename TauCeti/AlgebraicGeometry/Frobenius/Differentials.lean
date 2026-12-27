/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim

/-!
# The rank of the relative Frobenius and the rank of the differentials

Let `R` be a ring in which the prime `p` vanishes and `X` a smooth scheme over `Spec R`. The
relative dimension of `X` at a point `x` is the rank of the finite locally free sheaf `Ω_{X/R}`
at `x`. So the relative Frobenius of `X` has rank `p ^ r`, with `r` the rank of `Ω_{X/R}` at `x`,
at the point of the twist `X^{(p)}` that corresponds to `x`.

## Main results

* `TauCeti.AlgebraicGeometry.finrank_relativeFrobenius_eq_pow_rank_relativeDifferentials`: the
  rank of the relative Frobenius in terms of the rank of `Ω_{X/R}`.

## References

* The Stacks Project, [Tag 0CC6](https://stacks.math.columbia.edu/tag/0CC6), Frobenii.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- **The rank of the relative Frobenius is `p` to the rank of the differentials.** For a smooth
scheme `X` over `Spec R`, where `p` vanishes in `R`, the relative Frobenius of `X` has rank
`p ^ r` at `y`, where `r` is the rank of `Ω_{X/R}` at the image of `y` in `X`. -/
theorem finrank_relativeFrobenius_eq_pow_rank_relativeDifferentials (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] {p : ℕ} [Fact p.Prime]
    (hR : (p : Γ(Spec (.of R), ⊤)) = 0) :
    ((X ↘ Spec (.of R)).relativeFrobenius p hR).finrank = fun y ↦
      p ^ (FiniteLocallyFreeSheaf.relativeDifferentials R X).rank
        (pullback.fst (X ↘ Spec (.of R)) ((Spec (.of R)).frobenius p hR) y) :=
  Scheme.Hom.finrank_relativeFrobenius_of_smooth _ hR _ fun _ ↦
    ⟨_, mem_smoothLocusOfDim_iff_of_smooth.mpr rfl, by
      rw [Scheme.Opens.ι_comp_over]
      exact smoothOfRelativeDimension_smoothLocusOfDim R X _⟩

end TauCeti.AlgebraicGeometry
