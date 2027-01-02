/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic

/-!
# Rank of the Frobenius pushforward of relative differential forms

Let `S` be a scheme with `(p : Γ(S, ⊤)) = 0` (`p` prime) and let `π : X ⟶ S` be smooth of
relative dimension `d`. The relative Frobenius `F_{X/S} : X ⟶ X^{(p)}` is finite, flat, and
locally of finite presentation of rank `p ^ d`, while the sheaf of relative `q`-forms
`⋀^q Ω_{X/S}` is finite locally free of rank `d.choose q`. Consequently, `F_{X/S,*} (⋀^q Ω_{X/S})`
is finite locally free over `X^{(p)}` of rank `d.choose q * p ^ d` ([Kat72, (2.0.2)]). The same
holds for the `n`-th iterated relative Frobenius `F_{X/S}^n`, with rank `d.choose q * p ^ (d * n)`.

## Main results

The names below are in the namespace `AlgebraicGeometry.Scheme.Hom`.

* `rank_pushforward_relativeFrobenius_exteriorPower_relativeDifferentialsBundle_apply`:
  rank `d.choose q * p ^ d` for `F_{X/S,*} (⋀^q Ω_{X/S})`.
* `rank_pushforward_relativeFrobenius_relativeDifferentialsBundle_apply`:
  rank `d * p ^ d` for `F_{X/S,*} Ω_{X/S}`.
* `rank_pushforward_iterateRelativeFrobenius_exteriorPower_relativeDifferentialsBundle_apply`:
  rank `d.choose q * p ^ (d * n)` for `F_{X/S,*}^n (⋀^q Ω_{X/S})`.

## References

* [Kat72] N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1–118, (2.0.2).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} (π : X ⟶ S) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- For `π : X ⟶ S` smooth of relative dimension `d` over an `𝔽_p`-scheme `S`, the pushforward of
`⋀^q Ω_{X/S}` along the relative Frobenius has rank `d.choose q * p ^ d` at every point. -/
theorem rank_pushforward_relativeFrobenius_exteriorPower_relativeDifferentialsBundle_apply
    (d q : ℕ) [SmoothOfRelativeDimension d π] (y : (pullback π (S.frobenius p hS) : Scheme.{u})) :
    have := SmoothOfRelativeDimension.smooth d π
    ((FiniteLocallyFreeSheaf.pushforward (π.relativeFrobenius p hS)).obj
      ((FiniteLocallyFreeSheaf.exteriorPower X q).obj π.relativeDifferentialsBundle)).rank y =
      d.choose q * p ^ d := by
  have := SmoothOfRelativeDimension.smooth d π
  dsimp only
  rw [FiniteLocallyFreeSheaf.rank_pushforward_apply _ _ y (n := d.choose q) (fun x _ ↦
      π.rank_exteriorPower_relativeDifferentialsBundle_apply d q x),
    π.finrank_relativeFrobenius_of_smoothOfRelativeDimension hS d]

/-- For `π : X ⟶ S` smooth of relative dimension `d` over an `𝔽_p`-scheme `S`, the pushforward of
`Ω_{X/S}` along the relative Frobenius has rank `d * p ^ d` at every point. -/
theorem rank_pushforward_relativeFrobenius_relativeDifferentialsBundle_apply
    (d : ℕ) [SmoothOfRelativeDimension d π] (y : (pullback π (S.frobenius p hS) : Scheme.{u})) :
    have := SmoothOfRelativeDimension.smooth d π
    ((FiniteLocallyFreeSheaf.pushforward (π.relativeFrobenius p hS)).obj
      π.relativeDifferentialsBundle).rank y = d * p ^ d := by
  have := SmoothOfRelativeDimension.smooth d π
  dsimp only
  rw [FiniteLocallyFreeSheaf.rank_pushforward_apply _ _ y (n := d) (fun x _ ↦
      π.rank_relativeDifferentialsBundle_apply d x),
    π.finrank_relativeFrobenius_of_smoothOfRelativeDimension hS d]

/-- For `π : X ⟶ S` smooth of relative dimension `d` over an `𝔽_p`-scheme `S`, the pushforward of
`⋀^q Ω_{X/S}` along the `n`-th iterated relative Frobenius has rank `d.choose q * p ^ (d * n)`. -/
theorem rank_pushforward_iterateRelativeFrobenius_exteriorPower_relativeDifferentialsBundle_apply
    (n d q : ℕ) [SmoothOfRelativeDimension d π]
    (y : (pullback π (S.iterateFrobenius p hS n) : Scheme.{u})) :
    have := SmoothOfRelativeDimension.smooth d π
    ((FiniteLocallyFreeSheaf.pushforward (π.iterateRelativeFrobenius p hS n)).obj
      ((FiniteLocallyFreeSheaf.exteriorPower X q).obj π.relativeDifferentialsBundle)).rank y =
      d.choose q * p ^ (d * n) := by
  have := SmoothOfRelativeDimension.smooth d π
  dsimp only
  rw [FiniteLocallyFreeSheaf.rank_pushforward_apply _ _ y (n := d.choose q) (fun x _ ↦
      π.rank_exteriorPower_relativeDifferentialsBundle_apply d q x),
    π.finrank_iterateRelativeFrobenius_of_smoothOfRelativeDimension p hS n d]

end AlgebraicGeometry.Scheme.Hom
