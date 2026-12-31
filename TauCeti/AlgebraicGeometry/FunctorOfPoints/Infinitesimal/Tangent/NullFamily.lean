/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.Tangent.Polynomial

/-!
# Null families of maps of schemes

Let `f : R → k` be a ring homomorphism to a field, `W` and `Z` schemes over `R`, `u_i : W ⟶ Z` a
family of morphisms over `R` and `a_i ∈ k` weights. For a morphism `c : W ⟶ Z`, a *coincidence* is
a pair `(i, y)` with `a_i ≠ 0` and `y ∈ W(k)` a point along `f` with `c(y) = u_i(y)`.

The holomorphic Lefschetz (Woods Hole) formula attaches to a coincidence with tangent polynomial
`P` (`TauCeti.FunctorOfPoints.IsTangentPoly`), `P(1) ≠ 0`, the *local term* of degree `h`, which is
`a_i [X^h]P / P(1)`: with `P(t) = P(0) det(1 - t A)` it is `a_i [t^h]det(1 - t A) / det(1 - A)`. The
family is *null* of rank `d` in degree `h` (`TauCeti.IsNullFamily`) if for every `c` with only such
coincidences there are finitely many of them and their local terms add up to `0`. This is the form
in which the vanishing of `∑ a_i u_i^*` on Hodge classes of degree `h` is used to count fixed
points.

## Main definitions

* `TauCeti.IsNullFamily f u a d h`: the maps `u_i` with weights `a_i` form a null family of rank
  `d` and degree `h`.

## References

* M. F. Atiyah, R. Bott, *A Lefschetz fixed point formula for elliptic complexes. II.
  Applications*, Ann. of Math. 88 (1968), 451–491.

## Attribution

Adapted from `New.Variety.IsNullFamily` in `grh-lean` (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/Lib/Cohomology/Etale/Basic.lean`. Here the points are taken along any ring homomorphism,
in any universe, and the weights are any function.
-/

public section

open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace TauCeti

variable {R k : Type u} [CommRing R] [Field k] {f : R →+* k}
  {W Z : Over (Spec (CommRingCat.of R))} {I : Type*}

variable (f) in
/-- The maps `u_i : W ⟶ Z` of schemes over `R`, with weights `a_i ∈ k`, form a **null family** of
rank `d` and degree `h` along `f : R → k` if the following holds for every `c : W ⟶ Z`. Suppose
that polynomials `P_{i,y}` are given such that at every coincidence, that is, for `a_i ≠ 0` and
`y ∈ W(k)` with `c(y) = u_i(y)`, `P_{i,y}` is a tangent polynomial of rank `d` of `(c, u_i)` at `y`
with `P_{i,y}(1) ≠ 0`. Then there are finitely many coincidences, and the sum over them of
`a_i [X^h]P_{i,y} / P_{i,y}(1)` is `0`. -/
def IsNullFamily (u : I → (W ⟶ Z)) (a : I → k) (d h : ℕ) : Prop :=
  ∀ (c : W ⟶ Z) (P : I × (f.pointsAlong.obj W).obj (.of k k) → k[X]),
    (∀ s, a s.1 ≠ 0 → (f.pointsAlong.map c).app _ s.2 = (f.pointsAlong.map (u s.1)).app _ s.2 →
      FunctorOfPoints.IsTangentPoly d (f.pointsAlong.map c) (f.pointsAlong.map (u s.1)) s.2 (P s) ∧
        (P s).eval 1 ≠ 0) →
    {s : I × (f.pointsAlong.obj W).obj (.of k k) | a s.1 ≠ 0 ∧
      (f.pointsAlong.map c).app _ s.2 = (f.pointsAlong.map (u s.1)).app _ s.2}.Finite ∧
    ∑ᶠ s ∈ {s : I × (f.pointsAlong.obj W).obj (.of k k) | a s.1 ≠ 0 ∧
      (f.pointsAlong.map c).app _ s.2 = (f.pointsAlong.map (u s.1)).app _ s.2},
        a s.1 * (P s).coeff h / (P s).eval 1 = 0

/-- Unfolding `TauCeti.IsNullFamily`. -/
theorem isNullFamily_iff {u : I → (W ⟶ Z)} {a : I → k} {d h : ℕ} :
    IsNullFamily f u a d h ↔
      ∀ (c : W ⟶ Z) (P : I × (f.pointsAlong.obj W).obj (.of k k) → k[X]),
        (∀ s, a s.1 ≠ 0 →
          (f.pointsAlong.map c).app _ s.2 = (f.pointsAlong.map (u s.1)).app _ s.2 →
            FunctorOfPoints.IsTangentPoly d (f.pointsAlong.map c) (f.pointsAlong.map (u s.1)) s.2
              (P s) ∧ (P s).eval 1 ≠ 0) →
        {s : I × (f.pointsAlong.obj W).obj (.of k k) | a s.1 ≠ 0 ∧
          (f.pointsAlong.map c).app _ s.2 = (f.pointsAlong.map (u s.1)).app _ s.2}.Finite ∧
        ∑ᶠ s ∈ {s : I × (f.pointsAlong.obj W).obj (.of k k) | a s.1 ≠ 0 ∧
          (f.pointsAlong.map c).app _ s.2 = (f.pointsAlong.map (u s.1)).app _ s.2},
            a s.1 * (P s).coeff h / (P s).eval 1 = 0 :=
  Iff.rfl

end TauCeti
