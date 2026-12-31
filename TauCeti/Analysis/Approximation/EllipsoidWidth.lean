/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.KolmogorovWidth
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Ellipsoid

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection

/-!
# Kolmogorov widths of ellipsoids in a Hilbert space

Let `b` be a Hilbert basis of a real Hilbert space `V`, and write `xᵢ` for the coordinates of
`x : V`. If the semi-axes `aᵢ` are positive and nonincreasing, the Kolmogorov `n`-width of the
ellipsoid `∑ᵢ (xᵢ / aᵢ)² ≤ 1` (`HilbertBasis.ellipsoid`) is the semi-axis `aₙ`: the span of the
first `n` basis vectors is at distance at most `aₙ` from every point of the ellipsoid, and no
subspace of rank at most `n` does better, because it is orthogonal to some vector of norm `aₙ` in
the span of the first `n + 1` basis vectors, and the ellipsoid contains that vector.

Here `n` counts the indices strictly below the chosen index, starting at zero.
For `V = ℓ²(ℕ, ℝ)` and its standard basis `HilbertBasis.ofRepr (LinearIsometryEquiv.refl _ _)`,
the coordinates of `x` are its entries `x i`.

## Main results

* `HilbertBasis.kolmogorovWidth_ellipsoid`: the `n`-width of an ellipsoid with nonincreasing
  semi-axes `aᵢ > 0` is `aₙ`.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Springer, 1985, Chapter IV, Theorem 2.2, p. 65:
  the `n`-width of the image of the unit ball under a compact operator `T` between Hilbert spaces
  is the singular value `s_(n+1)(T)`, counted from `1`. The ellipsoid is this image for the
  operator with `T bᵢ = aᵢ bᵢ`, which is compact when `aᵢ → 0`. Theorem 2.5, p. 69, stated there
  without proof, replaces compactness by an orthogonal basis of eigenvectors of `T T*` whose
  eigenvalues are positive and satisfy `λ₁ ≥ … ≥ λ_(n+1) ≥ λ_k` for `k ≥ n + 1`; here they are
  the `aᵢ²`, which are positive and nonincreasing.
* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), (1.41), p. 11, for the definition of the Kolmogorov width.
-/

public section

open Metric Set

namespace HilbertBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Kolmogorov widths of ellipsoids.** If the semi-axes `aᵢ > 0` are nonincreasing, the
Kolmogorov width at the number of indices strictly below `i` is the semi-axis `a i`. -/
theorem kolmogorovWidth_ellipsoid {ι : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] (b : HilbertBasis ι ℝ V) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hanti : Antitone a) (i : ι) :
    TauCeti.kolmogorovWidth (b.ellipsoid a) (Iio i).ncard = a i := by
  refine le_antisymm ?_ ?_
  · -- Project onto the coordinates strictly before `i`.
    have : FiniteDimensional ℝ (Submodule.span ℝ (b '' Iio i)) :=
      .span_of_finite ℝ ((finite_Iio i).image b)
    refine (TauCeti.kolmogorovWidth_le (W := Submodule.span ℝ (b '' Iio i)) ?_).trans
      (Real.iSup_le (fun x ↦ ?_) (ha i).le)
    · rw [← Module.finrank_eq_rank, b.finrank_span_image]
    · refine b.infDist_span_image_le_of_mem_ellipsoid x.prop (ha i).le fun j hj ↦ ?_
      rw [abs_of_pos (ha j)]
      exact ⟨ha j, hanti (not_lt.1 hj)⟩
  · -- The sphere of radius `a i` in the span through index `i` lies in the ellipsoid.
    obtain ⟨C, hC⟩ := ((finite_Iic i).image a).bddAbove
    have hK := b.isBounded_ellipsoid (fun j ↦ (ha j).ne')
      ⟨C, forall_mem_range.2 fun j ↦ (abs_of_pos (ha j)).trans_le
        ((hanti (min_le_left j i)).trans (hC ⟨min j i, min_le_right j i, rfl⟩))⟩
    refine hK.le_kolmogorovWidth_of_forall_norm_eq (U := Submodule.span ℝ (b '' Iic i))
      ?_ fun x hxU hx ↦ ?_
    · apply Module.lt_rank_of_lt_finrank
      rw [b.finrank_span_image]
      exact ncard_lt_ncard Iio_ssubset_Iic_self (finite_Iic i)
    · refine b.mem_ellipsoid_of_norm_le fun j hj ↦ hx.le.trans ((hanti ?_).trans (le_abs_self _))
      by_contra hin
      rw [b.repr_apply_apply] at hj
      exact hj ((b.mem_span_image_iff (finite_Iic i)).1 hxU j hin)

end HilbertBasis
