/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Images of `1 - T ^ q` and `1 - T` for an endomorphism conjugate to a power

Let `F` be an automorphism of a finite-dimensional vector space `V` over a division ring,
and let `T` be an endomorphism of `V` with `F * T = T ^ q * F` for a natural number `q`. This is the
relation `F T F⁻¹ = T ^ q` without the inverse. Then the images of `1 - T ^ q` and of `1 - T`
are equal. The map `F` carries the image of `1 - T` onto the image of `1 - T ^ q`, and the
inclusion holds because `1 - T ^ q` is `1 - T` times a geometric sum.

This is elementary linear algebra. It follows no construction from a paper.

## Main results

* `TauCeti.range_one_sub_pow_eq`: the images of `1 - T ^ q` and `1 - T` agree.
-/

public section

namespace TauCeti

/-- Let `F` be an automorphism of a finite-dimensional vector space `V` and let `T` satisfy
`F * T = T ^ q * F`. Then `1 - T ^ q` and `1 - T` have the same image. -/
theorem range_one_sub_pow_eq {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : V ≃ₗ[K] V) (T : Module.End K V) (q : ℕ)
    (h : (F : Module.End K V) * T = T ^ q * (F : Module.End K V)) :
    LinearMap.range (1 - T ^ q : Module.End K V) = LinearMap.range (1 - T : Module.End K V) := by
  -- `1 - T ^ q` is `(1 - T)` times a geometric sum, so its image lies in the image of `1 - T`.
  have hgeom : (1 - T) * ∑ i ∈ Finset.range q, T ^ i = 1 - T ^ q := mul_neg_geom_sum T q
  have hle : LinearMap.range (1 - T ^ q : Module.End K V) ≤
      LinearMap.range (1 - T : Module.End K V) := by
    rw [← hgeom, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  -- `F` conjugates `1 - T` to `1 - T ^ q`.
  have hconj : (F : Module.End K V) * (1 - T) = (1 - T ^ q) * (F : Module.End K V) := by
    rw [mul_sub, mul_one, h, sub_mul, one_mul]
  -- `F` is surjective, so the image of `(1 - T ^ q) * F` is the image of `1 - T ^ q`.
  have hFtop : LinearMap.range (F : Module.End K V) = ⊤ :=
    LinearMap.range_eq_top.2 F.surjective
  have hrange : LinearMap.range (1 - T ^ q : Module.End K V) =
      (LinearMap.range (1 - T : Module.End K V)).map (F : Module.End K V) := by
    calc LinearMap.range (1 - T ^ q : Module.End K V)
        = LinearMap.range ((1 - T ^ q) * (F : Module.End K V)) := by
          rw [Module.End.mul_eq_comp, LinearMap.range_comp_of_range_eq_top _ hFtop]
      _ = LinearMap.range ((F : Module.End K V) * (1 - T)) := by
          rw [hconj]
      _ = (LinearMap.range (1 - T : Module.End K V)).map (F : Module.End K V) := by
          rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  -- The map `F` preserves the dimension, so the two images have the same dimension.
  have hfin : Module.finrank K (LinearMap.range (1 - T ^ q : Module.End K V)) =
      Module.finrank K (LinearMap.range (1 - T : Module.End K V)) := by
    rw [hrange]
    exact LinearEquiv.finrank_map_eq F (LinearMap.range (1 - T : Module.End K V))
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

end TauCeti

end
