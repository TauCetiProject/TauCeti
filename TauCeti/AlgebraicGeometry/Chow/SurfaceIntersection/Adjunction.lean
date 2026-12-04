/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic

/-!
# The adjunction formula on a surface without the canonical class

Let `X` be an integral projective scheme of dimension at most two over a field `k`, with factorial
local rings, and let `C = V(I)` be an effective Cartier divisor on `X`, with class
`c = [𝒪_X(C)]` in the Picard group. The ideal sequence `0 → 𝒪_X(-C) → 𝒪_X → 𝒪_C → 0` gives
`χ(C, 𝒪_C) = χ(𝒪_X) - χ(c⁻¹)`, and the Euler characteristic of line bundles on `X` is the
numerical polynomial `2χ(a) = 2χ(1) + a · a + λ(a)` of `Chow.two_mul_eulerCharBelow`, with additive
linear part `λ(a) = χ(a) - χ(a⁻¹)` (`Chow.eulerCharLinearForm`). Together they give the
**adjunction formula without the canonical class**:

`2χ(C, 𝒪_C) = λ(c) - c · c`,

and, when the global functions on `C` are the constants, `2p_a(C) - 2 = c · c - λ(c)` for the
arithmetic genus `p_a(C) = dim_k H¹(C, 𝒪_C)`. The curve `C` may be singular, reducible or
nonreduced, and no smoothness of `X` is used.

On a smooth projective surface, surface Riemann–Roch identifies `λ(a)` with `-(a · K)` for the
canonical class `K`, and the formula becomes the adjunction formula `2p_a(C) - 2 = C · (C + K)`
(Hartshorne, *Algebraic Geometry*, V, Exercise 1.3). Conversely, for any class `κ` the adjunction
formula with `κ` in place of `K` holds exactly when `λ(c) = -(c · κ)`, the linear part of
Riemann–Roch for `c` (`Chow.two_mul_genus_sub_two_eq_classIntersectionNumber_mul_iff`).

## Main declarations

* `Chow.two_mul_eulerCharBelow_subscheme`: `2χ(C, 𝒪_C) = λ(c) - c · c`.
* `Chow.two_mul_genus_sub_two`: `2p_a(C) - 2 = c · c - λ(c)` when `dim_k H⁰(C, 𝒪_C) = 1`.
* `Chow.two_mul_genus_sub_two_eq_classIntersectionNumber_mul_iff`: the adjunction formula
  `2p_a(C) - 2 = c · (c κ)` for a class `κ` is equivalent to `λ(c) = -(c · κ)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 1.5 and Exercise 1.3.
* [The Stacks Project, Lemma 33.45.1, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM).
* The comparison of adjunction with Riemann–Roch for the class of the curve follows
  `two_mul_genus_sub_two_eq_intersection_iff_riemannRoch` in
  [QPainleve's adjunction file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Adjunction.lean)
  (Apache-2.0), which states it for the canonical bundle of a smooth surface.
-/

public section

open CategoryTheory AlgebraicGeometry
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section Surface

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  {I : X.IdealSheafData}

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **Adjunction without the canonical class.** Let `C = V(I)` be an effective Cartier divisor on
an integral projective scheme of dimension at most two over `k` with factorial local rings, and let
`c = [𝒪_X(C)]`. Then `2χ(C, 𝒪_C) = λ(c) - c · c`, where `λ(a) = χ(a) - χ(a⁻¹)` is the linear part
`Chow.eulerCharLinearForm` of the Euler characteristic. The divisor `C` need not be reduced or
irreducible. -/
theorem two_mul_eulerCharBelow_subscheme (hdim : topologicalKrullDim X ≤ 2)
    (hI : I.IsEffectiveCartier) :
    2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass I.subscheme) 2 =
      eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) -
        classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  set J := LineBundleClass.mk hI.toInvertibleSheaf
  have h := two_mul_eulerCharBelow k hdim J
  rw [hI.eulerCharBelow_one_subscheme k (n := 1) (by exact_mod_cast hdim),
    classIntersectionNumber_inv_inv k hdim,
    ofMul_inv, map_neg]
  linarith

/-- **Adjunction without the canonical class, genus form.** Let `C = V(I)` be an effective Cartier
divisor on an integral projective scheme of dimension at most two over `k` with factorial local
rings, whose global functions are the constants, `dim_k H⁰(C, 𝒪_C) = 1`. With `c = [𝒪_X(C)]`, the
arithmetic genus `p_a(C) = dim_k H¹(C, 𝒪_C)` satisfies `2p_a(C) - 2 = c · c - λ(c)`, where `λ` is
the linear part `Chow.eulerCharLinearForm` of the Euler characteristic. -/
theorem two_mul_genus_sub_two (hdim : topologicalKrullDim X ≤ 2) (hI : I.IsEffectiveCartier)
    (h0 : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) = 1) :
    2 * (I.subscheme.genus k : ℤ) - 2 =
      classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ -
        eulerCharLinearForm k hdim
          (Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) := by
  have h := two_mul_eulerCharBelow_subscheme k hdim hI
  rw [LineBundleClass.eulerCharBelow_one, Scheme.Modules.eulerCharBelow_two, h0,
    Nat.cast_one] at h
  rw [Scheme.genus_def]
  linarith

/-- **Adjunction is the linear part of Riemann–Roch for the curve.** Let `C = V(I)` be an
effective Cartier divisor with constant global functions on an integral projective scheme of
dimension at most two over `k` with factorial local rings, and `c = [𝒪_X(C)]`. For every class
`κ`, the adjunction formula `2p_a(C) - 2 = c · (c κ)` holds if and only if `λ(c) = -(c · κ)`, that
is if and only if `κ` satisfies the linear part of Riemann–Roch for `c`. On a smooth projective
surface, Riemann–Roch provides this for the canonical class `κ = K`. -/
theorem two_mul_genus_sub_two_eq_classIntersectionNumber_mul_iff (hdim : topologicalKrullDim X ≤ 2)
    (hI : I.IsEffectiveCartier)
    (h0 : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) = 1)
    (κ : LineBundleClass X) :
    2 * (I.subscheme.genus k : ℤ) - 2 =
        classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ * κ) ↔
      eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) =
        -classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ κ := by
  rw [two_mul_genus_sub_two k hdim hI h0, classIntersectionNumber_mul_right k hdim]
  constructor <;> intro h <;> linarith

end Surface

end TauCeti.AlgebraicGeometry.Chow
