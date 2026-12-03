/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The Euler characteristic of line bundles on a surface is a numerical polynomial

Let `X` be an integral projective scheme of dimension at most two over a field `k`, with factorial
local rings, and write `χ(a) = Σ_{i<3} (-1)ⁱ dim_k Hⁱ(X, a)` for a line-bundle class `a`. The
surface intersection number is defined as the second mixed difference
`a · b = χ(1) - χ(a⁻¹) - χ(b⁻¹) + χ(a⁻¹b⁻¹)`; since it is bilinear, `χ` is a quadratic function on
the Picard group whose quadratic part is half the intersection form:

* `χ(ab) = χ(a) + χ(b) - χ(1) + a · b`, so that `a · b` is also the second mixed difference of
  `χ` taken in the positive direction;
* the linear part `λ(a) = χ(a) - χ(a⁻¹)` is additive, and `2χ(a) = 2χ(1) + a · a + λ(a)`;
* consequently `2χ(aᵐbⁿ) = 2χ(1) + m²(a · a) + 2mn(a · b) + n²(b · b) + mλ(a) + nλ(b)`, the
  numerical polynomial of total degree at most two of Stacks, Lemma 33.45.1 (0BEM), whose
  coefficient of `mn` is the intersection number.

On a smooth projective surface, surface Riemann–Roch identifies the linear part with
`λ(a) = -(a · K)` for the canonical class `K` (Hartshorne, *Algebraic Geometry*, V.1.6); the
statements here are the part of Riemann–Roch that does not involve `K`, and they hold without
smoothness. In particular, if `a · a > 0` then `χ(aⁿ)` grows quadratically, so
`dim H⁰(X, aⁿ) + dim H²(X, aⁿ) → ∞`; with Serre duality `H²(X, aⁿ) ≅ H⁰(X, K a⁻ⁿ)^∨` this is the
first step of the proof of the Hodge index theorem (Hartshorne, *Algebraic Geometry*, V.1.8).

## Main declarations

* `Chow.eulerCharBelow_mul`: `χ(ab) = χ(a) + χ(b) - χ(1) + a · b`.
* `Chow.eulerCharLinearForm`: the additive map `a ↦ χ(a) - χ(a⁻¹)` on the Picard group.
* `Chow.two_mul_eulerCharBelow`: `2χ(a) = 2χ(1) + a · a + λ(a)`.
* `Chow.two_mul_eulerCharBelow_zpow_mul_zpow` and `Chow.two_mul_eulerCharBelow_zpow`: the
  numerical polynomials `(m, n) ↦ χ(aᵐbⁿ)` and `n ↦ χ(aⁿ)`.
* `Chow.tendsto_eulerCharBelow_pow_atTop` and
  `Chow.tendsto_finrank_cohomology_zero_add_finrank_cohomology_two`: if `a · a > 0` then `χ(aⁿ)`
  and `dim H⁰(X, Lⁿ) + dim H²(X, Lⁿ)` tend to infinity.

## References

* [The Stacks Project, Lemma 33.45.1, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM) and
  [Definition 33.45.3, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP).
* R. Hartshorne, *Algebraic Geometry*, Chapter V, Theorem 1.6 and Corollary 1.8.
-/

public section

open AlgebraicGeometry CategoryTheory Filter
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **The intersection number is the second mixed difference of the Euler characteristic.**
`χ(ab) = χ(a) + χ(b) - χ(1) + a · b` for line-bundle classes `a`, `b` on a surface. -/
theorem eulerCharBelow_mul (hdim : topologicalKrullDim X ≤ 2) (a b : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k (a * b) 3 =
      LineBundleClass.eulerCharBelow k a 3 + LineBundleClass.eulerCharBelow k b 3 -
        LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        classIntersectionNumber k X a b := by
  have h := classIntersectionNumber_eq (k := k) a⁻¹ b⁻¹
  rw [classIntersectionNumber_inv_inv k hdim, inv_inv, inv_inv] at h
  linarith

/-- The Euler characteristics of a class and of its inverse add up to twice the Euler
characteristic of the structure sheaf plus the self-intersection:
`χ(a) + χ(a⁻¹) = 2χ(1) + a · a`. -/
theorem eulerCharBelow_add_eulerCharBelow_inv (hdim : topologicalKrullDim X ≤ 2)
    (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a 3 + LineBundleClass.eulerCharBelow k a⁻¹ 3 =
      2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        classIntersectionNumber k X a a := by
  have h := eulerCharBelow_mul k hdim a a⁻¹
  rw [mul_inv_cancel, classIntersectionNumber_inv_right k hdim] at h
  linarith

/-- **The linear part of the Euler characteristic** on a surface: the additive map
`λ(a) = χ(a) - χ(a⁻¹)` on the Picard group, for which `2χ(a) = 2χ(1) + a · a + λ(a)`
(`Chow.two_mul_eulerCharBelow`). On a smooth projective surface, Riemann–Roch identifies it with
`-(a · K)` for the canonical class `K`. -/
noncomputable def eulerCharLinearForm (hdim : topologicalKrullDim X ≤ 2) :
    Additive (LineBundleClass X) →+ ℤ where
  toFun a :=
    LineBundleClass.eulerCharBelow k a.toMul 3 - LineBundleClass.eulerCharBelow k a.toMul⁻¹ 3
  map_zero' := by simp
  map_add' a b := by
    simp only [toMul_add, mul_inv]
    rw [eulerCharBelow_mul k hdim, eulerCharBelow_mul k hdim,
      classIntersectionNumber_inv_inv k hdim]
    ring

/-- The linear part of the Euler characteristic of a class `a` is `χ(a) - χ(a⁻¹)`. -/
@[simp]
theorem eulerCharLinearForm_apply (hdim : topologicalKrullDim X ≤ 2)
    (a : Additive (LineBundleClass X)) :
    eulerCharLinearForm k hdim a =
      LineBundleClass.eulerCharBelow k a.toMul 3 - LineBundleClass.eulerCharBelow k a.toMul⁻¹ 3 :=
  (rfl)

/-- **Riemann–Roch without the canonical class.** On a surface, twice the Euler characteristic of
a line-bundle class is `2χ(a) = 2χ(1) + a · a + λ(a)`, with `λ` the additive linear part
`Chow.eulerCharLinearForm`. -/
theorem two_mul_eulerCharBelow (hdim : topologicalKrullDim X ≤ 2) (a : LineBundleClass X) :
    2 * LineBundleClass.eulerCharBelow k a 3 =
      2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        classIntersectionNumber k X a a + eulerCharLinearForm k hdim (Additive.ofMul a) := by
  rw [eulerCharLinearForm_apply, toMul_ofMul]
  linarith [eulerCharBelow_add_eulerCharBelow_inv k hdim a]

/-- **The Euler characteristic is a numerical polynomial of degree at most two** (Stacks,
Lemma 33.45.1 (0BEM)). For line-bundle classes `a`, `b` on a surface and integers `m`, `n`,
`2χ(aᵐbⁿ) = 2χ(1) + m²(a · a) + 2mn(a · b) + n²(b · b) + mλ(a) + nλ(b)`, with `λ` the linear part
`Chow.eulerCharLinearForm`. In particular the coefficient of `mn` in `χ(aᵐbⁿ)` is `a · b`. -/
theorem two_mul_eulerCharBelow_zpow_mul_zpow (hdim : topologicalKrullDim X ≤ 2)
    (a b : LineBundleClass X) (m n : ℤ) :
    2 * LineBundleClass.eulerCharBelow k (a ^ m * b ^ n) 3 =
      2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        m ^ 2 * classIntersectionNumber k X a a + 2 * m * n * classIntersectionNumber k X a b +
        n ^ 2 * classIntersectionNumber k X b b +
        m * eulerCharLinearForm k hdim (Additive.ofMul a) +
        n * eulerCharLinearForm k hdim (Additive.ofMul b) := by
  rw [two_mul_eulerCharBelow k hdim, ofMul_mul, ofMul_zpow, ofMul_zpow, map_add, map_zsmul,
    map_zsmul, smul_eq_mul, smul_eq_mul, classIntersectionNumber_mul_left k hdim,
    classIntersectionNumber_mul_right k hdim, classIntersectionNumber_mul_right k hdim]
  simp only [classIntersectionNumber_zpow_left k hdim, classIntersectionNumber_zpow_right k hdim,
    classIntersectionNumber_comm b a]
  ring

/-- **The Euler characteristic of powers of a line bundle on a surface.** For a line-bundle class
`a` and an integer `n`, `2χ(aⁿ) = 2χ(1) + n²(a · a) + nλ(a)`, with `λ` the linear part
`Chow.eulerCharLinearForm`. -/
theorem two_mul_eulerCharBelow_zpow (hdim : topologicalKrullDim X ≤ 2) (a : LineBundleClass X)
    (n : ℤ) :
    2 * LineBundleClass.eulerCharBelow k (a ^ n) 3 =
      2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 +
        n ^ 2 * classIntersectionNumber k X a a +
        n * eulerCharLinearForm k hdim (Additive.ofMul a) := by
  simpa using two_mul_eulerCharBelow_zpow_mul_zpow k hdim a 1 n 0

/-- If a line-bundle class on a surface has positive self-intersection, the Euler characteristic
of its powers tends to infinity: `χ(aⁿ)` grows like `n² (a · a) / 2`. -/
theorem tendsto_eulerCharBelow_pow_atTop (hdim : topologicalKrullDim X ≤ 2)
    {a : LineBundleClass X} (ha : 0 < classIntersectionNumber k X a a) :
    Tendsto (fun n : ℕ ↦ LineBundleClass.eulerCharBelow k (a ^ n) 3) atTop atTop := by
  set c := LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3
  set l := eulerCharLinearForm k hdim (Additive.ofMul a)
  set B := classIntersectionNumber k X a a
  refine tendsto_atTop_atTop.2 fun M ↦ ⟨(|l| + 2 * |M| + 2 * |c|).toNat + 1, fun n hn ↦ ?_⟩
  have h : 2 * LineBundleClass.eulerCharBelow k (a ^ n) 3 = 2 * c + n ^ 2 * B + n * l := by
    rw [← zpow_natCast, two_mul_eulerCharBelow_zpow k hdim a n]
  -- For `n ≥ |l| + 2|M| + 2|c| + 1`, `n² B + n l ≥ n (n - |l|) ≥ 2|M| + 2|c| + 1`.
  have hn' : |l| + 2 * |M| + 2 * |c| + 1 ≤ (n : ℤ) := by
    have := Int.self_le_toNat (|l| + 2 * |M| + 2 * |c|)
    omega
  have h₁ : (n : ℤ) ^ 2 ≤ n ^ 2 * B := le_mul_of_one_le_right (sq_nonneg _) ha
  have h₂ : -((n : ℤ) * |l|) ≤ n * l := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_abs_le l) (Int.natCast_nonneg n)
  have h₃ : 2 * |M| + 2 * |c| + 1 ≤ (n : ℤ) * (n - |l|) := by
    nlinarith [abs_nonneg l, abs_nonneg M, abs_nonneg c]
  linarith [le_abs_self M, neg_abs_le c]

/-- If a line bundle `L` on a surface has positive self-intersection, then
`dim H⁰(X, L^{⊗n}) + dim H²(X, L^{⊗n})` tends to infinity: it is at least the Euler
characteristic `χ(L^{⊗n})`, which grows like `n² (L · L) / 2`. With Serre duality
`H²(X, L^{⊗n}) ≅ H⁰(X, K ⊗ L^{⊗-n})^∨` this is the first step of the proof of the Hodge index
theorem (Hartshorne, *Algebraic Geometry*, V.1.8). -/
theorem tendsto_finrank_cohomology_zero_add_finrank_cohomology_two
    (hdim : topologicalKrullDim X ≤ 2) {L : InvertibleSheaf X}
    (hL : 0 < classIntersectionNumber k X (LineBundleClass.mk L) (LineBundleClass.mk L)) :
    Tendsto (fun n : ℕ ↦ finrank k (Cohomology (TauCeti.tensorPow L n).obj 0) +
      finrank k (Cohomology (TauCeti.tensorPow L n).obj 2)) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℤ)]
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_eulerCharBelow_pow_atTop k hdim hL)
  rw [← LineBundleClass.mk_tensorPow, LineBundleClass.eulerCharBelow_mk,
    Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_two]
  push_cast
  linarith

end TauCeti.AlgebraicGeometry.Chow
