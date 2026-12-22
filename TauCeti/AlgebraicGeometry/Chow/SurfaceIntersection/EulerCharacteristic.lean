/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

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

The definition truncates the Euler characteristic below degree `3`. On a proper integral scheme of
dimension at most two with factorial local rings, the difference between the truncations below
`n ≥ 3` and below `3` is the same for all line-bundle classes: the classes of prime divisors
generate the Picard group, and the twist by a prime divisor `D` changes the cohomology only through
that of a line bundle on `D`, which vanishes in degrees at least two. Hence every truncation below
`n ≥ 3` computes the intersection number as a second mixed difference.

## Main declarations

* `Chow.eulerCharBelow_mul`: `χ(ab) = χ(a) + χ(b) - χ(1) + a · b`.
* `Chow.eulerCharLinearForm`: the additive map `a ↦ χ(a) - χ(a⁻¹)` on the Picard group.
* `Chow.two_mul_eulerCharBelow`: `2χ(a) = 2χ(1) + a · a + λ(a)`.
* `Chow.two_mul_eulerCharBelow_zpow_mul_zpow` and `Chow.two_mul_eulerCharBelow_zpow`: the
  numerical polynomials `(m, n) ↦ χ(aᵐbⁿ)` and `n ↦ χ(aⁿ)`.
* `Chow.tendsto_eulerCharBelow_pow_atTop` and
  `Chow.tendsto_finrank_cohomology_zero_add_finrank_cohomology_two`: if `a · a > 0` then `χ(aⁿ)`
  and `dim H⁰(X, Lⁿ) + dim H²(X, Lⁿ)` tend to infinity.
* `Chow.eulerCharBelow_sub_eulerCharBelow_three_eq` and
  `Chow.classIntersectionNumber_eq_of_three_le`: on a proper surface, the truncations below
  `n ≥ 3` differ from the one below `3` by a constant, and compute the intersection number.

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

section Projective

variable [X.IsProjectiveOver k] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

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
  rw [two_mul_eulerCharBelow k hdim]
  simp only [ofMul_mul, ofMul_zpow, map_add, map_zsmul, smul_eq_mul,
    classIntersectionNumber_mul_left k hdim, classIntersectionNumber_mul_right k hdim,
    classIntersectionNumber_zpow_left k hdim, classIntersectionNumber_zpow_right k hdim,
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
  let c := LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3
  let l := eulerCharLinearForm k hdim (Additive.ofMul a)
  have hNat : Tendsto (fun n : ℕ ↦ (n : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLinear : Tendsto (fun n : ℕ ↦ (n : ℤ) * classIntersectionNumber k X a a + l)
      atTop atTop := tendsto_atTop_add_const_right _ l (hNat.atTop_mul_const' ha)
  refine Tendsto.atTop_of_const_mul₀ (c := (2 : ℤ)) two_pos ?_
  refine (tendsto_atTop_add_const_left _ (2 * c) (hNat.atTop_mul_atTop₀ hLinear)).congr ?_
  intro n
  rw [← zpow_natCast, two_mul_eulerCharBelow_zpow k hdim]
  dsimp only [c, l]
  ring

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

end Projective

section Truncation

/-- On a proper integral scheme of dimension at most one, the Euler characteristics of a line-bundle
class truncated below `n ≥ 2` all agree. -/
private lemma eulerCharBelow_eq_two [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) (a : LineBundleClass X) {n : ℕ} (hn : 2 ≤ n) :
    LineBundleClass.eulerCharBelow k a n = LineBundleClass.eulerCharBelow k a 2 := by
  have := Scheme.isProjectiveOver_of_topologicalKrullDim_le_one (k := k) hX
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hlt : topologicalKrullDim X < (n : ℕ) :=
      hX.trans_lt (by exact_mod_cast (show 1 < n by omega))
    have := Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k L.obj hlt
    rw [LineBundleClass.eulerCharBelow_mk] at ih ⊢
    rw [Scheme.Modules.eulerCharBelow_succ, Module.finrank_zero_of_subsingleton, Nat.cast_zero,
      mul_zero, add_zero, ih]

variable [IsProper (X ↘ Spec (.of k))]

/-- The classes `c` for which twisting by `c` does not change the difference between the Euler
characteristics truncated below `n` and below `3`. -/
private def truncationInvariantClasses (n : ℕ) : Subgroup (LineBundleClass X) where
  carrier := {c | ∀ a : LineBundleClass X,
    LineBundleClass.eulerCharBelow k (a * c) n - LineBundleClass.eulerCharBelow k (a * c) 3 =
      LineBundleClass.eulerCharBelow k a n - LineBundleClass.eulerCharBelow k a 3}
  one_mem' := by simp
  mul_mem' {c d} hc hd a := by rw [← mul_assoc, hd, hc]
  inv_mem' {c} hc a := by simpa using (hc (a * c⁻¹)).symm

/-- The ideal sheaf of an integral effective Cartier divisor `D` of dimension at most one is a
truncation-invariant class, because the restriction of a line bundle to `D` has no cohomology in
degrees at least two. -/
private lemma mk_toInvertibleSheaf_mem_truncationInvariantClasses {n : ℕ} (hn : 3 ≤ n)
    {I : X.IdealSheafData} [IsIntegral I.subscheme] (hI : I.IsEffectiveCartier)
    (hdim : topologicalKrullDim I.subscheme ≤ 1) :
    LineBundleClass.mk hI.toInvertibleSheaf ∈ truncationInvariantClasses k n := by
  intro a
  have := Scheme.isProjectiveOver_of_topologicalKrullDim_le_one (k := k) hdim
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₁ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k (n := m)
    (hdim.trans_lt (by exact_mod_cast (show 1 < m by omega))) a
  have h₂ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k (n := 2)
    (hdim.trans_lt (by decide)) a
  rw [eulerCharBelow_eq_two k hdim _ (show 2 ≤ m by omega)] at h₁
  linarith

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **The truncation error of the Euler characteristic is constant.** On a proper integral scheme of
dimension at most two with factorial local rings, the difference between the Euler characteristics
truncated below `n ≥ 3` and below `3` is the same for every line-bundle class. -/
theorem eulerCharBelow_sub_eulerCharBelow_three_eq (hdim : topologicalKrullDim X ≤ 2) {n : ℕ}
    (hn : 3 ≤ n) (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a n - LineBundleClass.eulerCharBelow k a 3 =
      LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) n -
        LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  suffices h : a ∈ truncationInvariantClasses k n by simpa using h 1
  obtain ⟨D, hD⟩ := Scheme.CartierDivisor.weilToLineBundleClassHom_surjective
    (X := X) (Additive.ofMul a)
  suffices h : (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul ∈
      truncationInvariantClasses k n by simpa only [hD, toMul_ofMul] using h
  clear hD
  induction D using Finsupp.induction_linear with
  | zero => simpa only [map_zero, toMul_zero] using one_mem _
  | add D E hD hE => simpa only [map_add, toMul_add] using mul_mem hD hE
  | single η m =>
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_single, toMul_zsmul, toMul_ofMul]
    exact zpow_mem (inv_mem (mk_toInvertibleSheaf_mem_truncationInvariantClasses k hn _
      (topologicalKrullDim_subscheme_vanishingIdeal_le_one hdim η))) m

/-- **Intersection numbers from longer truncations.** On a proper integral scheme of dimension at
most two with factorial local rings, the surface intersection number is the second mixed difference
of the Euler characteristics truncated below any `n ≥ 3`. -/
theorem classIntersectionNumber_eq_of_three_le (hdim : topologicalKrullDim X ≤ 2) {n : ℕ}
    (hn : 3 ≤ n) (a b : LineBundleClass X) :
    classIntersectionNumber k X a b =
      LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) n -
        LineBundleClass.eulerCharBelow k a⁻¹ n - LineBundleClass.eulerCharBelow k b⁻¹ n +
        LineBundleClass.eulerCharBelow k (a⁻¹ * b⁻¹) n := by
  rw [classIntersectionNumber_eq]
  linarith [eulerCharBelow_sub_eulerCharBelow_three_eq k hdim hn a⁻¹,
    eulerCharBelow_sub_eulerCharBelow_three_eq k hdim hn b⁻¹,
    eulerCharBelow_sub_eulerCharBelow_three_eq k hdim hn (a⁻¹ * b⁻¹)]

end Truncation

end TauCeti.AlgebraicGeometry.Chow
