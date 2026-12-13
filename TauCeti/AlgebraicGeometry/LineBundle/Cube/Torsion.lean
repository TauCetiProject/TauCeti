/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Point
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Pullback
import TauCeti.Data.Int.MulPred

/-!
# Restrictions of cube-trivial classes to torsion

Let `G` be a group object of `Over S`, for instance a group scheme over `S`, and let `c` be a
line-bundle class on `G` with trivial cube class whose pullback along the unit section is
trivial, as for a line bundle rigidified along the zero section of an abelian scheme. This file
proves power identities for the pullbacks of `c` along `n`-torsion points, for every integer `n`:
if a `T`-point `x` satisfies `xⁿ = 1`, then `m = x^*c` satisfies `m ^ (2 n²) = 1`, and
`m ^ (n²) = 1` if `c` is symmetric (`[−1]^*c = c`), and `m ^ n = 1` if `c` is antisymmetric
(`[−1]^*c = c⁻¹`). Applied to the inclusion of the scheme-theoretic `n`-torsion `G[n]`, the fibre
product of `[n] = 𝟙 ^ n` with the unit section, they give the same identities for the restriction
of `c` to `G[n]`. For `n ≠ 0` this says that the restriction is torsion and bounds its order; for
`n = 0` the identities are trivial and give no torsion conclusion, since `G[0] = G`. They apply to
every torsion multisection, connected and non-reduced ones included.

The proof evaluates the integer pullback formula of `LineBundle.Cube.Pullback` at `x` and at
`x⁻¹`. Writing `m′ = (x⁻¹)^*c`, it gives `m ^ (n (n + 1) / 2) · m′ ^ (n (n − 1) / 2) = 1` and the
same identity with `m` and `m′` exchanged. Their product and quotient give `(m m′) ^ (n²) = 1` and
`(m / m′) ^ n = 1`, hence `m ^ (2 n²) = 1`. This argument uses no division by two in the Picard
group, and it yields the general exponent `2 n²`.

The bounds concern classes in the Picard group of `G[n]` (or of `T`). When `G[n]` is finite over a
field, as for an abelian variety and `n ≠ 0`, it is the spectrum of a semilocal ring, its Picard
group is trivial and the bounds say nothing. Over other bases `G[n]` can have nontrivial Picard
group, even when that of `S` is trivial: for `G = μ_p` over `Spec ℤ`, `G[p] = G` is the spectrum
of `ℤ[t]/(tᵖ − 1)`, whose Picard group maps onto the class group of `ℤ[ζ_p]`, nontrivial for
`p = 23`.

The normalization along the unit section cannot be dropped: the pullback of a class `d` on `S` has
trivial cube class and restricts to `G[1] = S` as `d`, which need not be torsion.

## Main results

* `LineBundleClass.pullback_zpow_two_mul_sq_eq_one_of_zpow_eq_one`: `m ^ (2 n²) = 1`.
* `LineBundleClass.pullback_zpow_sq_eq_one_of_zpow_eq_one_of_symmetric`: `m ^ (n²) = 1` for
  symmetric classes.
* `LineBundleClass.pullback_zpow_eq_one_of_zpow_eq_one_of_antisymmetric`: `m ^ n = 1` for
  antisymmetric classes.
* `LineBundleClass.pullback_pullback_fst_zpow_two_mul_sq_eq_one` and its symmetric and
  antisymmetric versions: the same bounds for the restriction of `c` to the scheme-theoretic
  `n`-torsion `G[n]`, applied to the universal torsion point `TauCeti.GroupScheme.torsionPoint`.

## References

* X. Xie and X. Yuan, *Partial heights, entire curves, and the geometric Bombieri–Lang
  conjecture*, Lemma 4.1(2) and its proof.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {G T : Over S} [GrpObj G] {c : LineBundleClass G.left}

section Point

/-- A class with trivial cube, trivial along the unit section, pulls back along an `n`-torsion
point to a class whose `2 n²`-th power is trivial. -/
theorem pullback_zpow_two_mul_sq_eq_one_of_zpow_eq_one (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) {x : T ⟶ G} {n : ℤ} (hx : x ^ n = 1) :
    pullback x.left c ^ (2 * n ^ 2) = 1 := by
  set m := pullback x.left c
  set m' := pullback (x⁻¹).left c
  -- The integer pullback formula at `x` and at the inverse point `x⁻¹`, also `n`-torsion.
  have h₁ : m ^ (n * (n + 1) / 2) * m' ^ (n * (n - 1) / 2) = 1 := by
    rw [← pullback_zpow_of_cubeClass_eq_one_of_unit_eq_one hc hunit, hx, pullback_one_point hunit]
  have h₂ : m' ^ (n * (n + 1) / 2) * m ^ (n * (n - 1) / 2) = 1 := by
    have hx' : x⁻¹ ^ n = 1 := by rw [inv_zpow, hx, inv_one]
    simpa only [inv_inv, hx', pullback_one_point hunit] using
      (pullback_zpow_of_cubeClass_eq_one_of_unit_eq_one hc hunit x⁻¹ n).symm
  -- The product of the two identities kills `(m m′) ^ (n²)`, their quotient `(m / m′) ^ n`.
  have hsum : (m * m') ^ (n ^ 2) = 1 := by
    calc
      (m * m') ^ (n ^ 2) = (m ^ (n * (n + 1) / 2) * m' ^ (n * (n - 1) / 2)) *
          (m' ^ (n * (n + 1) / 2) * m ^ (n * (n - 1) / 2)) := by
        rw [← Int.mul_add_one_ediv_two_add_mul_sub_one_ediv_two n, mul_zpow, zpow_add, zpow_add]
        ac_rfl
      _ = 1 := by rw [h₁, h₂, _root_.one_mul]
  have hdiff : (m / m') ^ n = 1 := by
    calc
      (m / m') ^ n = (m ^ (n * (n + 1) / 2) * m' ^ (n * (n - 1) / 2)) /
          (m' ^ (n * (n + 1) / 2) * m ^ (n * (n - 1) / 2)) := by
        rw [Int.mul_add_one_ediv_two_eq, zpow_add, zpow_add, div_zpow]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div]
        abel
      _ = 1 := by rw [h₁, h₂, div_one]
  calc
    m ^ (2 * n ^ 2) = (m * m' * (m / m')) ^ (n ^ 2) := by
      rw [zpow_mul, zpow_two, mul_mul_div_cancel]
    _ = 1 := by rw [mul_zpow, hsum, _root_.one_mul, sq, zpow_mul, hdiff, one_zpow]

/-- A symmetric class with trivial cube, trivial along the unit section, pulls back along an
`n`-torsion point to a class whose `n²`-th power is trivial. -/
theorem pullback_zpow_sq_eq_one_of_zpow_eq_one_of_symmetric (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) (hsym : pullback ι[G].left c = c) {x : T ⟶ G} {n : ℤ}
    (hx : x ^ n = 1) :
    pullback x.left c ^ (n ^ 2) = 1 := by
  rw [← pullback_zpow_of_cubeClass_eq_one_of_symmetric hc hunit hsym, hx,
    pullback_one_point hunit]

/-- An antisymmetric class with trivial cube, trivial along the unit section, pulls back along an
`n`-torsion point to a class whose `n`-th power is trivial. -/
theorem pullback_zpow_eq_one_of_zpow_eq_one_of_antisymmetric (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) (hanti : pullback ι[G].left c = c⁻¹) {x : T ⟶ G}
    {n : ℤ} (hx : x ^ n = 1) :
    pullback x.left c ^ n = 1 := by
  rw [← pullback_zpow_of_cubeClass_eq_one_of_antisymmetric hc hunit hanti, hx,
    pullback_one_point hunit]

end Point

section Kernel

/-- A class with trivial cube, trivial along the unit section, restricts to the scheme-theoretic
`n`-torsion `G[n]` as a class whose `2 n²`-th power is trivial. -/
theorem pullback_pullback_fst_zpow_two_mul_sq_eq_one (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) (n : ℤ) :
    pullback (Limits.pullback.fst ((𝟙 G ^ n).left) η[G].left) c ^ (2 * n ^ 2) = 1 := by
  rw [← GroupScheme.torsionPoint_left]
  exact pullback_zpow_two_mul_sq_eq_one_of_zpow_eq_one hc hunit (GroupScheme.torsionPoint_zpow G n)

/-- A symmetric class with trivial cube, trivial along the unit section, restricts to the
scheme-theoretic `n`-torsion `G[n]` as a class whose `n²`-th power is trivial. -/
theorem pullback_pullback_fst_zpow_sq_eq_one_of_symmetric (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) (hsym : pullback ι[G].left c = c) (n : ℤ) :
    pullback (Limits.pullback.fst ((𝟙 G ^ n).left) η[G].left) c ^ (n ^ 2) = 1 := by
  rw [← GroupScheme.torsionPoint_left]
  exact pullback_zpow_sq_eq_one_of_zpow_eq_one_of_symmetric hc hunit hsym
    (GroupScheme.torsionPoint_zpow G n)

/-- An antisymmetric class with trivial cube, trivial along the unit section, restricts to the
scheme-theoretic `n`-torsion `G[n]` as a class whose `n`-th power is trivial. -/
theorem pullback_pullback_fst_zpow_eq_one_of_antisymmetric (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) (hanti : pullback ι[G].left c = c⁻¹) (n : ℤ) :
    pullback (Limits.pullback.fst ((𝟙 G ^ n).left) η[G].left) c ^ n = 1 := by
  rw [← GroupScheme.torsionPoint_left]
  exact pullback_zpow_eq_one_of_zpow_eq_one_of_antisymmetric hc hunit hanti
    (GroupScheme.torsionPoint_zpow G n)

end Kernel

end TauCeti.AlgebraicGeometry.LineBundleClass
