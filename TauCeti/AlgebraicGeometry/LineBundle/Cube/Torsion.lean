/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Pullback
import TauCeti.Data.Int.MulPred

/-!
# Restrictions of cube-trivial classes to torsion

Let `G` be a group object of `Over S`, for instance a group scheme over `S`, and let `c` be a
line-bundle class on `G` with trivial cube class whose pullback along the unit section is
trivial, as for a line bundle rigidified along the zero section of an abelian scheme. This file
shows that `c` becomes torsion on the `n`-torsion of `G`: if a `T`-point `x` satisfies `xⁿ = 1`,
then `m = x^*c` satisfies `m ^ (2 n²) = 1`, and `m ^ (n²) = 1` if `c` is symmetric
(`[−1]^*c = c`), and `m ^ n = 1` if `c` is antisymmetric (`[−1]^*c = c⁻¹`). Applied to the
inclusion of the scheme-theoretic `n`-torsion `G[n]`, the fibre product of `[n] = 𝟙 ^ n` with the
unit section, this bounds the order of the restriction of `c` to `G[n]`. The statements hold for
every integer `n` (for `n = 0` they say nothing, since `G[0] = G`), and they apply to every torsion
multisection, connected and non-reduced ones included.

The proof evaluates the integer pullback formula of `LineBundle.Cube.Pullback` at `x` and at
`x⁻¹`. Writing `m′ = (x⁻¹)^*c`, it gives `m ^ (n (n + 1) / 2) · m′ ^ (n (n − 1) / 2) = 1` and the
same identity with `m` and `m′` exchanged. Their product and quotient give `(m m′) ^ (n²) = 1` and
`(m / m′) ^ n = 1`, hence `m ^ (2 n²) = 1`. No division by two in the Picard group is used, so the
general exponent is `2 n²` rather than `n²`.

When `G[n]` is finite over a field, as for an abelian variety and `n ≠ 0`, it is the spectrum of
a semilocal ring, its Picard group is trivial and the bounds say nothing. Their content is over
bases with nontrivial Picard group. There the normalization along the unit section is needed: the
pullback of a class `d` on `S` has trivial cube class and restricts to `G[1] = S` as `d`.

## Main results

* `LineBundleClass.pullback_zpow_mul_pullback_inv_zpow_of_zpow_eq_one`: the identity
  `m ^ (n (n + 1) / 2) · m′ ^ (n (n − 1) / 2) = (1^*c) ^ (n²)` for an `n`-torsion point.
* `LineBundleClass.pullback_zpow_two_mul_sq_eq_one_of_zpow_eq_one`: `m ^ (2 n²) = 1`.
* `LineBundleClass.pullback_zpow_sq_eq_one_of_zpow_eq_one_of_symmetric`: `m ^ (n²) = 1` for
  symmetric classes.
* `LineBundleClass.pullback_zpow_eq_one_of_zpow_eq_one_of_antisymmetric`: `m ^ n = 1` for
  antisymmetric classes.
* `LineBundleClass.pullback_pullback_fst_zpow_two_mul_sq_eq_one` and its symmetric and
  antisymmetric versions: the same bounds for the restriction of `c` to the scheme-theoretic
  `n`-torsion `G[n]`.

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

/-- For a class with trivial cube and an `n`-torsion `T`-point `x`, the pullbacks of the class
along `x` and `x⁻¹` satisfy
`(x^*c) ^ (n (n + 1) / 2) · ((x⁻¹)^*c) ^ (n (n − 1) / 2) = (1^*c) ^ (n²)`. -/
lemma pullback_zpow_mul_pullback_inv_zpow_of_zpow_eq_one (hc : cubeClass c = 1) {x : T ⟶ G}
    {n : ℤ} (hx : x ^ n = 1) :
    pullback x.left c ^ (n * (n + 1) / 2) * pullback (x⁻¹).left c ^ (n * (n - 1) / 2) =
      pullback (1 : T ⟶ G).left c ^ (n ^ 2) := by
  have h := pullback_zpow_of_cubeClass_eq_one hc x n
  rw [hx] at h
  -- `1^*c = A · (1^*c) ^ (1 - n²)` forces `A = (1^*c) ^ (n²)`.
  rw [eq_mul_inv_iff_mul_eq.mpr h.symm, ← zpow_neg, ← zpow_one_add]
  congr 1
  ring

/-- Normalized at the unit, the identity of
`LineBundleClass.pullback_zpow_mul_pullback_inv_zpow_of_zpow_eq_one` becomes
`(x^*c) ^ (n (n + 1) / 2) · ((x⁻¹)^*c) ^ (n (n − 1) / 2) = 1`. -/
lemma pullback_zpow_mul_pullback_inv_zpow_eq_one_of_zpow_eq_one (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) {x : T ⟶ G} {n : ℤ} (hx : x ^ n = 1) :
    pullback x.left c ^ (n * (n + 1) / 2) * pullback (x⁻¹).left c ^ (n * (n - 1) / 2) = 1 := by
  rw [pullback_zpow_mul_pullback_inv_zpow_of_zpow_eq_one hc hx, pullback_one_point hunit,
    one_zpow]

/-- A class with trivial cube, trivial along the unit section, pulls back along an `n`-torsion
point to a class whose `2 n²`-th power is trivial. -/
theorem pullback_zpow_two_mul_sq_eq_one_of_zpow_eq_one (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) {x : T ⟶ G} {n : ℤ} (hx : x ^ n = 1) :
    pullback x.left c ^ (2 * n ^ 2) = 1 := by
  set m := pullback x.left c
  set m' := pullback (x⁻¹).left c
  have h₁ : m ^ (n * (n + 1) / 2) * m' ^ (n * (n - 1) / 2) = 1 :=
    pullback_zpow_mul_pullback_inv_zpow_eq_one_of_zpow_eq_one hc hunit hx
  -- The inverse point is also `n`-torsion, and its inverse is `x`.
  have h₂ : m' ^ (n * (n + 1) / 2) * m ^ (n * (n - 1) / 2) = 1 := by
    have hx' : x⁻¹ ^ n = 1 := by rw [inv_zpow, hx, inv_one]
    simpa only [inv_inv] using
      pullback_zpow_mul_pullback_inv_zpow_eq_one_of_zpow_eq_one hc hunit hx'
  have hshift : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    simpa [mul_comm] using Int.add_mul_add_sub_one_ediv_two n 1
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
        rw [hshift, zpow_add, zpow_add, div_zpow]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div]
        abel
      _ = 1 := by rw [h₁, h₂, div_one]
  calc
    m ^ (2 * n ^ 2) = (m * m' * (m / m')) ^ (n ^ 2) := by
      rw [zpow_mul, zpow_two]
      congr 1
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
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

variable (G) in
/-- The inclusion of the scheme-theoretic `n`-torsion `G[n]`, the fibre product of `[n] = 𝟙 ^ n`
with the unit section, as a point of `G` over `S`. -/
private noncomputable def torsionPoint (n : ℤ) :
    Over.mk (Limits.pullback.snd ((𝟙 G ^ n).left) η[G].left) ⟶ G :=
  Over.homMk (Limits.pullback.fst _ _) <| by
    have h₁ := Over.w (𝟙 G ^ n)
    have h₂ := Over.w η[G]
    simp only [Over.tensorUnit_hom] at h₂
    simp only [Over.mk_hom]
    rw [← h₁, ← Category.assoc, Limits.pullback.condition, Category.assoc, h₂]
    exact Category.comp_id _

private lemma torsionPoint_zpow (n : ℤ) : torsionPoint G n ^ n = 1 := by
  rw [← Category.comp_id (torsionPoint G n), ← GrpObj.comp_zpow, Hom.one_def]
  apply Over.OverMorphism.ext
  simp only [torsionPoint, Over.comp_left, Over.homMk_left, Over.toUnit_left, Over.mk_hom]
  exact Limits.pullback.condition

/-- A class with trivial cube, trivial along the unit section, restricts to the scheme-theoretic
`n`-torsion `G[n]` as a class whose `2 n²`-th power is trivial. -/
theorem pullback_pullback_fst_zpow_two_mul_sq_eq_one (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) (n : ℤ) :
    pullback (Limits.pullback.fst ((𝟙 G ^ n).left) η[G].left) c ^ (2 * n ^ 2) = 1 :=
  pullback_zpow_two_mul_sq_eq_one_of_zpow_eq_one hc hunit (torsionPoint_zpow n)

/-- A symmetric class with trivial cube, trivial along the unit section, restricts to the
scheme-theoretic `n`-torsion `G[n]` as a class whose `n²`-th power is trivial. -/
theorem pullback_pullback_fst_zpow_sq_eq_one_of_symmetric (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) (hsym : pullback ι[G].left c = c) (n : ℤ) :
    pullback (Limits.pullback.fst ((𝟙 G ^ n).left) η[G].left) c ^ (n ^ 2) = 1 :=
  pullback_zpow_sq_eq_one_of_zpow_eq_one_of_symmetric hc hunit hsym (torsionPoint_zpow n)

/-- An antisymmetric class with trivial cube, trivial along the unit section, restricts to the
scheme-theoretic `n`-torsion `G[n]` as a class whose `n`-th power is trivial. -/
theorem pullback_pullback_fst_zpow_eq_one_of_antisymmetric (hc : cubeClass c = 1)
    (hunit : pullback η[G].left c = 1) (hanti : pullback ι[G].left c = c⁻¹) (n : ℤ) :
    pullback (Limits.pullback.fst ((𝟙 G ^ n).left) η[G].left) c ^ n = 1 :=
  pullback_zpow_eq_one_of_zpow_eq_one_of_antisymmetric hc hunit hanti (torsionPoint_zpow n)

end Kernel

end TauCeti.AlgebraicGeometry.LineBundleClass
