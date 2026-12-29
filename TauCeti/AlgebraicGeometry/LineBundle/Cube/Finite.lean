/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Pullback
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Finite.GroupScheme
import TauCeti.Data.Int.MulPred

/-!
# Integer multiplication is finite on a proper group scheme with an ample class of trivial cube

Let `G` be a group object of `Over S` and `c` a line-bundle class on `G` with trivial cube class.
For every integer `n`, pullback along the `n`-th power map `[n] = 𝟙 G ^ n` is
`c ^ (n(n+1)/2) · (ι^* c) ^ (n(n-1)/2) · (1^* c) ^ (1 - n²)`, where `ι` is the inversion of `G` and
`1 : G ⟶ G` the constant map through the unit section. The first two exponents are nonnegative
and their sum is `n²`, which is positive for `n ≠ 0`. As inversion is an isomorphism, `ι^* c` is
ample when `c` is, so `[n]^* c` is ample for an ample `c` trivial along the unit section and
`n ≠ 0`. For the same reason the symmetric class `c · ι^* c` is ample when `c` is.

If the structure morphism of `G` is proper, every morphism of `S`-schemes from `G` to itself is
proper, and a proper morphism along which some class pulls back to an ample class is finite
(`AlgebraicGeometry.Scheme.Hom.isFinite_of_isAmple_pullback`). Since `[n]` fixes the constant map
`1`, the factor `(1^* c) ^ (1 - n²)` is cancelled by pulling back `c · (1^* c) ^ (n² - 1)` instead
of `c` (`CategoryTheory.Over.Hom.isFinite_of_pullback_eq_mul_pullback_one_zpow`),
so `[n]` is finite for every `n ≠ 0` without any condition along the unit section. This
includes the characteristic of the base: on an abelian variety over a field of characteristic `p`,
multiplication by `p` acts as zero on the tangent space, and its finiteness comes from the ample
class rather than from the differential.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.mul_pullback_inv_left`: `c · ι^* c` is ample
  for an ample `c`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_zpow_id_left_of_cubeClass_eq_one`: the
  formula for `[n]^* c`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback_zpow_id_left`: `[n]^* c` is ample
  for an ample `c` with trivial cube class, trivial along the unit section, and `n ≠ 0`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isFinite_zpow_id_left_of_isAmple`: on a proper group
  scheme carrying an ample class with trivial cube class, `[n]` is finite for every `n ≠ 0`.

## References

* [Stacks Project, Tag 0BFG](https://stacks.math.columbia.edu/tag/0BFG): multiplication by a
  nonzero integer on an abelian variety is finite because it pulls back an ample symmetric line
  bundle `L` to `L^{n²}`.
* D. Mumford, *Abelian Varieties*, §6, Corollary 3 and Application 2 (p. 59 and p. 62 in the
  second edition).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {c : LineBundleClass G.left}

/-- For a class with trivial cube class, pullback along the `n`-th power map `[n] = 𝟙 G ^ n` is
`c ^ (n(n+1)/2) · (ι^* c) ^ (n(n-1)/2) · (1^* c) ^ (1 - n²)`, where `ι` is the inversion and
`1 : G ⟶ G` is the constant map through the unit section. -/
lemma pullback_zpow_id_left_of_cubeClass_eq_one (hc : cubeClass c = 1) (n : ℤ) :
    pullback (𝟙 G ^ n).left c =
      c ^ (n * (n + 1) / 2) * pullback ι[G].left c ^ (n * (n - 1) / 2) *
        pullback (1 : G ⟶ G).left c ^ (1 - n ^ 2) := by
  rw [pullback_zpow_of_cubeClass_eq_one hc (𝟙 G) n, pullback_inv_point, Over.id_left, pullback_id,
    pullback_id]

/-- **The symmetrisation of an ample class is ample.** For an ample class `a`, the class
`a · ι^* a`, which is symmetric (`LineBundleClass.pullback_inv_left_mul_pullback_inv_left`), is
ample, because the inversion `ι` is an isomorphism. -/
theorem IsAmple.mul_pullback_inv_left {a : LineBundleClass G.left} (ha : a.IsAmple) :
    (a * LineBundleClass.pullback ι[G].left a).IsAmple := by
  have : IsIso ι[G].left := inferInstanceAs (IsIso ((Over.forget S).map ι[G]))
  exact ha.mul ((isAmple_pullback_iff_of_isIso _ a).2 ha)

/-- For `n ≠ 0`, the class `c ^ (n(n+1)/2) · (ι^* c) ^ (n(n-1)/2)` is ample when `c` is: both
exponents are nonnegative with sum `n²`, and `ι^* c` is ample because `ι` is an isomorphism. -/
private lemma isAmple_pow_mul_pullback_inv_pow (hample : c.IsAmple) {n : ℤ} (hn : n ≠ 0) :
    (c ^ (n * (n + 1) / 2) * pullback ι[G].left c ^ (n * (n - 1) / 2)).IsAmple := by
  have : IsIso ι[G].left := inferInstanceAs (IsIso ((Over.forget S).map ι[G]))
  have hinv : (pullback ι[G].left c).IsAmple := (isAmple_pullback_iff_of_isIso _ c).mpr hample
  have ha : 0 ≤ n * (n + 1) / 2 := Int.ediv_nonneg
    (by simpa [mul_comm] using Int.zero_le_mul_sub_one (n + 1)) zero_le_two
  have hb : 0 ≤ n * (n - 1) / 2 := Int.ediv_nonneg (Int.zero_le_mul_sub_one n) zero_le_two
  have hsum : 0 < (n * (n + 1) / 2).toNat + (n * (n - 1) / 2).toNat := by
    have := Int.mul_add_one_ediv_two_add_mul_sub_one_ediv_two n
    have : 0 < n ^ 2 := by positivity
    omega
  rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb, zpow_natCast, zpow_natCast]
  exact hample.pow_mul_pow hinv hsum

/-- **Integer multiplication pulls back an ample class to an ample class.** If `c` is ample, has
trivial cube class and is trivial along the unit section, then `[n]^* c` is ample for every
`n ≠ 0`. -/
theorem IsAmple.pullback_zpow_id_left (hample : c.IsAmple) (hc : cubeClass c = 1)
    (hunit : LineBundleClass.pullback η[G].left c = 1) {n : ℤ} (hn : n ≠ 0) :
    (LineBundleClass.pullback (𝟙 G ^ n).left c).IsAmple := by
  rw [pullback_zpow_id_left_of_cubeClass_eq_one hc, pullback_one_point hunit, one_zpow,
    _root_.mul_one]
  exact isAmple_pow_mul_pullback_inv_pow hample hn

/-- **Integer multiplication is finite on a proper group scheme with an ample class of trivial
cube.** If the structure morphism of `G` is proper and `G` carries an ample class with trivial
cube class, then the `n`-th power map `[n] = 𝟙 G ^ n` is finite for every `n ≠ 0`. -/
theorem isFinite_zpow_id_left_of_isAmple [IsProper G.hom] (hample : c.IsAmple)
    (hc : cubeClass c = 1) {n : ℤ} (hn : n ≠ 0) : IsFinite (𝟙 G ^ n).left :=
  (𝟙 G ^ n).isFinite_of_pullback_eq_mul_pullback_one_zpow
    (isAmple_pow_mul_pullback_inv_pow hample hn) (pullback_zpow_id_left_of_cubeClass_eq_one hc n)

end TauCeti.AlgebraicGeometry.LineBundleClass
