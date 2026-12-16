/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
public import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram

/-!
# Line bundle classes with the parallelogram law

Let `G` be a group object of `Over S`, for instance a group scheme over `S`, and let `c` be a
class of line bundles on `G` satisfying the parallelogram law
`(x + y)^*c + (x − y)^*c + 2·0^*c = 2(x^*c + y^*c)` (written multiplicatively in the code, like the
Picard group). This file derives the identities that the parallelogram law imposes on pullbacks
along multiples of a point and, when `G` is commutative, on the pairing
`⟨x, y⟩_c = (x + y)^*c − x^*c − y^*c + 0^*c`.

* `LineBundleClass.ParallelogramLaw.pullback_inv_point`: `(−x)^*c = x^*c`;
* `LineBundleClass.ParallelogramLaw.pullback_zpow_point`:
  `(n x)^*c = n²·x^*c + (1 − n²)·0^*c` for `n ∈ ℤ`;
* `LineBundleClass.ParallelogramLaw.pairing_mul_mul_pairing_div`:
  `⟨x + y, z⟩_c + ⟨x − y, z⟩_c = 2⟨x, z⟩_c`;
* `LineBundleClass.ParallelogramLaw.pairing_pow_left` and
  `LineBundleClass.ParallelogramLaw.pairing_zpow_left`: `⟨n x, y⟩_c = n⟨x, y⟩_c` for `n ∈ ℕ` and
  `n ∈ ℤ`;
* `LineBundleClass.ParallelogramLaw.pullback_zpow_point_of_unit_eq_one`,
  `LineBundleClass.ParallelogramLaw.pullback_pow_point_of_unit_eq_one` and
  `LineBundleClass.ParallelogramLaw.pullback_pow_id_of_unit_eq_one`: when `c` is trivial along the
  unit section, so that `0^*c` is trivial, `(n x)^*c = n²·x^*c`, and in particular `[m]^*c = m²c`
  for the multiplication `[m]` by `m ∈ ℕ` on `G`;
* `LineBundleClass.ParallelogramLaw.pullback_pow_id_of_subsingleton`: `[m]^*c = m²c` over a base
  `S` with trivial Picard group. This covers the spectrum of a local ring through the instance
  `LineBundleClass.subsingleton_spec_of_isLocalRing`.

The parallelogram law for `c` says that the normalised pullback `x ↦ x^*c − 0^*c`, a function from
the `T`-points of `G` to `Pic(T)`, satisfies the parallelogram law; its polarisation is the
pairing. The identities above are then the general facts on such functions in
`TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram`, none of which needs `2` to be invertible or
`Pic(T)` to be free of `2`-torsion.

The parallelogram law holds for symmetric classes on abelian schemes by the theorem of the cube;
assuming it instead, the identities above hold for every group object, commutative for those
about the pairing.

## References

* D. Mumford, *Abelian varieties*, Section 6, where the same identities are derived from the
  theorem of the cube to compute `[n]^*L` for a line bundle `L` on an abelian variety.
* The statements follow the folder `grh-compact` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`Lib/Shimura/ThetaGroup/SectionLifts.lean`:
  `Pic.ParallelogramLaw.pairing_add_add_pairing_sub`, `Pic.ParallelogramLaw.pairing_nsmul_left`,
  `pull_nsmul_eq_sq_smul`).
-/

public section

open CategoryTheory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace AlgebraicGeometry

namespace LineBundleClass

namespace ParallelogramLaw

universe u

section Group

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S} [GrpObj G] {c : LineBundleClass G.left}

/-- The normalised pullback `x ↦ x^*c − 1^*c` on the `T`-points of `G`, as a function between the
additive groups of `T`-points and of classes on `T`; the parallelogram law for `c` is the
parallelogram law for this function. -/
private noncomputable def normPullback (c : LineBundleClass G.left) (T : Over S) :
    Additive (T ⟶ G) → Additive (LineBundleClass T.left) :=
  fun x ↦ Additive.ofMul (pullback (Additive.toMul x).left c / pullback (1 : T ⟶ G).left c)

private lemma normPullback_ofMul (c : LineBundleClass G.left) {T : Over S} (x : T ⟶ G) :
    normPullback c T (Additive.ofMul x) =
      Additive.ofMul (pullback x.left c / pullback (1 : T ⟶ G).left c) :=
  (rfl)

private lemma normPullback_zero (c : LineBundleClass G.left) (T : Over S) :
    normPullback c T 0 = 0 := by
  rw [← ofMul_one, normPullback_ofMul, div_self', ofMul_one]

private lemma normPullback_parallelogram (hc : ParallelogramLaw c) (T : Over S)
    (x y : Additive (T ⟶ G)) :
    normPullback c T (x + y) + normPullback c T (x - y) =
      2 • normPullback c T x + 2 • normPullback c T y := by
  induction x using Additive.rec with | _ x
  induction y using Additive.rec with | _ y
  have h := congrArg Additive.ofMul ((parallelogramLaw_iff c).1 hc T x y)
  rw [← ofMul_mul, ← ofMul_div, normPullback_ofMul, normPullback_ofMul, normPullback_ofMul,
    normPullback_ofMul]
  simp only [ofMul_mul, ofMul_div, ofMul_pow] at h ⊢
  linear_combination (norm := module) h

-- The `@[simp]` lemmas of this section fire under `simp [hc]`, which discharges their side
-- condition `ParallelogramLaw c`.
/-- A class satisfying the parallelogram law is symmetric: `(x⁻¹)^*c = x^*c`, additively
`(−x)^*c = x^*c`. -/
@[simp]
lemma pullback_inv_point (hc : ParallelogramLaw c) {T : Over S} (x : T ⟶ G) :
    pullback (x⁻¹).left c = pullback x.left c := by
  have h := QuadraticMap.map_neg_of_parallelogram (normPullback_parallelogram hc T)
    (Additive.ofMul x)
  rw [← ofMul_inv, normPullback_ofMul, normPullback_ofMul] at h
  exact div_left_injective (Additive.ofMul.injective h)

/-- Pullback along an integer power of a point: `(xⁿ)^*c = (x^*c)^{n²} · (1^*c)^{1 − n²}`,
additively `(n x)^*c = n²·x^*c + (1 − n²)·0^*c`. -/
lemma pullback_zpow_point (hc : ParallelogramLaw c) {T : Over S} (x : T ⟶ G) (n : ℤ) :
    pullback (x ^ n).left c =
      pullback x.left c ^ (n ^ 2) * pullback (1 : T ⟶ G).left c ^ (1 - n ^ 2) := by
  have h := QuadraticMap.map_zsmul_of_parallelogram (normPullback_zero c T)
    (normPullback_parallelogram hc T) n (Additive.ofMul x)
  rw [← ofMul_zpow, normPullback_ofMul, normPullback_ofMul] at h
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_zpow] at h ⊢
  linear_combination (norm := module) h

variable [IsCommMonObj G]

/-- The polarisation of the normalised pullback is the pairing. -/
private lemma polar_normPullback (c : LineBundleClass G.left) {T : Over S} (x y : T ⟶ G) :
    _root_.QuadraticMap.polar (normPullback c T) (Additive.ofMul x) (Additive.ofMul y) =
      Additive.ofMul (pairing c x y) := by
  rw [_root_.QuadraticMap.polar, ← ofMul_mul, normPullback_ofMul, normPullback_ofMul,
    normPullback_ofMul, pairing_def]
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

/-- The parallelogram law for the pairing in its first argument:
`⟨x y, z⟩_c · ⟨x / y, z⟩_c = ⟨x, z⟩_c²`, additively `⟨x + y, z⟩_c + ⟨x − y, z⟩_c = 2⟨x, z⟩_c`. -/
lemma pairing_mul_mul_pairing_div (hc : ParallelogramLaw c) {T : Over S} (x y z : T ⟶ G) :
    pairing c (x * y) z * pairing c (x / y) z = pairing c x z ^ 2 := by
  have h := QuadraticMap.polar_add_add_polar_sub_of_parallelogram
    (normPullback_parallelogram hc T) (Additive.ofMul x) (Additive.ofMul y) (Additive.ofMul z)
  rw [← ofMul_mul, ← ofMul_div, polar_normPullback, polar_normPullback, polar_normPullback,
    ← ofMul_mul, ← ofMul_pow] at h
  exact Additive.ofMul.injective h

/-- The pairing is a power map in its first argument: `⟨xⁿ, y⟩_c = ⟨x, y⟩_cⁿ`, additively
`⟨n x, y⟩_c = n⟨x, y⟩_c`. -/
@[simp]
lemma pairing_pow_left (hc : ParallelogramLaw c) {T : Over S} (x y : T ⟶ G) (n : ℕ) :
    pairing c (x ^ n) y = pairing c x y ^ n := by
  have h := QuadraticMap.polar_nsmul_left_of_parallelogram (normPullback_parallelogram hc T)
    (normPullback_zero c T) n (Additive.ofMul x) (Additive.ofMul y)
  rw [← ofMul_pow, polar_normPullback, polar_normPullback, ← ofMul_pow] at h
  exact Additive.ofMul.injective h

/-- The pairing is an integer power map in its first argument: `⟨xⁿ, y⟩_c = ⟨x, y⟩_cⁿ`,
additively `⟨n x, y⟩_c = n⟨x, y⟩_c` for `n ∈ ℤ`. -/
@[simp]
lemma pairing_zpow_left (hc : ParallelogramLaw c) {T : Over S} (x y : T ⟶ G) (n : ℤ) :
    pairing c (x ^ n) y = pairing c x y ^ n := by
  have h := QuadraticMap.polar_zsmul_left_of_parallelogram (normPullback_parallelogram hc T)
    (normPullback_zero c T) n (Additive.ofMul x) (Additive.ofMul y)
  rw [← ofMul_zpow, polar_normPullback, polar_normPullback, ← ofMul_zpow] at h
  exact Additive.ofMul.injective h

end Group

section UnitTrivial

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S} [GrpObj G] {c : LineBundleClass G.left}

/-- For a class trivial along the unit section, pullback along an integer power of a point is the
power with the squared exponent: `(xⁿ)^*c = (x^*c)^{n²}`, additively `(n x)^*c = n²·x^*c`. -/
lemma pullback_zpow_point_of_unit_eq_one (hc : ParallelogramLaw c)
    (hunit : pullback η[G].left c = 1) {T : Over S} (x : T ⟶ G) (n : ℤ) :
    pullback (x ^ n).left c = pullback x.left c ^ (n ^ 2) := by
  rw [hc.pullback_zpow_point, pullback_one_point hunit, one_zpow, _root_.mul_one]

/-- For a class trivial along the unit section, pullback along a natural power of a point is the
power with the squared exponent: `(xⁿ)^*c = (x^*c)^{n²}`, additively `(n x)^*c = n²·x^*c`. -/
lemma pullback_pow_point_of_unit_eq_one (hc : ParallelogramLaw c)
    (hunit : pullback η[G].left c = 1) {T : Over S} (x : T ⟶ G) (n : ℕ) :
    pullback (x ^ n).left c = pullback x.left c ^ (n ^ 2) := by
  have h := hc.pullback_zpow_point_of_unit_eq_one hunit x n
  rwa [zpow_natCast, ← Nat.cast_pow, zpow_natCast] at h

/-- For a class trivial along the unit section, pullback along the multiplication `[m]` by
`m ∈ ℕ` is the `m²`-th power: `[m]^*c = c^{m²}`, additively `[m]^*c = m²c`. Here `[m]` is the
`m`-th power of the tautological point `𝟙 G`, the identity morphism of `G` viewed as a `G`-point
of `G`. -/
lemma pullback_pow_id_of_unit_eq_one (hc : ParallelogramLaw c)
    (hunit : pullback η[G].left c = 1) (m : ℕ) :
    pullback (𝟙 G ^ m).left c = c ^ (m ^ 2) := by
  rw [hc.pullback_pow_point_of_unit_eq_one hunit, Over.id_left, pullback_id]

/-- Over a base with trivial Picard group, such as the spectrum of a local ring, pullback along the
multiplication `[m]` by `m ∈ ℕ` is the `m²`-th power: `[m]^*c = c^{m²}`, additively
`[m]^*c = m²c`. -/
lemma pullback_pow_id_of_subsingleton [Subsingleton (LineBundleClass S)]
    (hc : ParallelogramLaw c) (m : ℕ) : pullback (𝟙 G ^ m).left c = c ^ (m ^ 2) :=
  -- The class pulled back along the unit section lives on the base, whose Picard group is trivial.
  hc.pullback_pow_id_of_unit_eq_one (Subsingleton.elim (α := LineBundleClass S) _ _) m

end UnitTrivial

end ParallelogramLaw

end LineBundleClass

end AlgebraicGeometry

end TauCeti
