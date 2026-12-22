/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.PurelyTranscendental
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.RingTheory.Localization.Integer

/-!
# The Cassels–Pfister theorem

Let `Q` be a quadratic form on `ι → K` over a field `K`, with `ι` finite. The Cassels–Pfister
theorem (Elman--Karpenko--Merkurjev, Theorem 17.3) says that a polynomial `h ∈ K[t]` which is a
value of `Q` over the rational function field `K(t)` is already a value of `Q` on a vector of
polynomials. Scalar extension is the coordinate extension `QuadraticForm.extendScalars`, which keeps
the mixed terms of `Q`, so the theorem holds in every characteristic, and `Q` may be degenerate or
isotropic.

For anisotropic `Q` there is also a constrained form (Elman--Karpenko--Merkurjev,
Proposition 17.9): if `v` has `Q(v) ∈ K[t]` and polar pairing `b_Q(s, v) ∈ K[t]` with a fixed
vector `s` with coordinates in `K`, then a polynomial vector `w` has the same value and the same
pairing with `s`.

## Implementation notes

Clearing denominators, a value `h` over `K(t)` gives a polynomial vector `u` with
`Q(u) = f² h` for some nonzero `f ∈ K[t]`. For anisotropic `Q`, divide `u = f w + r` with every
coordinate of `r` of degree less than that of `f`. If `r = 0` then `Q(w) = h`. Otherwise `Q(r)`
is nonzero, because `Q` stays anisotropic over `K[t]`, and `Q(r) = f g` with `g ≠ 0` of smaller
degree than `f`. Reflecting `u / f` in `r` gives the vector
`u' = (Q(w) - h) u + (2 f h - b_Q(u, w)) w` with `Q(u') = g² h`, and induction on the degree of
the denominator applies. The pairing with a constant vector `s` is carried along: `b_Q(s, r)` is
divisible by `f` and of smaller degree, hence zero.

For isotropic `Q`, take a nonzero vector `e` with `Q(e) = 0`. Either `e` is outside the kernel of
the polar form, and then `Q` contains a hyperbolic pair and represents every element of every
`K`-algebra, or `e` lies in the radical of `Q` and has a nonzero coordinate `e k`. In the second
case `Q(x) = Q(x - (x k / e k) e)`, so over every `K`-algebra `Q` has the same values as its
restriction to the coordinate hyperplane `x k = 0`, and induction on the dimension applies.

## Main results

* `QuadraticForm.represents_extendScalars_of_apply_eq_zero_of_polarBilin_ne_zero`: a form with an
  isotropic vector outside its polar kernel represents every element of every commutative
  `K`-algebra.
* `QuadraticForm.exists_extendScalars_polynomial_eq_and_polar_eq_of_eq_sq_mul`: the descent for
  anisotropic `Q`, with a fixed polar pairing.
* `QuadraticForm.exists_extendScalars_polynomial_eq_of_eq_sq_mul`: if `f² h` is a value of `Q` over
  `K[t]` with `f ≠ 0`, then so is `h`, for every `Q`.
* `QuadraticForm.exists_extendScalars_polynomial_eq_and_polar_eq`: the constrained
  Cassels–Pfister theorem for anisotropic `Q`, over any model of `K(t)`.
* `QuadraticForm.exists_extendScalars_polynomial_eq_of_isFractionRing`,
  `QuadraticForm.exists_extendScalars_polynomial_eq`: **the Cassels–Pfister theorem**, over any
  model of `K(t)` and over `RatFunc K`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Theorem 17.3 and Proposition 17.9.
-/

public section

open QuadraticMap Polynomial

open scoped Polynomial

namespace QuadraticForm

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A quadratic form with an isotropic vector `x` outside the kernel of its polar form represents
every element of every commutative `K`-algebra after extension of scalars: if `b_Q(x, y) = 1`, then
`Q((c - Q(y)) x + y) = c`. -/
theorem represents_extendScalars_of_apply_eq_zero_of_polarBilin_ne_zero
    {Q : QuadraticForm K (ι → K)} {x : ι → K} (hx : Q x = 0) (hpx : polarBilin Q x ≠ 0)
    (L : Type*) [CommRing L] [Algebra K L] (c : L) : (extendScalars L Q).Represents c := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp hpx
  rw [LinearMap.zero_apply, polarBilin_apply_apply] at hz
  set y := (polar Q x z)⁻¹ • z
  have hxy : polar Q x y = 1 := by rw [polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hz]
  set a := c - algebraMap K L (Q y)
  refine (represents_iff _ _).mpr
    (Set.mem_range.mpr ⟨a • (algebraMap K L ∘ x) + algebraMap K L ∘ y, ?_⟩)
  rw [QuadraticMap.map_add (extendScalars L Q), QuadraticMap.map_smul, polar_smul_left,
    extendScalars_apply_algebraMap_comp, extendScalars_apply_algebraMap_comp,
    polar_extendScalars_algebraMap_comp, hx, hxy, map_zero, map_one, smul_zero, smul_eq_mul,
    mul_one, zero_add, add_sub_cancel]

/-- A bilinear form with constant coefficients, evaluated at polynomial vectors of degrees at most
`D₁` and `D₂`, has degree at most `D₁ + D₂`. -/
private theorem natDegree_toBilin'_map_le (M : Matrix ι ι K) {x y : ι → K[X]} {D₁ D₂ : ℕ}
    (hx : ∀ i, (x i).natDegree ≤ D₁) (hy : ∀ i, (y i).natDegree ≤ D₂) :
    (Matrix.toBilin' (M.map (algebraMap K K[X])) x y).natDegree ≤ D₁ + D₂ := by
  rw [Matrix.toBilin'_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) (hy j))
  rw [Matrix.map_apply, algebraMap_eq, natDegree_C, add_zero]
  exact hx i

/-- The value of the extension of `Q` at a polynomial vector of degree at most `D` has degree at
most `2 D`. -/
private theorem natDegree_extendScalars_le (Q : QuadraticForm K (ι → K)) {r : ι → K[X]} {D : ℕ}
    (hr : ∀ i, (r i).natDegree ≤ D) : (extendScalars K[X] Q r).natDegree ≤ 2 * D := by
  obtain ⟨B, rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  rw [extendScalars_toQuadraticMap, LinearMap.BilinMap.toQuadraticMap_apply, two_mul]
  exact natDegree_toBilin'_map_le _ hr hr

/-- The polar pairing of a constant vector with a polynomial vector of degree at most `D` has
degree at most `D`. -/
private theorem natDegree_polar_extendScalars_le (Q : QuadraticForm K (ι → K)) (s : ι → K)
    {r : ι → K[X]} {D : ℕ} (hr : ∀ i, (r i).natDegree ≤ D) :
    (polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s) r).natDegree ≤ D := by
  have hs (i : ι) : ((algebraMap K K[X] ∘ s) i).natDegree ≤ 0 := by
    rw [Function.comp_apply, algebraMap_eq, natDegree_C]
  obtain ⟨B, rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  rw [extendScalars_toQuadraticMap, LinearMap.BilinMap.polar_toQuadraticMap]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · simpa only [zero_add] using natDegree_toBilin'_map_le _ hs hr
  · simpa only [add_zero] using natDegree_toBilin'_map_le _ hr hs

/-- One step of the Cassels–Pfister descent for anisotropic `Q`: if `Q(u) = f² h` and
`b_Q(s, u) = f k` with `f ≠ 0`, then either `u / f` is already a polynomial vector with value `h`
and pairing `k`, or the reflection of `u / f` in the remainder of `u` modulo `f`, scaled by some
`g ≠ 0` of smaller degree than `f`, is a polynomial vector `u'` with `Q(u') = g² h` and
`b_Q(s, u') = g k`. -/
private theorem exists_eq_or_exists_natDegree_lt {Q : QuadraticForm K (ι → K)}
    (hQ : Q.Anisotropic) (s : ι → K) {f h k : K[X]} (hf : f ≠ 0) {u : ι → K[X]}
    (hu : extendScalars K[X] Q u = f ^ 2 * h)
    (hus : polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s) u = f * k) :
    (∃ w : ι → K[X], extendScalars K[X] Q w = h ∧
      polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s) w = k) ∨
    ∃ g : K[X], g ≠ 0 ∧ g.natDegree < f.natDegree ∧ ∃ u' : ι → K[X],
      extendScalars K[X] Q u' = g ^ 2 * h ∧
      polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s) u' = g * k := by
  set P := extendScalars K[X] Q
  set S := algebraMap K K[X] ∘ s
  -- divide `u = f w + r` coordinatewise, with remainder `r`
  set w : ι → K[X] := fun i ↦ u i / f
  set r : ι → K[X] := fun i ↦ u i % f
  have hr_eq : r = u - f • w := funext fun i ↦ by
    simp [r, w, ← EuclideanDomain.mod_eq_sub_mul_div]
  by_cases hr : r = 0
  · -- `u = f w`, so `w` itself works
    have hu_eq : u = f • w := by rw [← sub_eq_zero, ← hr_eq, hr]
    refine .inl ⟨w, mul_left_cancel₀ (pow_ne_zero 2 hf) ?_, mul_left_cancel₀ hf ?_⟩
    · rw [← hu, hu_eq, QuadraticMap.map_smul, smul_eq_mul, pow_two]
    · rw [← hus, hu_eq, polar_smul_right, smul_eq_mul]
  -- otherwise `f` is not constant and every coordinate of `r` has smaller degree than `f`
  have hdeg : f.natDegree ≠ 0 := by
    intro h0
    refine hr (funext fun i ↦ EuclideanDomain.mod_eq_zero.mpr ?_)
    exact (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hf, h0]; rfl)).dvd
  have hr_deg (i : ι) : (r i).natDegree ≤ f.natDegree - 1 :=
    Nat.le_sub_one_of_lt (natDegree_mod_lt _ hdeg)
  -- `Q(r) = f g`, with `g ≠ 0` (as `Q` stays anisotropic over `K[t]`) of smaller degree than `f`
  set B := polar P u w
  set g := f * h - B + f * P w
  have hPr : P r = f * g := by
    rw [hr_eq, sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add P, QuadraticMap.map_smul,
      polar_smul_right, hu, smul_eq_mul, smul_eq_mul]
    ring
  have hg : g ≠ 0 := fun hg0 ↦ hr (anisotropic_extendScalars_polynomial_iff.mpr hQ r
    (by rw [hPr, hg0, mul_zero]))
  have hg_deg : g.natDegree < f.natDegree := by
    have h1 := natDegree_extendScalars_le Q hr_deg
    rw [hPr, natDegree_mul hf hg] at h1
    omega
  -- the pairing of `s` with `r` is divisible by `f` and of smaller degree, hence zero
  have hSw : polar P S w = k := by
    have h1 : polar P S r = f * (k - polar P S w) := by
      rw [hr_eq, polar_sub_right, polar_smul_right, hus, smul_eq_mul]
      ring
    by_contra hne
    have h2 := natDegree_polar_extendScalars_le Q s hr_deg
    rw [h1, natDegree_mul hf (sub_ne_zero.mpr (Ne.symm hne))] at h2
    omega
  -- the reflection of `u / f` in `r`, scaled by `g`, has value `g² h` and pairing `g k`
  refine .inr ⟨g, hg, hg_deg, (P w - h) • u + (2 * f * h - B) • w, ?_, ?_⟩
  · rw [QuadraticMap.map_add P, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
      polar_smul_right, hu, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  · rw [polar_add_right, polar_smul_right, polar_smul_right, hus, hSw, smul_eq_mul, smul_eq_mul]
    ring

/-- **The Cassels–Pfister descent with a fixed polar pairing** (Elman--Karpenko--Merkurjev,
Theorem 17.3 and Proposition 17.9): let `Q` be anisotropic, `s` a vector with coordinates in `K`
and `f ≠ 0`. If a polynomial vector `u` has `Q(u) = f² h` and `b_Q(s, u) = f k`, then some
polynomial vector `w` has `Q(w) = h` and `b_Q(s, w) = k`. -/
theorem exists_extendScalars_polynomial_eq_and_polar_eq_of_eq_sq_mul
    {Q : QuadraticForm K (ι → K)} (hQ : Q.Anisotropic) (s : ι → K) {f h k : K[X]} (hf : f ≠ 0)
    {u : ι → K[X]} (hu : extendScalars K[X] Q u = f ^ 2 * h)
    (hus : polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s) u = f * k) :
    ∃ w : ι → K[X], extendScalars K[X] Q w = h ∧
      polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s) w = k := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f u with
  | _ n ih =>
  obtain hw | ⟨g, hg, hg_deg, u', hu', hus'⟩ := exists_eq_or_exists_natDegree_lt hQ s hf hu hus
  · exact hw
  · exact ih _ (hn ▸ hg_deg) hg hu' hus' rfl

/-- Restricting `Q` to a coordinate hyperplane `x k = 0` along a vector `e` of the radical of `Q`
with `e k ≠ 0` does not change the values of any extension of `Q`. -/
private theorem extendScalars_apply_eq_comp_extendByZero {Q : QuadraticForm K (ι → K)}
    {e : ι → K} (he : e ∈ Q.radical) {k : ι} (hk : e k ≠ 0) (L : Type*) [CommRing L]
    [Algebra K L] (x : ι → L) :
    extendScalars L Q x =
      extendScalars L (Q.comp (Function.ExtendByZero.linearMap K K (Subtype.val (p := (· ≠ k)))))
        ((x - (x k * algebraMap K L (e k)⁻¹) • (algebraMap K L ∘ e)) ∘ Subtype.val) := by
  set x' := x - (x k * algebraMap K L (e k)⁻¹) • (algebraMap K L ∘ e)
  have hx' : x' k = 0 := by
    simp [x', mul_assoc, ← map_mul, inv_mul_cancel₀ hk]
  have hext : Function.ExtendByZero.linearMap L L (Subtype.val (p := (· ≠ k))) (x' ∘ Subtype.val) =
      x' := by
    funext j
    rw [Function.ExtendByZero.linearMap_apply]
    by_cases hj : j = k
    · subst hj
      rw [hx', Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ a.property ha]
      rfl
    · exact Subtype.val_injective.extend_apply (g := x' ∘ Subtype.val) _ ⟨j, hj⟩
  have hx'_eq : x' = -(x k * algebraMap K L (e k)⁻¹) • (algebraMap K L ∘ e) + x := by
    rw [neg_smul, neg_add_eq_sub]
  rw [extendScalars_comp_extendByZero, QuadraticMap.comp_apply, hext, hx'_eq]
  exact ((mem_radical_iff'.mp (Submodule.smul_mem _ _
    (algebraMap_comp_mem_radical_extendScalars L he))).2 x).symm

/-- **The Cassels–Pfister theorem over the polynomial ring** (Elman--Karpenko--Merkurjev,
Theorem 17.3), for an arbitrary quadratic form `Q` over a field, in every characteristic: if `f² h`
is a value of `Q` on a polynomial vector, with `f ≠ 0`, then so is `h`. -/
theorem exists_extendScalars_polynomial_eq_of_eq_sq_mul (Q : QuadraticForm K (ι → K))
    {f h : K[X]} (hf : f ≠ 0) {u : ι → K[X]} (hu : extendScalars K[X] Q u = f ^ 2 * h) :
    ∃ w : ι → K[X], extendScalars K[X] Q w = h := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
  by_cases hQ : Q.Anisotropic
  · obtain ⟨w, hw, -⟩ := exists_extendScalars_polynomial_eq_and_polar_eq_of_eq_sq_mul hQ 0 hf
      (k := 0) hu (by simp [Pi.comp_zero])
    exact ⟨w, hw⟩
  -- a nonzero isotropic vector `e`; it is either outside the polar kernel or in the radical
  obtain ⟨e, he0, he⟩ := (not_anisotropic_iff_exists Q).mp hQ
  by_cases hpe : polarBilin Q e ≠ 0
  · exact Set.mem_range.mp ((represents_iff _ _).mp
      (represents_extendScalars_of_apply_eq_zero_of_polarBilin_ne_zero he hpe K[X] h))
  have hrad : e ∈ Q.radical := ⟨he, not_not.mp hpe⟩
  -- a nonzero coordinate `e k` of `e`
  obtain ⟨k, hk⟩ := Function.ne_iff.mp he0
  rw [Pi.zero_apply] at hk
  set Q' := Q.comp (Function.ExtendByZero.linearMap K K (Subtype.val (p := (· ≠ k))))
  obtain ⟨w', hw'⟩ := ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ k)) (not_not.mpr rfl)) Q'
    (u := (u - (u k * algebraMap K K[X] (e k)⁻¹) • (algebraMap K K[X] ∘ e)) ∘ Subtype.val)
    (by rw [← extendScalars_apply_eq_comp_extendByZero hrad hk, hu]) rfl
  refine ⟨Function.ExtendByZero.linearMap K[X] K[X] Subtype.val w', ?_⟩
  rw [← QuadraticMap.comp_apply, ← extendScalars_comp_extendByZero, hw']

/-- Clearing denominators: a value of `Q` over a fraction field `L` of `K[t]` at `v`, with polar
pairing `b_Q(s, v)`, is `f⁻²` times a value at a polynomial vector `u` with pairing `f b_Q(s, v)`,
for some nonzero `f`. -/
private theorem exists_extendScalars_polynomial_eq_sq_mul (Q : QuadraticForm K (ι → K)) (s : ι → K)
    (L : Type*) [CommRing L] [Algebra K L] [Algebra K[X] L] [IsScalarTower K K[X] L]
    [IsFractionRing K[X] L] (v : ι → L) :
    ∃ f : K[X], f ≠ 0 ∧ ∃ u : ι → K[X],
      algebraMap K[X] L (extendScalars K[X] Q u) = algebraMap K[X] L f ^ 2 * extendScalars L Q v ∧
      algebraMap K[X] L (polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s) u) =
        algebraMap K[X] L f * polar (extendScalars L Q) (algebraMap K L ∘ s) v := by
  obtain ⟨⟨f, hf⟩, hfv⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) v
  choose u hu using hfv
  have hu' : algebraMap K[X] L ∘ u = f • v := funext hu
  let φ := IsScalarTower.toAlgHom K K[X] L
  have hs : φ ∘ (algebraMap K K[X] ∘ s) = algebraMap K L ∘ s :=
    funext fun i ↦ (IsScalarTower.algebraMap_apply K K[X] L (s i)).symm
  refine ⟨f, nonZeroDivisors.ne_zero hf, u, ?_, ?_⟩
  · rw [← IsScalarTower.coe_toAlgHom' K K[X] L, map_extendScalars, IsScalarTower.coe_toAlgHom',
      hu', ← algebraMap_smul L f v, QuadraticMap.map_smul, smul_eq_mul, pow_two]
  · rw [← IsScalarTower.coe_toAlgHom' K K[X] L, map_polar_extendScalars, hs,
      IsScalarTower.coe_toAlgHom', hu', ← algebraMap_smul L f v, polar_smul_right, smul_eq_mul]

/-- **The constrained Cassels–Pfister theorem** (Elman--Karpenko--Merkurjev, Proposition 17.9):
let `Q` be anisotropic, `s` a vector with coordinates in `K`, and `L` a fraction field of `K[t]`,
such as `RatFunc K`. If `v` over `L` has a polynomial value `Q(v) = h` and a polynomial polar
pairing `b_Q(s, v) = k`, then some polynomial vector `w` has `Q(w) = h` and `b_Q(s, w) = k`. -/
theorem exists_extendScalars_polynomial_eq_and_polar_eq {Q : QuadraticForm K (ι → K)}
    (hQ : Q.Anisotropic) (s : ι → K) (L : Type*) [CommRing L] [Algebra K L] [Algebra K[X] L]
    [IsScalarTower K K[X] L] [IsFractionRing K[X] L] {h k : K[X]} {v : ι → L}
    (hv : extendScalars L Q v = algebraMap K[X] L h)
    (hvs : polar (extendScalars L Q) (algebraMap K L ∘ s) v = algebraMap K[X] L k) :
    ∃ w : ι → K[X], extendScalars K[X] Q w = h ∧
      polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s) w = k := by
  obtain ⟨f, hf, u, hu, hus⟩ := exists_extendScalars_polynomial_eq_sq_mul Q s L v
  have hinj := IsFractionRing.injective K[X] L
  refine exists_extendScalars_polynomial_eq_and_polar_eq_of_eq_sq_mul hQ s hf (u := u)
    (hinj ?_) (hinj ?_)
  · rw [hu, hv, map_mul, map_pow]
  · rw [hus, hvs, map_mul]

/-- **The Cassels–Pfister theorem** (Elman--Karpenko--Merkurjev, Theorem 17.3), for an arbitrary
quadratic form `Q` over a field, in every characteristic: a polynomial `h` that is a value of `Q`
over a fraction field `L` of `K[t]` is a value of `Q` on a polynomial vector. -/
theorem exists_extendScalars_polynomial_eq_of_isFractionRing (Q : QuadraticForm K (ι → K))
    (L : Type*) [CommRing L] [Algebra K L] [Algebra K[X] L] [IsScalarTower K K[X] L]
    [IsFractionRing K[X] L] {h : K[X]}
    (hv : ∃ v : ι → L, extendScalars L Q v = algebraMap K[X] L h) :
    ∃ w : ι → K[X], extendScalars K[X] Q w = h := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨f, hf, u, hu, -⟩ := exists_extendScalars_polynomial_eq_sq_mul Q 0 L v
  refine exists_extendScalars_polynomial_eq_of_eq_sq_mul Q hf (u := u)
    (IsFractionRing.injective K[X] L ?_)
  rw [hu, hv, map_mul, map_pow]

/-- **The Cassels–Pfister theorem** (Elman--Karpenko--Merkurjev, Theorem 17.3), for an arbitrary
quadratic form `Q` over a field, in every characteristic: a polynomial `h` that is a value of `Q`
over the rational function field `K(t)` is a value of `Q` on a polynomial vector. -/
theorem exists_extendScalars_polynomial_eq (Q : QuadraticForm K (ι → K)) {h : K[X]}
    (hv : ∃ v : ι → RatFunc K, extendScalars (RatFunc K) Q v = algebraMap K[X] (RatFunc K) h) :
    ∃ w : ι → K[X], extendScalars K[X] Q w = h :=
  exists_extendScalars_polynomial_eq_of_isFractionRing Q (RatFunc K) hv

end QuadraticForm
