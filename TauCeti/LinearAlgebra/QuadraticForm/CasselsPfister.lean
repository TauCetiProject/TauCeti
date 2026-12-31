/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.PurelyTranscendental

/-!
# The Cassels–Pfister theorem

Let `Q` be a quadratic form on `ι → K` over a field `K`, with `ι` finite. The Cassels–Pfister
theorem (Elman--Karpenko--Merkurjev, Theorem 17.3) says that a polynomial `h ∈ K[t]` which is a
value of `Q` over the rational function field `K(t)` is already a value of `Q` on a vector of
polynomials. Scalar extension is the coordinate extension `QuadraticForm.extendScalars`, which keeps
the mixed terms of `Q`, so the theorem holds in every characteristic, and `Q` may be degenerate or
isotropic.

For anisotropic `Q` there is also a constrained form (Elman--Karpenko--Merkurjev,
Proposition 17.9): if `v` has `Q(v) ∈ K[t]` and polar pairings `b_Q(s_j, v) ∈ K[t]` with a fixed
family of vectors `s_j` with coordinates in `K`, then a polynomial vector `w` has the same value
and the same pairings with every `s_j`. The source states it for one vector `s`; the proof keeps
the pairing with every constant vector at once.

## Implementation notes

Clearing denominators, a value `h` over `K(t)` gives a polynomial vector `u` with
`Q(u) = f² h` for some nonzero `f ∈ K[t]`. For anisotropic `Q`, divide `u = f w + r` with every
coordinate of `r` of degree less than that of `f`. If `r = 0` then `Q(w) = h`. Otherwise `Q(r)`
is nonzero, because `Q` stays anisotropic over `K[t]`, and `Q(r) = f g` with `g ≠ 0` of smaller
degree than `f`. Reflecting `u / f` in `r` and multiplying by `g` gives the vector
`u' = (Q(w) - h) u + (2 f h - b_Q(u, w)) w` with `Q(u') = g² h`, and induction on the degree of
the denominator applies. The pairing with each constant vector `s` is carried along: `b_Q(s, r)`
is divisible by `f` and of smaller degree, hence zero.

For isotropic `Q`, take a nonzero vector `e` with `Q(e) = 0`. Either `e` is outside the kernel of
the polar form, and then `Q` contains a hyperbolic pair and represents every element of every
commutative `K`-algebra, or `e` lies in the radical of `Q` and has a nonzero coordinate `e k`. In
the second case `Q(x) = Q(x - (x k / e k) e)`, so over every commutative `K`-algebra `Q` has the
same values as its restriction to the coordinate hyperplane `x k = 0`, and induction on the
dimension applies.

## Main results

* `QuadraticForm.exists_extendScalars_polynomial_eq_and_polar_eq_of_eq_sq_mul`: the descent for
  anisotropic `Q`, with fixed polar pairings against a family of vectors.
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

/-- One step of the Cassels–Pfister descent for anisotropic `Q`: if `Q(u) = f² h` and
`b_Q(s_j, u) = f k_j` for every `j`, with `f ≠ 0`, then either `u / f` is already a polynomial
vector with value `h` and pairings `k_j`, or the reflection of `u / f` in the remainder of `u`
modulo `f`, scaled by some `g ≠ 0` of smaller degree than `f`, is a polynomial vector `u'` with
`Q(u') = g² h` and `b_Q(s_j, u') = g k_j`. -/
private theorem exists_eq_or_exists_natDegree_lt {μ : Type*} {Q : QuadraticForm K (ι → K)}
    (hQ : Q.Anisotropic) (s : μ → ι → K) {f h : K[X]} {k : μ → K[X]} (hf : f ≠ 0)
    {u : ι → K[X]} (hu : extendScalars K[X] Q u = f ^ 2 * h)
    (hus : ∀ j, polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s j) u = f * k j) :
    (∃ w : ι → K[X], extendScalars K[X] Q w = h ∧
      ∀ j, polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s j) w = k j) ∨
    ∃ g : K[X], g ≠ 0 ∧ g.natDegree < f.natDegree ∧ ∃ u' : ι → K[X],
      extendScalars K[X] Q u' = g ^ 2 * h ∧
      ∀ j, polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s j) u' = g * k j := by
  set P := extendScalars K[X] Q
  -- divide `u = f w + r` coordinatewise, with remainder `r`
  set w : ι → K[X] := fun i ↦ u i / f
  set r : ι → K[X] := fun i ↦ u i % f
  have hr_eq : r = u - f • w := funext fun i ↦ by
    simp [r, w, ← EuclideanDomain.mod_eq_sub_mul_div]
  by_cases hr : r = 0
  · -- `u = f w`, so `w` itself works
    have hu_eq : u = f • w := by rw [← sub_eq_zero, ← hr_eq, hr]
    refine .inl ⟨w, mul_left_cancel₀ (pow_ne_zero 2 hf) ?_, fun j ↦ mul_left_cancel₀ hf ?_⟩
    · rw [← hu, hu_eq, QuadraticMap.map_smul, smul_eq_mul, pow_two]
    · rw [← hus j, hu_eq, polar_smul_right, smul_eq_mul]
  -- otherwise `f` is not constant and every coordinate of `r` has smaller degree than `f`
  have hdeg : f.natDegree ≠ 0 := by
    intro h0
    refine hr (funext fun i ↦ EuclideanDomain.mod_eq_zero.mpr ?_)
    exact (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hf, h0, Nat.cast_zero])).dvd
  have hr_deg (i : ι) : (r i).natDegree ≤ f.natDegree - 1 :=
    Nat.le_sub_one_of_lt (natDegree_mod_lt _ hdeg)
  -- `Q(r) = f g`, with `g ≠ 0` (as `Q` stays anisotropic over `K[t]`) of smaller degree than `f`
  set B := polar P u w
  set g := f * h - B + f * P w
  have hPr : P r = f * g := by
    rw [hr_eq, sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add P]
    simp only [QuadraticMap.map_smul, polar_smul_right, hu, smul_eq_mul]
    ring
  have hg : g ≠ 0 := fun hg0 ↦ hr (anisotropic_extendScalars_polynomial_iff.mpr hQ r
    (by rw [hPr, hg0, mul_zero]))
  have hg_deg : g.natDegree < f.natDegree := by
    have h1 := natDegree_extendScalars_le Q hr_deg
    rw [hPr, natDegree_mul hf hg] at h1
    omega
  -- the pairing of each `s j` with `r` is divisible by `f` and of smaller degree, hence zero
  have hSw (j : μ) : polar P (algebraMap K K[X] ∘ s j) w = k j := by
    have h1 : polar P (algebraMap K K[X] ∘ s j) r =
        f * (k j - polar P (algebraMap K K[X] ∘ s j) w) := by
      rw [hr_eq, polar_sub_right, polar_smul_right, hus, smul_eq_mul]
      ring
    by_contra hne
    have h2 := natDegree_polar_extendScalars_le Q (x := algebraMap K K[X] ∘ s j) (D₁ := 0)
      (fun _ ↦ by simp) hr_deg
    rw [h1, natDegree_mul hf (sub_ne_zero.mpr (Ne.symm hne))] at h2
    omega
  -- the reflection of `u / f` in `r`, scaled by `g`, has value `g² h` and pairings `g k j`
  refine .inr ⟨g, hg, hg_deg, (P w - h) • u + (2 * f * h - B) • w, ?_, fun j ↦ ?_⟩
  · simp only [QuadraticMap.map_add P, QuadraticMap.map_smul, polar_smul_left, polar_smul_right,
      hu, smul_eq_mul]
    ring
  · simp only [polar_add_right, polar_smul_right, hus, hSw, smul_eq_mul]
    ring

/-- **The Cassels–Pfister descent with fixed polar pairings** (Elman--Karpenko--Merkurjev,
Theorem 17.3 and Proposition 17.9): let `Q` be anisotropic, `(s_j)` a family of vectors with
coordinates in `K` and `f ≠ 0`. If a polynomial vector `u` has `Q(u) = f² h` and
`b_Q(s_j, u) = f k_j` for every `j`, then some polynomial vector `w` has `Q(w) = h` and
`b_Q(s_j, w) = k_j` for every `j`. -/
theorem exists_extendScalars_polynomial_eq_and_polar_eq_of_eq_sq_mul {μ : Type*}
    {Q : QuadraticForm K (ι → K)} (hQ : Q.Anisotropic) (s : μ → ι → K) {f h : K[X]}
    {k : μ → K[X]} (hf : f ≠ 0) {u : ι → K[X]} (hu : extendScalars K[X] Q u = f ^ 2 * h)
    (hus : ∀ j, polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s j) u = f * k j) :
    ∃ w : ι → K[X], extendScalars K[X] Q w = h ∧
      ∀ j, polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s j) w = k j := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f u with
  | _ n ih =>
  obtain hw | ⟨g, hg, hg_deg, u', hu', hus'⟩ := exists_eq_or_exists_natDegree_lt hQ s hf hu hus
  · exact hw
  · exact ih _ (hn ▸ hg_deg) hg hu' hus' rfl

/-- **The Cassels–Pfister theorem over the polynomial ring** (Elman--Karpenko--Merkurjev,
Theorem 17.3), for an arbitrary quadratic form `Q` over a field, in every characteristic: if `f² h`
is a value of `Q` on a polynomial vector, with `f ≠ 0`, then so is `h`. -/
theorem exists_extendScalars_polynomial_eq_of_eq_sq_mul (Q : QuadraticForm K (ι → K))
    {f h : K[X]} (hf : f ≠ 0) {u : ι → K[X]} (hu : extendScalars K[X] Q u = f ^ 2 * h) :
    ∃ w : ι → K[X], extendScalars K[X] Q w = h := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
  by_cases hQ : Q.Anisotropic
  · obtain ⟨w, hw, -⟩ := exists_extendScalars_polynomial_eq_and_polar_eq_of_eq_sq_mul hQ
      (Empty.elim : Empty → ι → K) (k := Empty.elim) hf hu Empty.rec
    exact ⟨w, hw⟩
  -- a nonzero isotropic vector `e`; it is either outside the polar kernel or in the radical
  obtain ⟨e, he0, he⟩ := (not_anisotropic_iff_exists Q).mp hQ
  by_cases hpe : polarBilin Q e ≠ 0
  · exact Set.mem_range.mp ((represents_iff _ _).mp
      (represents_extendScalars_of_apply_eq_zero_of_polarBilin_ne_zero he hpe K[X] h))
  have hrad : e ∈ Q.radical := mem_radical_iff.mpr ⟨he, not_not.mp hpe⟩
  -- a nonzero coordinate `e k` of `e`
  obtain ⟨k, hk⟩ := Function.ne_iff.mp he0
  rw [Pi.zero_apply] at hk
  set Q' := Q.comp (Function.ExtendByZero.linearMap K K (Subtype.val (p := (· ≠ k))))
  obtain ⟨w', hw'⟩ := ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ k)) (not_not.mpr rfl)) Q'
    (u := (u - (u k * algebraMap K K[X] (e k)⁻¹) • (algebraMap K K[X] ∘ e)) ∘ Subtype.val)
    (by rw [← extendScalars_apply_eq_comp_extendByZero K[X] hrad
      (by rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, mul_one]), hu]) rfl
  refine ⟨Function.ExtendByZero.linearMap K[X] K[X] Subtype.val w', ?_⟩
  rw [← QuadraticMap.comp_apply, ← extendScalars_comp_extendByZero, hw']

/-- Clearing denominators: a value of `Q` over a fraction field `L` of `K[t]` at `v`, with polar
pairings `b_Q(s_j, v)`, is `f⁻²` times a value at a polynomial vector `u` with pairings
`f b_Q(s_j, v)`, for some nonzero `f`. -/
private theorem exists_extendScalars_polynomial_eq_sq_mul {μ : Type*} (Q : QuadraticForm K (ι → K))
    (s : μ → ι → K) (L : Type*) [CommRing L] [Algebra K L] [Algebra K[X] L]
    [IsScalarTower K K[X] L] [IsFractionRing K[X] L] (v : ι → L) :
    ∃ f : K[X], f ≠ 0 ∧ ∃ u : ι → K[X],
      algebraMap K[X] L (extendScalars K[X] Q u) = algebraMap K[X] L f ^ 2 * extendScalars L Q v ∧
      ∀ j, algebraMap K[X] L (polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s j) u) =
        algebraMap K[X] L f * polar (extendScalars L Q) (algebraMap K L ∘ s j) v := by
  obtain ⟨⟨f, hf⟩, hfv⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) v
  choose u hu using hfv
  have hu' : algebraMap K[X] L ∘ u = f • v := funext hu
  let φ := IsScalarTower.toAlgHom K K[X] L
  have hs (j : μ) : φ ∘ (algebraMap K K[X] ∘ s j) = algebraMap K L ∘ s j :=
    funext fun i ↦ (IsScalarTower.algebraMap_apply K K[X] L (s j i)).symm
  refine ⟨f, nonZeroDivisors.ne_zero hf, u, ?_, fun j ↦ ?_⟩
  · rw [← IsScalarTower.coe_toAlgHom' K K[X] L, map_extendScalars, IsScalarTower.coe_toAlgHom',
      hu', ← algebraMap_smul L f v, QuadraticMap.map_smul, smul_eq_mul, pow_two]
  · rw [← IsScalarTower.coe_toAlgHom' K K[X] L, map_polar_extendScalars, hs,
      IsScalarTower.coe_toAlgHom', hu', ← algebraMap_smul L f v, polar_smul_right, smul_eq_mul]

/-- **The constrained Cassels–Pfister theorem** (Elman--Karpenko--Merkurjev, Proposition 17.9):
let `Q` be anisotropic, `(s_j)` a family of vectors with coordinates in `K`, and `L` a fraction
field of `K[t]`, such as `RatFunc K`. If `v` over `L` has a polynomial value `Q(v) = h` and
polynomial polar pairings `b_Q(s_j, v) = k_j`, then some polynomial vector `w` has `Q(w) = h` and
`b_Q(s_j, w) = k_j` for every `j`. -/
theorem exists_extendScalars_polynomial_eq_and_polar_eq {μ : Type*} {Q : QuadraticForm K (ι → K)}
    (hQ : Q.Anisotropic) (s : μ → ι → K) (L : Type*) [CommRing L] [Algebra K L] [Algebra K[X] L]
    [IsScalarTower K K[X] L] [IsFractionRing K[X] L] {h : K[X]} {k : μ → K[X]} {v : ι → L}
    (hv : extendScalars L Q v = algebraMap K[X] L h)
    (hvs : ∀ j, polar (extendScalars L Q) (algebraMap K L ∘ s j) v = algebraMap K[X] L (k j)) :
    ∃ w : ι → K[X], extendScalars K[X] Q w = h ∧
      ∀ j, polar (extendScalars K[X] Q) (algebraMap K K[X] ∘ s j) w = k j := by
  obtain ⟨f, hf, u, hu, hus⟩ := exists_extendScalars_polynomial_eq_sq_mul Q s L v
  have hinj := IsFractionRing.injective K[X] L
  refine exists_extendScalars_polynomial_eq_and_polar_eq_of_eq_sq_mul hQ s hf (u := u)
    (hinj ?_) fun j ↦ hinj ?_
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
  obtain ⟨f, hf, u, hu, -⟩ := exists_extendScalars_polynomial_eq_sq_mul Q
    (Empty.elim : Empty → ι → K) L v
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
