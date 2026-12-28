/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.CongruenceLattice.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.StretchedBall
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MeasurePi
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MixedImage
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.RingTheory.DedekindDomain.SInteger.Localization

/-!
# Small tuples of algebraic integers with prescribed residue ratios

Let `K` be a number field, `v` a nonzero ideal of `𝓞 K` of absolute norm `q`, and `a : ι → 𝓞 K ⧸ v`
a finite family of residues; put `s = #ι + 1`. The congruence lattice `v.congruenceLattice a`
consists of the tuples `x : Option ι → 𝓞 K` with `x (some j) ≡ a j * x none` modulo `v`. This file
applies Minkowski's theorem to it. If `0 ≤ t` and

```text
d_K ^ s * q ^ (s - 1) ≤ (t * |∏ w, ξ w ^ [K_w : ℝ]|) ^ s,
```

where `d_K = TauCeti.NumberField.mixedEmbedding.convexBodySumSqConst K`, then the lattice contains a
nonzero tuple with every coordinate in the stretched ball `ξ B_t`
(`TauCeti.NumberField.mixedEmbedding.convexBodySumSq ξ t`), so with coordinates of norm at most
`t * |∏ w, ξ w ^ [K_w : ℝ]|`. Usually the stretch is normalised by `∏ w, ξ w ^ [K_w : ℝ] = 1`, and
the condition is `d_K ^ s * q ^ (s - 1) ≤ t ^ s`.

If the residues are units and this norm bound is smaller than `q`, no coordinate vanishes, and each
is a unit away from the primes of norm smaller than `q`. The coordinates then satisfy
`x (some j) ≡ a j * x none` modulo `v`, so for a prime `v` the quotients `x (some j) / x none` are
fractions of such units with the prescribed residues `a j`, bounded in terms of `q`. They are the
small fractions used to compute the tame kernel of a number field: `s = 2` represents a single
residue, and `s = 3` represents two residues with a common denominator.

## Main results

* `Ideal.exists_ne_zero_mem_congruenceLattice_forall_mem_convexBodySumSq`: the nonzero tuple in
  `ξ B_t`.
* `Ideal.isUnit_algebraMap_of_mem_congruenceLattice`: the coordinates of a short nonzero tuple are
  units in the `S`-integers, for every set `S` containing the primes of norm smaller than `q`.
* `Ideal.exists_mem_congruenceLattice_forall_mem_convexBodySumSq_and_isUnit`: the two results
  combined.
* `Ideal.exists_isUnit_algebraMap_mk_eq_mul_mk`: the case `s = 2` for `t = d_K * √q`: if
  `d_K ^ 2 < q`, then every unit `c` of `𝓞 K ⧸ v` satisfies `x ≡ c * y` for two such small units
  `x` and `y`.

## References

* R. P. Groenewegen, *Bounds for computing the tame kernel*, Math. Comp. **73** (2004),
  1443–1458, Lemmas 6, 9 and 12 (tuples of length two and three; the argument is the same for
  every length).
-/

public section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding TauCeti.NumberField.mixedEmbedding

namespace Ideal

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} {v : Ideal (𝓞 K)} {a : ι → 𝓞 K ⧸ v}
  {ξ : InfinitePlace K → ℝ} {t : ℝ}

/-- The threshold of Minkowski's theorem for a congruence lattice is positive, so it can only be
reached with nonzero stretching factors. -/
private theorem ne_zero_of_convexBodySumSqConst_pow_mul_le {m : ℕ} (hv : v ≠ ⊥)
    (h : convexBodySumSqConst K ^ (m + 1) * (absNorm v : ℝ) ^ m ≤
      (t * |∏ w, ξ w ^ mult w|) ^ (m + 1)) : ∀ w, ξ w ≠ 0 := by
  have hq : (0 : ℝ) < absNorm v := by
    exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.2 hv)
  have hT := (mul_pos (pow_pos (convexBodySumSqConst_pos K) (m + 1)) (pow_pos hq m)).trans_le h
  exact prod_pow_mult_ne_zero_iff.1 (abs_ne_zero.1 (right_ne_zero_of_mul
    ((pow_ne_zero_iff (Nat.succ_ne_zero m)).1 hT.ne')))

/-- **Small tuples in a congruence lattice.** Let `v` be a nonzero ideal of `𝓞 K` of norm `q` and
`a : ι → 𝓞 K ⧸ v` a finite family of residues. If `0 ≤ t` and
`d_K ^ (#ι + 1) * q ^ #ι ≤ (t * |∏ w, ξ w ^ mult w|) ^ (#ι + 1)`, then some nonzero tuple of the
congruence lattice of `a` has all its coordinates in the stretched ball `ξ B_t`. -/
theorem exists_ne_zero_mem_congruenceLattice_forall_mem_convexBodySumSq [Fintype ι] (hv : v ≠ ⊥)
    (a : ι → 𝓞 K ⧸ v) (ht : 0 ≤ t)
    (h : convexBodySumSqConst K ^ (Fintype.card ι + 1) * (absNorm v : ℝ) ^ Fintype.card ι ≤
      (t * |∏ w, ξ w ^ mult w|) ^ (Fintype.card ι + 1)) :
    ∃ x ∈ v.congruenceLattice a, x ≠ 0 ∧ ∀ i, mixedEmbedding K (x i) ∈ convexBodySumSq ξ t := by
  classical
  have hd := convexBodySumSqConst_pos K
  have hξ := ne_zero_of_convexBodySumSqConst_pow_mul_le hv h
  have := isZLattice_congruenceMixedLattice (a := a) hv
  obtain ⟨y, hy, hy0, hyB⟩ := ZLattice.exists_ne_zero_mem_of_two_pow_mul_covolume_le
    (v.congruenceMixedLattice a) (μ := volume)
    (s := Set.univ.pi fun _ : Option ι ↦ convexBodySumSq ξ t)
    (fun y hy i hi ↦ neg_mem_convexBodySumSq (hy i hi))
    (convex_pi fun _ _ ↦ convex_convexBodySumSq ξ t)
    (isCompact_univ_pi fun _ ↦ isCompact_convexBodySumSq hξ t) (by
      have hle : (absNorm v : ℝ) ^ Fintype.card ι ≤
          (t * |∏ w, ξ w ^ mult w| / convexBodySumSqConst K) ^ (Fintype.card ι + 1) := by
        rwa [div_pow, le_div_iff₀' (pow_pos hd _)]
      -- the volume of the product of balls is the power of the volume of one ball
      have hvol : volume.real (Set.univ.pi fun _ : Option ι ↦ convexBodySumSq ξ t) =
          volume.real (convexBodySumSq ξ t) ^ (Fintype.card ι + 1) := by
        simp [measureReal_def, volume_pi_pi]
      rw [hvol, volume_real_convexBodySumSq_eq_covolume ξ ht, covolume_integerLattice,
        covolume_congruenceMixedLattice hv, NumberField.mixedEmbedding.finrank_pi,
        Fintype.card_option]
      calc _ = (2 ^ finrank ℚ K * (2⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)|)) ^
            (Fintype.card ι + 1) * (absNorm v : ℝ) ^ Fintype.card ι := by ring
        _ ≤ _ := by
          rw [mul_pow _ (_ / _)]
          gcongr)
  obtain ⟨x, hx, rfl⟩ := mem_congruenceMixedLattice.1 hy
  refine ⟨x, hx, fun h0 ↦ hy0 ?_, fun i ↦ hyB i (Set.mem_univ i)⟩
  simp [h0, Pi.zero_def]

/-- **Short tuples consist of units away from the smaller primes.** Suppose that the residues `a`
are units and that the norm bound `t * |∏ w, ξ w ^ mult w|` on the stretched ball `ξ B_t` is smaller
than `N(v)`. If a nonzero tuple of the congruence lattice of `a` has all its coordinates in `ξ B_t`,
then each coordinate is a unit in the ring of `S`-integers, for every set `S` of primes that
contains the primes of norm smaller than `N(v)`. -/
theorem isUnit_algebraMap_of_mem_congruenceLattice {x : Option ι → 𝓞 K}
    (hx : x ∈ v.congruenceLattice a) (hx0 : x ≠ 0) (ha : ∀ j, IsUnit (a j)) (hξ : ∀ w, ξ w ≠ 0)
    (hxB : ∀ i, mixedEmbedding K (x i) ∈ convexBodySumSq ξ t)
    (htv : t * |∏ w, ξ w ^ mult w| < absNorm v) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ w : HeightOneSpectrum (𝓞 K), absNorm w.asIdeal < absNorm v → w ∈ S) (i : Option ι) :
    IsUnit (algebraMap (𝓞 K) (S.integer K) (x i)) := by
  have hN (i : Option ι) : (Algebra.norm ℤ (x i)).natAbs < absNorm v := by
    have h := (norm_le_of_mem_convexBodySumSq hξ (hxB i)).trans_lt htv
    rw [norm_eq_norm, ← Algebra.coe_norm_int] at h
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_natAbs]
    exact_mod_cast h
  exact (Localization.mem_submonoid_iff_isUnit K S).1
    (Localization.mem_submonoid_of_forall_absNorm_le
      (apply_ne_zero_of_mem_congruenceLattice hx hx0 ha hN i) fun w hw ↦ hS w (hw.trans_lt (hN i)))

/-- **Short lattice tuples of `S`-units.** Let `v` be an ideal of `𝓞 K` of norm `q` and
`a : ι → 𝓞 K ⧸ v` a finite family of units. If `0 ≤ t` and `T = t * |∏ w, ξ w ^ mult w|` satisfies
`d_K ^ (#ι + 1) * q ^ #ι ≤ T ^ (#ι + 1)` and `T < q`, then the congruence lattice of `a` contains a
tuple whose coordinates all lie in the stretched ball `ξ B_t` and are units in the ring of
`S`-integers, for every set `S` of primes that contains the primes of norm smaller than `q`. -/
theorem exists_mem_congruenceLattice_forall_mem_convexBodySumSq_and_isUnit [Fintype ι]
    (ha : ∀ j, IsUnit (a j)) (ht : 0 ≤ t)
    (h : convexBodySumSqConst K ^ (Fintype.card ι + 1) * (absNorm v : ℝ) ^ Fintype.card ι ≤
      (t * |∏ w, ξ w ^ mult w|) ^ (Fintype.card ι + 1))
    (htv : t * |∏ w, ξ w ^ mult w| < absNorm v) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ w : HeightOneSpectrum (𝓞 K), absNorm w.asIdeal < absNorm v → w ∈ S) :
    ∃ x ∈ v.congruenceLattice a, ∀ i, mixedEmbedding K (x i) ∈ convexBodySumSq ξ t ∧
      IsUnit (algebraMap (𝓞 K) (S.integer K) (x i)) := by
  have hq : (0 : ℝ) < absNorm v := (mul_nonneg ht (abs_nonneg _)).trans_lt htv
  have hv : v ≠ ⊥ := fun hv ↦ hq.ne' (by simp [hv])
  obtain ⟨x, hx, hx0, hxB⟩ :=
    exists_ne_zero_mem_congruenceLattice_forall_mem_convexBodySumSq hv a ht h
  exact ⟨x, hx, fun i ↦ ⟨hxB i, isUnit_algebraMap_of_mem_congruenceLattice hx hx0 ha
    (ne_zero_of_convexBodySumSqConst_pow_mul_le hv h) hxB htv hS i⟩⟩

/-- **Residues as ratios of small units.** Let `v` be an ideal of `𝓞 K` of norm `q > d_K ^ 2`,
and `ξ` a stretch with `|∏ w, ξ w ^ mult w| = 1`. For every unit `c` of `𝓞 K ⧸ v` there are
integers `x` and `y` of `K` with `x ≡ c * y` modulo `v` that both lie in the stretched ball `ξ B_t`
for `t = d_K * √q` and are units in the ring of `S`-integers, for every set `S` of primes that
contains the primes of norm smaller than `q`. When `v` is prime, `x / y` has residue `c`. -/
theorem exists_isUnit_algebraMap_mk_eq_mul_mk {c : 𝓞 K ⧸ v} (hc : IsUnit c)
    (hv : convexBodySumSqConst K ^ 2 < absNorm v) (hξ : |∏ w, ξ w ^ mult w| = 1)
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ w : HeightOneSpectrum (𝓞 K), absNorm w.asIdeal < absNorm v → w ∈ S) :
    ∃ x y : 𝓞 K, Quotient.mk v x = c * Quotient.mk v y ∧
      (mixedEmbedding K x ∈ convexBodySumSq ξ (convexBodySumSqConst K * √(absNorm v)) ∧
        IsUnit (algebraMap (𝓞 K) (S.integer K) x)) ∧
      mixedEmbedding K y ∈ convexBodySumSq ξ (convexBodySumSqConst K * √(absNorm v)) ∧
        IsUnit (algebraMap (𝓞 K) (S.integer K) y) := by
  have hd := convexBodySumSqConst_pos K
  have hq : (0 : ℝ) < absNorm v := (sq_nonneg _).trans_lt hv
  obtain ⟨x, hx, hxu⟩ := exists_mem_congruenceLattice_forall_mem_convexBodySumSq_and_isUnit
    (ι := Unit)
    (a := fun _ ↦ c) (ξ := ξ) (t := convexBodySumSqConst K * √(absNorm v)) (fun _ ↦ hc)
    (by positivity) (by simp [hξ, mul_pow]) (by
      rw [hξ, mul_one]
      calc convexBodySumSqConst K * √(absNorm v) < √(absNorm v) * √(absNorm v) := by
            gcongr
            exact Real.lt_sqrt_of_sq_lt hv
        _ = absNorm v := Real.mul_self_sqrt hq.le) hS
  exact ⟨x (some ()), x none, mem_congruenceLattice.1 hx (), hxu _, hxu _⟩

end Ideal
