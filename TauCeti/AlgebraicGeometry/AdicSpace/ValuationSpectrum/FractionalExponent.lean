/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.FractionalBound
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Basic.Real.Pointwise
import TauCeti.Data.NNRat.CommonDenominator
import TauCeti.Topology.Instances.NNRat

/-!
# The real exponent of one element with respect to another

Let `A` be a commutative ring, `f, g ∈ A` and `v ∈ Spv A`. The *fractional exponent* of `f` with
respect to `g` at `v` is heuristically `log v(f) / log v(g)`. The valuation of `v` may have higher
rank, so this ratio is not formed directly. Instead the exponent is the supremum in `ℝ` of the
`q ∈ ℚ≥0` with `|f(v)| ≤ |g(v)| ^ q`, that is, with `v ∈ fracPowLE f g q`.

The exponent has its intended meaning at the points where `v(g) < 1` and some power of each of
`f` and `g` is strictly below the other. There it is a positive real number, a bound
`|f(v)| ≤ |g(v)| ^ q` gives `q ≤ fracPowExponent f g v`, and `q < fracPowExponent f g v` gives back
the bound; in the same way for `fracPowGE`. At points of higher rank the two non-strict notions can
differ, which is why only these implications hold. Where `1 ≤ v(g)` the exponent is `0`; for this
reason several of the statements need no condition on `g`.

## Main definitions

* `TauCeti.ValuationSpectrum.fracPowExponent f g v`: the exponent of `f` with respect to `g` at `v`.

## Main results

* `TauCeti.ValuationSpectrum.fracPowExponent_pos`: the exponent is positive.
* `TauCeti.ValuationSpectrum.lt_fracPowExponent_iff`,
  `TauCeti.ValuationSpectrum.fracPowExponent_lt_iff`: strict inequalities for the exponent are
  detected by rational bounds.
* `TauCeti.ValuationSpectrum.continuousOn_fracPowExponent`: the exponent is continuous where some
  power of each of `f` and `g` is strictly below the other.
* `TauCeti.ValuationSpectrum.fracPowExponent_comap`: the exponent is compatible with pullback.
* `TauCeti.ValuationSpectrum.fracPowExponent_pow_left`: the exponent of `f ^ n` is `n` times the
  exponent of `f`.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, lecture notes, Arizona Winter School 2017,
  §3.1, where the case of `[ϖ]` and `p` in the Witt vectors is used.
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology
open scoped NNRat Pointwise

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The **fractional exponent** of `f` with respect to `g` at a point `v` of `Spv A`: the supremum
in `ℝ` of the `q ∈ ℚ≥0` with `|f(v)| ≤ |g(v)| ^ q`. It stands for `log v(f) / log v(g)`. If no `q`
or arbitrarily large `q` satisfy the bound, it is the junk value `0`. -/
noncomputable def fracPowExponent (f g : A) (v : Spv A) : ℝ :=
  sSup ((fun q : ℚ≥0 ↦ (q : ℝ)) '' {q | v ∈ fracPowLE f g q})

/-- The defining equation of `fracPowExponent`. The definition is not exposed across the module
boundary; this equation is how consumers unfold it. -/
theorem fracPowExponent_def (f g : A) (v : Spv A) :
    fracPowExponent f g v = sSup ((fun q : ℚ≥0 ↦ (q : ℝ)) '' {q | v ∈ fracPowLE f g q}) := (rfl)

/-- The fractional exponent is nonnegative. -/
theorem fracPowExponent_nonneg (f g : A) (v : Spv A) : 0 ≤ fracPowExponent f g v :=
  Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact NNRat.cast_nonneg q)

variable {f g : A} {v : Spv A} {q : ℚ≥0}

/-! ### Points where the exponent vanishes -/

private theorem fracPowExponent_eq_zero_of_isUpperSet (h : IsUpperSet {q | v ∈ fracPowLE f g q}) :
    fracPowExponent f g v = 0 := by
  obtain he | ⟨q, hq⟩ := Set.eq_empty_or_nonempty {q | v ∈ fracPowLE f g q}
  · rw [fracPowExponent, he, Set.image_empty, Real.sSup_empty]
  · refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle : (n : ℝ) ≤ ((max q n : ℚ≥0) : ℝ) := by exact_mod_cast le_max_right q (n : ℚ≥0)
    exact hn.not_ge (hle.trans (hM ⟨_, h (le_max_left q n) hq, rfl⟩))

/-- The exponent is `0` at the points where `v(f) = 0`, since there every `q` satisfies the
bound. -/
theorem fracPowExponent_eq_zero_of_vle_zero (hf : v.toValuativeRel.vle f 0) :
    fracPowExponent f g v = 0 :=
  fracPowExponent_eq_zero_of_isUpperSet fun _ q _ _ ↦ mem_fracPowLE.mpr
    (v.toValuativeRel.vle_trans ((vle_pow_zero_iff v f q.den_ne_zero).mpr hf)
      (v.toValuativeRel.zero_vle _))

/-- The exponent is `0` at the points where `1 ≤ v(g)`, since there the bounds become weaker as `q`
increases. -/
theorem fracPowExponent_eq_zero_of_one_vle (hg : v.toValuativeRel.vle 1 g) :
    fracPowExponent f g v = 0 := by
  refine fracPowExponent_eq_zero_of_isUpperSet fun q q' hq hv ↦ ?_
  obtain ⟨h₁, h₂⟩ := NNRat.eq_div_den_mul_den q q'
  have hb := mul_ne_zero q.den_ne_zero q'.den_ne_zero
  rw [Set.mem_ofPred_eq, mem_fracPowLE_iff hb h₁, ← valuation_le_iff, map_pow, map_pow] at hv
  rw [Set.mem_ofPred_eq, mem_fracPowLE_iff hb h₂, ← valuation_le_iff, map_pow, map_pow]
  rw [← valuation_le_iff, map_one] at hg
  exact hv.trans (pow_le_pow_right₀ hg (NNRat.le_def.mp hq))

/-! ### Rational bounds and the order -/

/-- If `|f(v)| ≤ |g(v)| ^ q`, then `q` is at most the exponent, provided that `v(g) ≤ 1` and some
power of `g` is strictly below `f` at `v`. -/
theorem le_fracPowExponent (hg : v.toValuativeRel.vle g 1)
    (hgf : ∃ b : ℕ, v.toValuativeRel.vlt (g ^ b) f) (h : v ∈ fracPowLE f g q) :
    (q : ℝ) ≤ fracPowExponent f g v := by
  obtain ⟨b, hb⟩ := hgf
  refine le_csSup ⟨((b : ℚ≥0) : ℝ), ?_⟩ ⟨q, h, rfl⟩
  rintro _ ⟨q', hq', rfl⟩
  refine NNRat.cast_le.mpr (le_of_not_gt fun hlt ↦ ?_)
  have hle := mem_fracPowLE_of_le hg hlt.le hq'
  rw [fracPowLE_natCast, Set.mem_ofPred_eq, ← valuation_le_iff] at hle
  exact hle.not_gt ((valuation_lt_iff v _ _).mpr hb)

/-- If `q` is strictly below the exponent, then `|f(v)| ≤ |g(v)| ^ q`. -/
theorem mem_fracPowLE_of_lt_fracPowExponent (h : (q : ℝ) < fracPowExponent f g v) :
    v ∈ fracPowLE f g q := by
  obtain hg | hg := v.toValuativeRel.vle_total g 1
  · by_contra hq
    refine h.not_ge (Real.sSup_le ?_ (NNRat.cast_nonneg q))
    rintro _ ⟨q', hq', rfl⟩
    exact NNRat.cast_le.mpr (le_of_not_gt fun hlt ↦ hq (mem_fracPowLE_of_le hg hlt.le hq'))
  · rw [fracPowExponent_eq_zero_of_one_vle hg] at h
    exact absurd h (NNRat.cast_nonneg q).not_gt

/-- If `|f(v)| ≥ |g(v)| ^ q`, then the exponent is at most `q`. -/
theorem fracPowExponent_le (h : v ∈ fracPowGE f g q) : fracPowExponent f g v ≤ q := by
  by_contra! hlt
  have hpos : fracPowExponent f g v ≠ 0 := ((NNRat.cast_nonneg q).trans_lt hlt).ne'
  have hg1 : v.valuation g < 1 := by
    rw [← map_one v.valuation, ← not_le, valuation_le_iff]
    exact fun hg ↦ hpos (fracPowExponent_eq_zero_of_one_vle hg)
  obtain ⟨q', hq, hq'⟩ := NNRat.exists_cast_btwn (NNRat.cast_nonneg q) hlt
  have hle := mem_fracPowLE_of_lt_fracPowExponent hq'
  have hqq' : q < q' := NNRat.cast_lt.mp hq
  obtain hg0 | hg0 := eq_or_ne (v.valuation g) 0
  · -- If `v(g) = 0`, then the bound with the exponent `q' ≠ 0` gives `v(f) = 0`.
    refine hpos (fracPowExponent_eq_zero_of_vle_zero ((vle_pow_zero_iff v f q'.den_ne_zero).mp ?_))
    rw [← valuation_le_iff, map_zero]
    refine ((valuation_le_iff v _ _).mpr (mem_fracPowLE.mp hle)).trans ?_
    rw [map_pow, hg0, zero_pow (NNRat.num_ne_zero.mpr (pos_of_gt hqq').ne')]
  · exact notMem_fracPowGE_of_mem_fracPowLE (pos_iff_ne_zero.mpr hg0) hg1 hqq' hle h

/-- If `q` is strictly above the exponent, then `|f(v)| ≥ |g(v)| ^ q`, provided that `v(g) ≤ 1` and
some power of `g` is strictly below `f` at `v`. -/
theorem mem_fracPowGE_of_fracPowExponent_lt (hg : v.toValuativeRel.vle g 1)
    (hgf : ∃ b : ℕ, v.toValuativeRel.vlt (g ^ b) f) (h : fracPowExponent f g v < q) :
    v ∈ fracPowGE f g q :=
  mem_fracPowGE_of_notMem_fracPowLE fun hq ↦ (le_fracPowExponent hg hgf hq).not_gt h

/-- The exponent is positive if `v(g) ≤ 1` and some power of each of `f` and `g` is strictly below
the other at `v`. -/
theorem fracPowExponent_pos (hg : v.toValuativeRel.vle g 1)
    (hfg : ∃ b : ℕ, v.toValuativeRel.vlt (f ^ b) g)
    (hgf : ∃ b : ℕ, v.toValuativeRel.vlt (g ^ b) f) : 0 < fracPowExponent f g v := by
  obtain ⟨n, hn, -⟩ := exists_mem_fracPowLE_zpow_mem_fracPowGE_zpow one_lt_two hg hfg hgf
  exact (NNRat.cast_pos.mpr (zpow_pos two_pos n)).trans_le (le_fracPowExponent hg hgf hn)

/-- A real number lies below the exponent exactly when `|f(v)| ≤ |g(v)| ^ q` for some larger
rational `q`. -/
theorem lt_fracPowExponent_iff (hg : v.toValuativeRel.vle g 1)
    (hfg : ∃ b : ℕ, v.toValuativeRel.vlt (f ^ b) g)
    (hgf : ∃ b : ℕ, v.toValuativeRel.vlt (g ^ b) f) {a : ℝ} :
    a < fracPowExponent f g v ↔ ∃ q : ℚ≥0, a < q ∧ v ∈ fracPowLE f g q := by
  refine ⟨fun h ↦ ?_, fun ⟨q, haq, hq⟩ ↦ haq.trans_le (le_fracPowExponent hg hgf hq)⟩
  obtain ⟨q, haq, hq⟩ := NNRat.exists_cast_btwn (le_max_right a 0)
    (max_lt h (fracPowExponent_pos hg hfg hgf))
  exact ⟨q, (le_max_left _ _).trans_lt haq, mem_fracPowLE_of_lt_fracPowExponent hq⟩

/-- A real number lies above the exponent exactly when `|f(v)| ≥ |g(v)| ^ q` for some smaller
rational `q`. -/
theorem fracPowExponent_lt_iff (hgf : ∃ b : ℕ, v.toValuativeRel.vlt (g ^ b) f) {c : ℝ} :
    fracPowExponent f g v < c ↔ ∃ q : ℚ≥0, (q : ℝ) < c ∧ v ∈ fracPowGE f g q := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hqc, hq⟩ ↦ (fracPowExponent_le hq).trans_lt hqc⟩
  obtain hg | hg := v.toValuativeRel.vle_total g 1
  · obtain ⟨q, hq, hqc⟩ := NNRat.exists_cast_btwn (fracPowExponent_nonneg f g v) h
    exact ⟨q, hqc, mem_fracPowGE_of_fracPowExponent_lt hg hgf hq⟩
  · -- If `1 ≤ v(g)`, then `1 ≤ v(g ^ b) < v(f)`, so that `q = 0` satisfies the bound.
    obtain ⟨b, hb⟩ := hgf
    refine ⟨0, by simpa using (fracPowExponent_nonneg f g v).trans_lt h, ?_⟩
    rw [← valuation_le_iff, map_one] at hg
    rw [← valuation_lt_iff, map_pow] at hb
    rw [fracPowGE_zero, Set.mem_ofPred_eq, ← valuation_le_iff, map_one]
    exact (one_le_pow₀ hg).trans hb.le

/-! ### Continuity -/

/-- **The exponent is continuous** on the set of points where some power of each of `f` and `g` is
strictly below the other. -/
theorem continuousOn_fracPowExponent (f g : A) :
    ContinuousOn (fracPowExponent f g) {v | (∃ b : ℕ, v.toValuativeRel.vlt (f ^ b) g) ∧
      ∃ b : ℕ, v.toValuativeRel.vlt (g ^ b) f} := by
  -- An element that lies strictly above another one is not in the support, nor are its powers.
  have hsupp {v : Spv A} {x y : A} (h : v.toValuativeRel.vlt x y) (n : ℕ) :
      ¬ v.toValuativeRel.vle (y ^ n) 0 := by
    rw [← valuation_lt_iff] at h
    rw [← valuation_le_iff, map_zero, map_pow, not_le]
    exact pow_pos (zero_le.trans_lt h) n
  rintro v ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · obtain hg | hg := v.toValuativeRel.vle_total g 1
    · obtain ⟨q, haq, hq⟩ := (lt_fracPowExponent_iff hg ⟨b, hb⟩ ⟨b', hb'⟩).mp ha
      have hU := (isOpen_basicOpen (f ^ q.den) (g ^ q.num)).mem_nhds
        ((mem_basicOpen_iff _ _ v).mpr ⟨mem_fracPowLE.mp hq, hsupp hb _⟩)
      have hV := (isOpen_basicOpen g 1).mem_nhds
        ((mem_basicOpen_iff _ _ v).mpr ⟨hg, v.toValuativeRel.not_vle_one_zero⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hU, mem_nhdsWithin_of_mem_nhds hV,
        self_mem_nhdsWithin] with w hw hw' hwS
      exact haq.trans_le (le_fracPowExponent ((mem_basicOpen_iff _ _ w).mp hw').1 hwS.2
        (mem_fracPowLE.mpr ((mem_basicOpen_iff _ _ w).mp hw).1))
    · rw [fracPowExponent_eq_zero_of_one_vle hg] at ha
      exact .of_forall fun w ↦ ha.trans_le (fracPowExponent_nonneg f g w)
  · obtain ⟨q, hqc, hq⟩ := (fracPowExponent_lt_iff ⟨b', hb'⟩).mp hc
    have hU := (isOpen_basicOpen (g ^ q.num) (f ^ q.den)).mem_nhds
      ((mem_basicOpen_iff _ _ v).mpr ⟨mem_fracPowGE.mp hq, hsupp hb' _⟩)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with w hw
    exact (fracPowExponent_le (mem_fracPowGE.mpr ((mem_basicOpen_iff _ _ w).mp hw).1)).trans_lt hqc

/-! ### Pullback and powers -/

/-- **The exponent is compatible with pullback**: at `comap φ v`, the exponent of `f` with respect
to `g` is the exponent of `φ f` with respect to `φ g` at `v`. -/
@[simp]
theorem fracPowExponent_comap (φ : A →+* B) (f g : A) (v : Spv B) :
    fracPowExponent f g (comap φ v) = fracPowExponent (φ f) (φ g) v := by
  simp only [fracPowExponent, ← comap_preimage_fracPowLE, Set.mem_preimage]

/-- The exponent of `1` is `0`. -/
@[simp]
theorem fracPowExponent_one_left (g : A) (v : Spv A) : fracPowExponent 1 g v = 0 := by
  refine le_antisymm ?_ (fracPowExponent_nonneg 1 g v)
  have h : v ∈ fracPowGE 1 g 0 := by
    rw [fracPowGE_zero]
    exact v.toValuativeRel.vle_refl 1
  simpa using fracPowExponent_le h

/-- **The power rule**: the exponent of `f ^ n` is `n` times the exponent of `f`. -/
@[simp]
theorem fracPowExponent_pow_left (f g : A) (v : Spv A) (n : ℕ) :
    fracPowExponent (f ^ n) g v = n * fracPowExponent f g v := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hn' : (n : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hS : (fun q : ℚ≥0 ↦ (q : ℝ)) '' {q | v ∈ fracPowLE (f ^ n) g q} =
      (n : ℝ) • ((fun q : ℚ≥0 ↦ (q : ℝ)) '' {q | v ∈ fracPowLE f g q}) := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_image, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [← mul_div_cancel₀ q hn', fracPowLE_pow f g _ hn] at hq
      exact ⟨_, ⟨q / n, hq, rfl⟩, by exact_mod_cast mul_div_cancel₀ q hn'⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨n * q, by rwa [fracPowLE_pow f g q hn], by push_cast; rfl⟩
  rw [fracPowExponent, hS, Real.sSup_smul_of_nonneg (Nat.cast_nonneg n), smul_eq_mul,
    fracPowExponent]

end TauCeti.ValuationSpectrum
